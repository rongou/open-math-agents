import OMAStatements.S_mo_210098

open Filter Topology

/- Alternating blocks in a uniform permutation

The argument has three parts. EdgeLaw builds the ordinary increasing
subsequence limit. Waves proves a normal limit for logarithmic blocks and
reduces the square root case to one ordinary limit. The final section
identifies that input by removing the Poisson randomization.

1. Increasing subsequences and particle paths

Particles fill all sufficiently negative sites. One step moves a particle
one site to the right into a hole. A pair of paths ending at the same
state will encode a permutation. -/

namespace EdgeLaw
noncomputable section
open scoped Classical

structure State where
  occ : ℤ → Prop
  hi : ∃ b, ∀ i, occ i → i ≤ b
  lo : ∃ a, ∀ i, i ≤ a → occ i

def vac : State := ⟨fun i => i < 0,⟨0,fun _ h => h.le⟩,⟨-1,fun i hi => by omega⟩⟩

variable {x y z w : State} {i j k : ℤ}

lemma state_eq (h : ∀ i, x.occ i ↔ y.occ i) : x = y := by
  cases x
  cases y
  congr 1
  exact funext fun i => propext (h i)

def flipAt (i : ℤ) (x : State) : State where
  occ j := if j=i then ¬ x.occ j else x.occ j
  hi := by
    obtain ⟨b,h⟩ := x.hi
    exact ⟨max i b, fun j => by split; intro; omega; intro hj; exact le_max_of_le_right (h j hj)⟩
  lo := by
    obtain ⟨a,h⟩ := x.lo
    exact ⟨min (i-1) a, fun j hj => by split; omega; exact h j (by omega)⟩

lemma flip_occ (i j : ℤ) (x : State) :
    (flipAt i x).occ j ↔ if j=i then ¬x.occ j else x.occ j := Iff.rfl

lemma flip_twice (i : ℤ) (x : State) : flipAt i (flipAt i x) = x := by
  apply state_eq
  intro j
  simp only [flip_occ]
  split_ifs <;> tauto

lemma flip_comm (i j : ℤ) (x : State) : flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  apply state_eq
  intro k
  simp only [flip_occ]
  split_ifs <;> tauto

def rightmost (x : State) := sSup {i | x.occ i}

lemma occupied (x : State) : x.occ (rightmost x) := by
  obtain ⟨a,h⟩ := x.lo
  obtain ⟨b,g⟩ := x.hi
  exact Int.csSup_mem (s := {i | x.occ i}) ⟨a,h a le_rfl⟩ ⟨b,fun i hi => g i hi⟩

lemma below (h : x.occ i) : i ≤ rightmost x := by
  obtain ⟨b,g⟩ := x.hi
  exact le_csSup (s := {i | x.occ i}) ⟨b,fun j hj => g j hj⟩ h

lemma vac_top : rightmost vac = -1 := by
  have h : rightmost vac < 0 := occupied vac
  exact le_antisymm (by omega) (below (x := vac) (by decide : (-1:ℤ) < 0))

def move (i : ℤ) (x : State) := flipAt (i+1) (flipAt i x)
def Free (x : State) (i : ℤ) := x.occ i ∧ ¬x.occ (i+1)
def Goes (x y : State) := ∃ i, Free x i ∧ y = move i x

lemma move_src (h : Free x i) : ¬(move i x).occ i := by simp [move,flip_occ,h.1]
lemma move_dst (h : Free x i) : (move i x).occ (i+1) := by simp [move,flip_occ,h.2]
lemma move_other (h : j ≠ i) (h' : j ≠ i+1) : (move i x).occ j ↔ x.occ j := by
  simp [move,flip_occ,h,h']

lemma move_cancel (i : ℤ) (x : State) : move i (move i x) = x := by
  unfold move
  rw [flip_comm i (i+1),flip_twice,flip_twice]

lemma move_comm (i j : ℤ) (x : State) : move i (move j x) = move j (move i x) := by
  unfold move
  rw [flip_comm i (j+1), flip_comm i j, flip_comm (i+1) (j+1), flip_comm (i+1) j]

lemma move_ne (h : Free x i) : move i x ≠ x := fun e => move_src h (e.symm ▸ h.1)

lemma move_inj (h : Free x i) (h' : Free x j) (he : move i x = move j x) : i = j := by
  by_contra hn
  have hn' : i ≠ j+1 := by rintro rfl; exact h'.2 h.1
  have ht := (move_other (x := x) hn hn').mpr h.1
  rw [← he] at ht
  exact move_src h ht

lemma can_out (x : State) : Free x (rightmost x) :=
  ⟨occupied x,fun h => by have := below h; omega⟩

lemma move_top (h : Free x i) :
    rightmost (move i x) = max (rightmost x) (i+1) := by
  have hl := below (move_dst h)
  have h' := below h.1
  apply le_antisymm
  · have hh := occupied (move i x)
    by_cases he : rightmost (move i x) ≤ i+1
    · exact le_max_of_le_right he
    exact le_max_of_le_left (below ((move_other (by omega) (by omega)).mp hh))
  · apply max_le _ hl
    by_cases he : rightmost x ≤ i+1
    · omega
    exact below ((move_other (by omega) (by omega)).mpr (occupied x))

lemma free_pair (hi : Free x i) (hj : Free x j) (hne : i ≠ j) : Free (move i x) j := by
  have h₁ : j ≠ i+1 := by rintro rfl; exact hi.2 hj.1
  have h₂ : j+1 ≠ i := by rintro rfl; exact hj.2 hi.1
  exact ⟨(move_other hne.symm h₁).mpr hj.1,mt (move_other h₂ (by omega)).mp hj.2⟩

def Prev (y : State) (k j : ℤ) :=
  k < j ∧ y.occ (j+1) ∧ ∀ p, k < p → p ≤ j → ¬y.occ p

lemma prev_unique (hi : Prev y k i) (hj : Prev y k j) : i = j := by
  obtain ⟨h₁,h₂,h₃⟩ := hi
  obtain ⟨h₄,h₅,h₆⟩ := hj
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · exact h₆ _ (by omega) (by omega) h₂
  · exact h₃ _ (by omega) (by omega) h₅

lemma prev_exists (h : Free x i) :
    ∃ k, Free (move i x) k ∧ Prev (move i x) k i := by
  let y := move i x
  let t : Set ℤ := {p | y.occ p ∧ p < i}
  obtain ⟨a,ha⟩ := y.lo
  have hn : t.Nonempty := ⟨min a (i-1),ha _ (min_le_left ..),by omega⟩
  have hb : BddAbove t := ⟨i,fun p hp => hp.2.le⟩
  obtain ⟨hy,hi⟩ : y.occ (sSup t) ∧ sSup t < i := Int.csSup_mem hn hb
  have hh : ∀ p, sSup t < p → p ≤ i → ¬y.occ p := by
    intro p hp he hy'
    rcases he.eq_or_lt with (rfl|hl)
    · exact move_src h hy'
    exact hp.not_ge (le_csSup hb (show p ∈ t from ⟨hy',hl⟩))
  exact ⟨_,⟨hy, hh _ (by omega) (by omega)⟩,hi,move_dst h,hh⟩

/- A marked cell moves the rightmost particle. Two moves at distinct
sites commute. If the moves coincide, move the preceding particle next.
Decode records just the data needed to recover the northwest corner and
the mark from the other three corners. -/

def Decode (y z w x : State) (δ : Prop) :=
  if y=z then
    (w=y ∧ x=y ∧ ¬δ) ∨ ∃ k, Free y k ∧ w=move k y ∧
      ((δ ∧ x=y ∧ k=rightmost y) ∨ (¬δ ∧ ∃ i, Prev y k i ∧ x=move i y))
  else ¬δ ∧ ∀ i, x.occ i ↔ (y.occ i ↔ (z.occ i ↔ w.occ i))

lemma decode_unique {x' : State} {δ δ' : Prop} (h : Decode y z w x δ)
    (h' : Decode y z w x' δ') : x=x' ∧ (δ ↔ δ') := by
  unfold Decode at h h'
  split at h <;> rename_i hy
  · rw [if_pos hy] at h'
    rcases h with ⟨rfl,rfl,hd⟩|⟨k,hk,rfl,h⟩
    · rcases h' with ⟨_,rfl,hd'⟩|⟨j,hj,he,_⟩
      · exact ⟨rfl,iff_of_false hd hd'⟩
      exact (move_ne hj he.symm).elim
    rcases h' with ⟨he,_⟩|⟨j,hj,he,h'⟩
    · exact (move_ne hk he).elim
    obtain rfl := move_inj hk hj he
    rcases h with ⟨hd,rfl,he⟩|⟨hd,i,⟨hi,ho,hu⟩,rfl⟩ <;>
      rcases h' with ⟨hd',rfl,he'⟩|⟨hd',j,⟨hj',ho',hu'⟩,rfl⟩
    · exact ⟨rfl,iff_of_true hd hd'⟩
    · have := below ho'
      omega
    · have := below ho
      omega
    · have hh := prev_unique (show Prev y k i from ⟨hi,ho,hu⟩) ⟨hj',ho',hu'⟩
      exact ⟨by rw [hh],iff_of_false hd hd'⟩
  · rw [if_neg hy] at h'
    exact ⟨state_eq (fun i => (h.2 i).trans (h'.2 i).symm),iff_of_false h.1 h'.1⟩

def Step (x y : State) (p : Prop) := if p then Goes x y else y=x

lemma step_mono {p : Prop} (h : Step x y p) : rightmost x ≤ rightmost y := by
  unfold Step at h
  split at h
  · obtain ⟨i,hi,rfl⟩ := h
    rw [move_top hi]
    exact le_max_left ..
  · exact h.symm ▸ le_rfl

def Square (x y z w : State) (a b δ : Prop) :=
  Step y w (b ∨ δ) ∧ Step z w (a ∨ δ) ∧
    rightmost w = (if δ then rightmost x + 1 else max (rightmost y) (rightmost z)) ∧
    Decode y z w x δ

lemma square {a b δ : Prop} (hy : Step x y a) (hz : Step x z b)
    (hd : δ → ¬a ∧ ¬b) : ∃ w, Square x y z w a b δ := by
  by_cases d : δ
  · obtain ⟨ha,hb⟩ := hd d
    simp [Step,ha,hb] at hy hz
    subst y z
    refine ⟨move (rightmost x) x, ?_⟩
    have g : Goes x (move (rightmost x) x) := ⟨_,can_out x,rfl⟩
    simp only [Square,Step,d,or_true,if_true,g,Decode,move_top (can_out x),true_and]
    exact ⟨by omega, Or.inr ⟨_,can_out x,rfl,Or.inl rfl⟩⟩
  by_cases ha : a <;> by_cases hb : b <;> simp only [Step,ha,hb,if_true,if_false] at hy hz
  · obtain ⟨i,hi,rfl⟩ := hy
    obtain ⟨j,hj,rfl⟩ := hz
    by_cases he : i=j
    · subst j
      obtain ⟨k,hk,hp⟩ := prev_exists hi
      have g : Goes (move i x) (move k (move i x)) := ⟨_,hk,rfl⟩
      refine ⟨move k (move i x),?_⟩
      simp only [Square,Step,d,ha,hb,or_false,if_true,if_false,g,Decode,true_and,max_self]
      refine ⟨?_,Or.inr ⟨_,hk,rfl,Or.inr ⟨id,i,hp,(move_cancel i x).symm⟩⟩⟩
      have := hp.1
      rw [move_top hk,move_top hi]
      omega
    have hj' := free_pair hi hj he
    have hi' := free_pair hj hi (Ne.symm he)
    have ne := mt (move_inj hi hj) he
    refine ⟨move j (move i x),?_⟩
    simp only [Square,Step,ha,hb,d,or_false,if_true,if_false,Decode,ne]
    refine ⟨⟨_,hj',rfl⟩,⟨_,hi',move_comm ..⟩,?_,id,?_⟩
    · rw [move_top hj',move_top hi,move_top hj]
      omega
    intro l
    simp only [move,flip_occ]
    split_ifs <;> tauto
  · subst z
    have hm := step_mono (p := True) (x := x) (y := y) (by simpa [Step] using hy)
    obtain ⟨i,hi,rfl⟩ := hy
    refine ⟨move i x,?_⟩
    simp only [Square,Step,ha,hb,d,or_false,if_true,if_false,Decode,move_ne hi]
    exact ⟨trivial,⟨_,hi,rfl⟩,(max_eq_left hm).symm,id,fun l => by tauto⟩
  · subst y
    have hm := step_mono (p := True) (x := x) (y := z) (by simpa [Step] using hz)
    obtain ⟨i,hi,rfl⟩ := hz
    refine ⟨move i x,?_⟩
    simp only [Square,Step,ha,hb,d,or_false,if_true,if_false,Decode,(move_ne hi).symm]
    exact ⟨⟨_,hi,rfl⟩,trivial,(max_eq_right hm).symm,id,fun l => by tauto⟩
  · subst y z
    exact ⟨x,by simp [Square,Step,d,ha,hb,Decode]⟩

def seen (f : ℕ → ℕ) (u v : ℕ) := ∃ i < u, f i = v

def extend (x y z : State) (a b δ : Prop) :=
  if h : ∃ w, Square x y z w a b δ then h.choose else vac

def grid (f : ℕ → ℕ) : ℕ → ℕ → State
  | 0,_ => vac
  | _+1,0 => vac
  | u+1,v+1 => extend (grid f u v) (grid f u (v+1)) (grid f (u+1) v)
    (seen f u v) (f u < v) (f u = v)
termination_by u v => u+v

lemma grid_succ (f : ℕ → ℕ) (u v : ℕ) :
    grid f (u+1) (v+1) = extend (grid f u v) (grid f u (v+1)) (grid f (u+1) v)
      (seen f u v) (f u < v) (f u = v) := by
  conv => lhs; rw [grid]

lemma extend_spec {a b δ : Prop} (h : ∃ w, Square x y z w a b δ) :
    Square x y z (extend x y z a b δ) a b δ := by
  rw [extend,dif_pos h]
  exact h.choose_spec

lemma grid_zero (f : ℕ → ℕ) (u : ℕ) : grid f u 0 = vac := by cases u <;> rw [grid]

variable {f g : ℕ → ℕ}

lemma seen_succ (f : ℕ → ℕ) (u v : ℕ) :
    seen f (u+1) v ↔ seen f u v ∨ f u = v := by
  constructor
  · rintro ⟨i,hi,he⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
    · exact Or.inr he
    · exact Or.inl ⟨_,h,he⟩
  · rintro (⟨i,hi,he⟩|he)
    · exact ⟨i,by omega,he⟩
    · exact ⟨u,by omega,he⟩

lemma squares (hf : Function.Injective f) (u v : ℕ) :
    Square (grid f u v) (grid f u (v+1)) (grid f (u+1) v) (grid f (u+1) (v+1))
      (seen f u v) (f u < v) (f u = v) := by
  induction u generalizing v with
  | zero | succ u ih =>
    induction v with
    | zero | succ v ih' =>
      conv => arg 4; rw [grid_succ]
      apply extend_spec
      apply square
      · solve | simp [Step,seen,grid] | simpa only [seen_succ] using (ih _).2.1
      · solve | simp [Step,grid_zero] | simpa only [Nat.lt_succ_iff,le_iff_lt_or_eq] using ih'.1
      · intro h
        refine ⟨?_,by omega⟩
        rintro ⟨i,hi,he⟩
        have := hf (he.trans h.symm)
        omega

lemma grid_inj (hf : Function.Injective f) (hg : Function.Injective g) (n : ℕ)
    (hr : ∀ u ≤ n, grid f u n = grid g u n)
    (hb : ∀ v ≤ n, grid f n v = grid g n v) (a : ℕ) (ha : a < n) (h : f a < n) :
    f a = g a := by
  have hh (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) : grid f u v = grid g u v := by
    induction hu using Nat.decreasingInduction generalizing v with
    | self => exact hb v hv
    | of_succ u hu ih =>
      induction hv using Nat.decreasingInduction with
      | self => exact hr u (by omega)
      | of_succ v hv ih' =>
        have hd := (squares hf u v).2.2.2
        rw [ih',ih v (by omega),ih (v+1) (by omega)] at hd
        exact (decode_unique hd (squares hg u v).2.2.2).1
  have hd := (squares hf a (f a)).2.2.2
  rw [hh a (f a+1) ha.le (by omega),hh (a+1) _ (by omega) h.le,
    hh (a+1) _ (by omega) (by omega)] at hd
  exact ((decode_unique hd (squares hg a (f a)).2.2.2).2.mp rfl).symm

/- At grid coordinates u,v use the first u letters and values below v.
The rightmost particle plus one is the optimum increasing length. -/

open List

def row (f : ℕ → ℕ) (u : ℕ) := ofFn (fun i : Fin u => f i)
def fits (f : ℕ → ℕ) (u v : ℕ) (l : List ℕ) :=
  l <+ row f u ∧ l.Pairwise (· < ·) ∧ ∀ a ∈ l, a < v

lemma row_succ (f : ℕ → ℕ) (u : ℕ) : row f (u+1) = row f u ++ [f u] := by
  rw [row,ofFn_succ',concat_eq_append]; rfl

lemma heights (hf : Function.Injective f) (u v : ℕ) :
    (∀ l, fits f u v l → (l.length:ℤ) ≤ rightmost (grid f u v) + 1) ∧
    ∃ l, fits f u v l ∧ (l.length:ℤ) = rightmost (grid f u v) + 1 := by
  induction u generalizing v with
  | zero => simp [grid,vac_top,fits,row]
  | succ u ih =>
    induction v with
    | zero =>
      refine ⟨fun l h => ?_, [],by simp [fits],by simp [grid_zero,vac_top]⟩
      cases l with
      | nil => simp [grid_zero,vac_top]
      | cons a l => exact (Nat.not_lt_zero _ (h.2.2 a (by simp))).elim
    | succ v ih' =>
      obtain ⟨h₁,h₂,h₃,_⟩ := squares hf u v
      have hm := step_mono h₁
      have hm' := step_mono h₂
      constructor
      · rintro l ⟨hl,hp,ha⟩
        rw [row_succ] at hl
        obtain ⟨p,q,rfl,hs,hq⟩ := sublist_append_iff.mp hl
        rcases sublist_singleton.mp hq with rfl|rfl
        · simp only [append_nil] at hp ha ⊢
          exact ((ih _).1 p ⟨hs,hp,ha⟩).trans (by omega)
        have hx := ha (f u) (by simp)
        obtain ⟨hp,_,hh⟩ := pairwise_append.mp hp
        have hb (a) (h : a ∈ p) : a < f u := hh a h _ (by simp)
        by_cases e : f u = v
        · have h := (ih v).1 p ⟨hs,hp,fun a h => e ▸ hb a h⟩
          simp only [e,if_true] at h₃
          simp only [length_append,length_cons,length_nil]
          omega
        · apply (ih'.1 _ ?_).trans (by omega)
          exact ⟨by rw [row_succ]; exact hs.append_right _,pairwise_append.mpr
            ⟨hp,by simp,hh⟩,fun a h => by
              rcases mem_append.mp h with h|h
              · exact (hb a h).trans (by omega)
              · simp at h; omega⟩
      rw [h₃]
      split
      · rename_i e
        obtain ⟨l,⟨hl,hp,ha⟩,he⟩ := (ih v).2
        refine ⟨l ++ [f u], ⟨by rw [row_succ]; exact hl.append_right _,?_,?_⟩,
          by simp; omega⟩
        · exact pairwise_append.mpr ⟨hp,by simp,by simpa [e] using ha⟩
        · intro a h
          rcases mem_append.mp h with h|h
          · exact Nat.lt_succ_of_lt (ha a h)
          · simp at h; omega
      · rcases le_total (rightmost (grid f (u+1) v)) (rightmost (grid f u (v+1))) with h|h
        · obtain ⟨l,⟨hl,hp,ha⟩,he⟩ := (ih (v+1)).2
          exact ⟨l,⟨by rw [row_succ]; exact hl.trans (sublist_append_left ..),hp,ha⟩,by omega⟩
        · obtain ⟨l,⟨hl,hp,ha⟩,he⟩ := ih'.2
          exact ⟨l,⟨hl,hp,fun a h => Nat.lt_succ_of_lt (ha a h)⟩,by omega⟩

def band (n : ℕ) := Finset.Ico (-(n:ℤ)-1) (n:ℤ)
def bounded (n : ℕ) (x : State) :=
  (∀ i : ℤ, i < -(n:ℤ) → x.occ i) ∧ ∀ i, x.occ i → i < (n:ℤ)

lemma in_band {n : ℕ} (hx : bounded n x) (h : Free x i) : i ∈ band n := by
  refine Finset.mem_Ico.mpr ⟨?_,hx.2 i h.1⟩
  by_contra! hn
  exact h.2 (hx.1 _ (by omega))

lemma move_bound {n : ℕ} (hx : bounded n x) (h : Free x i) : bounded (n+1) (move i x) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp (in_band hx h)
  constructor
  · intro j hj
    exact (move_other (by omega) (by omega)).mpr (hx.1 j (by omega))
  · intro j hj
    by_contra! h'
    have := hx.2 j ((move_other (by omega) (by omega)).mp hj)
    omega

abbrev Path := List State
def terminal (p : Path) := p.headD vac
def steps (n : ℕ) (x : State) := (band n).filter (Free x)
def follow (p : Path) (i : ℤ) := move i (terminal p) :: p
def walks : ℕ → Finset Path
  | 0 => {[vac]}
  | n+1 => (walks n).biUnion fun p => (steps n (terminal p)).image (follow p)

lemma walk_bound {n : ℕ} {p : Path} (hp : p ∈ walks n) : bounded n (terminal p) := by
  induction n generalizing p with
  | zero =>
    simp [walks] at hp
    subst p
    simp [bounded,terminal,vac]
  | succ n ih =>
    obtain ⟨q,hq,hh⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
    exact move_bound (ih hq) (Finset.mem_filter.mp hi).2

def trace (d : ℕ → State) : ℕ → Path
  | 0 => [d 0]
  | n+1 => d (n+1) :: trace d n

lemma trace_end (d : ℕ → State) (n : ℕ) : terminal (trace d n) = d n := by
  cases n <;> rfl

lemma trace_mem (d : ℕ → State) (h : d 0 = vac) (n : ℕ)
    (hs : ∀ u < n, Goes (d u) (d (u+1))) : trace d n ∈ walks n := by
  induction n with
  | zero => simp [trace,walks,h]
  | succ n ih =>
    have hp := ih (fun u hu => hs u (by omega))
    obtain ⟨i,hi,he⟩ := hs n (by omega)
    have hb := walk_bound hp
    rw [trace_end] at hb
    refine Finset.mem_biUnion.mpr ⟨_,hp,Finset.mem_image.mpr ⟨i,?_,?_⟩⟩
    · rw [trace_end]
      exact Finset.mem_filter.mpr ⟨in_band hb hi,hi⟩
    · rw [follow,trace_end,trace,he]

lemma trace_inj {d d' : ℕ → State} {n : ℕ} (he : trace d n = trace d' n) :
    ∀ u ≤ n, d u = d' u := by
  induction n with
  | zero => simpa [trace] using he
  | succ n ih =>
    rw [trace,trace,cons.injEq] at he
    intro u hu
    rcases hu.eq_or_lt with rfl|hl
    · exact he.1
    · exact ih he.2 u (by omega)

variable {n : ℕ}
def seqOf (σ : Equiv.Perm (Fin n)) (a : ℕ) := if h : a < n then (σ ⟨a,h⟩).val else a

lemma seq_inj (σ : Equiv.Perm (Fin n)) : Function.Injective (seqOf σ) := by
  intro a b e
  unfold seqOf at e
  split_ifs at e with h h'
  · exact congrArg Fin.val (σ.injective (Fin.ext e))
  all_goals omega

def pairs (n : ℕ) := (walks n ×ˢ walks n).filter fun p => terminal p.1 = terminal p.2

def rsk (σ : Equiv.Perm (Fin n)) :=
  (trace (fun u => grid (seqOf σ) u n) n,trace (grid (seqOf σ) n) n)

lemma rsk_mem (σ : Equiv.Perm (Fin n)) : rsk σ ∈ pairs n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,by simp [rsk,trace_end]⟩
  · apply trace_mem _ (by rw [grid])
    intro u hu
    cases n with
    | zero => omega
    | succ n =>
      have ht := (squares (seq_inj σ) u n).1
      have hl : seqOf σ u < n+1 := by rw [seqOf,dif_pos hu]; exact Fin.isLt _
      rwa [Step,if_pos (show seqOf σ u < n ∨ seqOf σ u = n by omega)] at ht
  · apply trace_mem _ (grid_zero ..)
    intro v hv
    cases n with
    | zero => omega
    | succ n =>
      have ht := (squares (seq_inj σ) n v).2.1
      have hs : seen (seqOf σ) (n+1) v := by
        refine ⟨(σ.symm ⟨v,hv⟩).val,Fin.isLt _,?_⟩
        rw [seqOf,dif_pos (Fin.isLt _)]
        simp
      rw [seen_succ] at hs
      rwa [Step,if_pos hs] at ht

lemma rsk_inj (n : ℕ) : Function.Injective (@rsk n) := by
  intro σ τ he
  obtain ⟨hr,hb⟩ := Prod.mk.inj he
  ext a
  have hh : seqOf σ a.val < n := by simp [seqOf]
  simpa [seqOf] using grid_inj (seq_inj σ) (seq_inj τ) n (trace_inj hr) (trace_inj hb)
    a.val a.isLt hh

lemma walks_sum {M : Type} [AddCommMonoid M] (u : State → M) (n : ℕ) :
    ∑ p ∈ walks (n+1), u (terminal p) =
      ∑ p ∈ walks n, ∑ i ∈ steps n (terminal p), u (move i (terminal p)) := by
  rw [walks,Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_image]
    · rfl
    intro i hi j hj he
    exact move_inj (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (cons.inj he).1
  intro p hp q hq hn
  apply Finset.disjoint_left.mpr
  intro r hr hr'
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hr'
  exact hn (cons.inj e).2.symm

/- 2. Operators on finite linear combinations of states

The sign counts occupied sites strictly to the right. Anticommuting
signed flips implement creation and annihilation. A rightward move
has two cancelling signs. -/

def above (x : State) (i : ℤ) := {j | i<j ∧ x.occ j}
def sign (i : ℤ) (x : State) := (-1:ℝ)^(above x i).ncard

lemma above_fin (x : State) (i : ℤ) : (above x i).Finite := by
  obtain ⟨b,h⟩ := x.hi
  exact (Set.finite_Ioc i b).subset (fun j hj => ⟨hj.1,h j hj.2⟩)

lemma sign_sq (i : ℤ) (x : State) : sign i x * sign i x = 1 := by
  rw [sign,← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma sign_same (h : j ≤ i) (x : State) : sign i (flipAt j x) = sign i x := by
  unfold sign
  have hh : above (flipAt j x) i = above x i := by
    ext l
    simp only [above,Set.mem_ofPred_eq,flip_occ]
    split <;> grind
  rw [hh]

lemma sign_add (h : i < j) (hp : ¬x.occ j) : sign i (flipAt j x) = - sign i x := by
  have hh : above (flipAt j x) i = insert j (above x i) := by
    ext l
    simp only [above,Set.mem_ofPred_eq,Set.mem_insert_iff,flip_occ]
    split <;> grind
  rw [sign,hh,Set.ncard_insert_of_notMem (fun h => hp h.2) (above_fin x i),pow_succ,sign]
  ring

lemma sign_neg (h : i < j) (x : State) : sign i (flipAt j x) = - sign i x := by
  by_cases he : x.occ j
  · have ht := sign_add (x := flipAt j x) h (by simp [flip_occ,he])
    rw [flip_twice] at ht
    linarith
  exact sign_add h he

lemma sign_adj (h : ¬x.occ (i+1)) : sign (i+1) x = sign i x := by
  have hh : above x (i+1) = above x i := by
    ext l
    simp only [above,Set.mem_ofPred_eq]
    grind
  rw [sign,hh,sign]

abbrev Vec := State →₀ ℝ
abbrev Op := Module.End ℝ Vec
def ket (x : State) : Vec := Finsupp.single x 1
def ip : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x => Finsupp.lapply x

lemma ip_ket (x : State) (v : Vec) : ip (ket x) v = v x := by
  rw [ip,ket,Finsupp.linearCombination_single,one_smul]; rfl

lemma ip_pair (x y : State) : ip (ket x) (ket y) = if x=y then 1 else 0 := by
  rw [ip_ket,ket,Finsupp.single_apply]; simp [eq_comm]

lemma single_ket (x : State) (b : ℝ) : Finsupp.single x b = b • ket x := by
  simp [ket,Finsupp.smul_single]

lemma vec_ext {M : Type} [AddCommMonoid M] [Module ℝ M] {a b : Vec →ₗ[ℝ] M}
    (h : ∀ x, a (ket x) = b (ket x)) : a=b := by
  apply Finsupp.lhom_ext
  intro x r
  rw [single_ket,map_smul,map_smul,h]

lemma ip_symm (u v : Vec) : ip u v = ip v u := by
  have h : ip = ip.flip := by
    apply vec_ext
    intro x
    apply vec_ext
    intro y
    simp [ip_pair,eq_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

def field (p : Prop) (i : ℤ) : Op :=
  Finsupp.linearCombination ℝ fun x => if x.occ i ↔ p then sign i x • ket (flipAt i x) else 0

def A := field True
def C := field False

lemma field_ket (p : Prop) (i : ℤ) (x : State) :
    field p i (ket x) = if x.occ i ↔ p then sign i x • ket (flipAt i x) else 0 := by
  rw [field,ket,Finsupp.linearCombination_single,one_smul]

lemma field_swap (p q : Prop) (he : i ≠ j) : field p i * field q j = -(field q j * field p i) := by
  apply vec_ext
  intro x
  have hs : sign j x * sign i (flipAt j x) = -(sign i x * sign j (flipAt i x)) := by
    rcases lt_or_gt_of_ne he with h|h
    · rw [sign_neg h,sign_same h.le]; ring
    · rw [sign_neg h,sign_same h.le]; ring
  simp only [Module.End.mul_apply,LinearMap.neg_apply,field_ket]
  split_ifs with h h' <;>
    simp only [map_zero,neg_zero,map_smul,field_ket,flip_occ,if_neg he,if_neg (Ne.symm he)]
  all_goals split_ifs
  all_goals first | tauto | simp only [smul_smul,hs,neg_smul,smul_zero,neg_zero,flip_comm i j]

lemma field_same (p q : Prop) (i : ℤ) (x : State) :
    (field p i * field q i) (ket x) = if (x.occ i ↔ q) ∧ (¬x.occ i ↔ p) then ket x else 0 := by
  simp only [Module.End.mul_apply,field_ket]
  split <;> simp only [map_zero,map_smul,field_ket,flip_occ,if_true,
    sign_same le_rfl,flip_twice]
  all_goals split_ifs <;> first | solve | simp [smul_smul,sign_sq] | tauto

lemma self_swap (p : Prop) (i j : ℤ) : field p i * field p j = -(field p j * field p i) := by
  by_cases h : i=j
  · subst j
    apply vec_ext
    intro x
    rw [LinearMap.neg_apply,field_same]
    split
    · tauto
    · simp
  exact field_swap _ _ h

lemma cc (i j : ℤ) : C i * C j = -(C j * C i) := self_swap ..
lemma aa (i j : ℤ) : A i * A j = -(A j * A i) := self_swap ..

lemma ac (i j : ℤ) : A i * C j = (if i=j then 1 else 0) - C j * A i := by
  by_cases h : i=j
  · subst j
    apply vec_ext
    intro x
    rw [if_pos rfl,LinearMap.sub_apply,Module.End.one_apply,A,C,field_same,field_same]
    by_cases he : x.occ i <;> simp [he]
  rw [if_neg h]
  refine Eq.trans ?_ (zero_sub (C j * A i)).symm
  exact field_swap _ _ h

lemma number (i : ℤ) (x : State) :
    (C i * A i) (ket x) = if x.occ i then ket x else 0 := by
  rw [A,C,field_same]; simp

lemma hop (i : ℤ) (x : State) :
    (C (i+1) * A i) (ket x) = if Free x i then ket (move i x) else 0 := by
  by_cases h : x.occ i
  · by_cases he : x.occ (i+1) <;>
      simp [A,C,Module.End.mul_apply,field_ket,h,he,Free,flip_occ,move,
        sign_same (show i ≤ i+1 by omega),smul_smul]
    rw [sign_adj he,sign_sq,one_smul]
  simp [A,Module.End.mul_apply,field_ket,h,Free]

/- U and D use a finite interval of sites. For each identity we take it
large enough to contain every move relevant to the argument. -/

def Adj (a b : Op) := ∀ u v, ip (a u) v = ip u (b v)

lemma Adj.rev {a b : Op} (h : Adj a b) : Adj b a := fun u v => by
  rw [ip_symm,←h v u,ip_symm]

lemma ca_adj (i : ℤ) : Adj (C i) (A i) := by
  have h : ip.comp (C i) = (ip.flip.comp (A i)).flip := by
    apply vec_ext
    intro x
    apply vec_ext
    intro y
    simp only [LinearMap.comp_apply,LinearMap.flip_apply,A,C,field_ket,
      iff_true,iff_false]
    have he : x=flipAt i y ↔ flipAt i x = y :=
      ⟨by rintro rfl; rw [flip_twice], by rintro rfl; rw [flip_twice]⟩
    by_cases hh : flipAt i x = y
    · subst y
      by_cases hp : x.occ i <;> simp [flip_occ,hp,ip_pair,flip_twice,sign_same le_rfl]
    split_ifs <;> simp [ip_pair,hh,he]
  exact fun u v => DFunLike.congr_fun (DFunLike.congr_fun h u) v

def U (n : ℕ) : Op := ∑ i ∈ band n, C (i+1) * A i
def D (n : ℕ) : Op := ∑ i ∈ band n, C i * A (i+1)
def V (n : ℕ) : Vec := ∑ p ∈ walks n, ket (terminal p)

lemma ud_adj (n : ℕ) : Adj (U n) (D n) := by
  intro u v
  simp only [U,D,LinearMap.sum_apply,map_sum,Module.End.mul_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [ca_adj _,(ca_adj _).rev])

lemma V_zero : V 0 = ket vac := by simp [V,walks,terminal]

lemma V_succ {m : ℕ} (hn : n ≤ m) : U m (V n) = V (n+1) := by
  rw [V,V,walks_sum,map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [U,LinearMap.sum_apply]
  simp only [hop,← Finset.sum_filter]
  have he : (band m).filter (Free (terminal p)) = steps n (terminal p) := by
    ext i
    simp only [steps,Finset.mem_filter]
    refine ⟨fun h => ⟨in_band (walk_bound hp) h.2,h.2⟩,fun ⟨h,g⟩ => ⟨?_,g⟩⟩
    simp only [band,Finset.mem_Ico] at h ⊢
    omega
  rw [he]

lemma D_vac (m : ℕ) : D m (ket vac) = 0 := by
  rw [D,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Module.End.mul_apply,A,C,field_ket,iff_true]
  by_cases h : vac.occ (i+1)
  · have hi : vac.occ i := by change i+1 < 0 at h; change i<0; omega
    simp [h,hi,flip_occ,field_ket]
  simp [h]

lemma c_help {R : Type} [Ring R] (a b c : R) (p : Prop) [Decidable p] :
    a * ((if p then 1 else 0) - b * c) - -(a * b) * c = if p then a else 0 := by
  split <;> noncomm_ring

lemma a_help {R : Type} [Ring R] (a b c : R) (p : Prop) [Decidable p] :
    a * -(b * c) - ((if p then 1 else 0) - a * b) * c = if p then -c else 0 := by
  split <;> noncomm_ring

lemma c_move (i j k : ℤ) :
    C i * A j * C k - C k * (C i * A j) = if j=k then C i else 0 := by
  rw [mul_assoc,ac,← mul_assoc (C k),cc k i]
  exact c_help (C i) (C k) (A j) (j=k)

lemma a_move (i j k : ℤ) :
    C i * A j * A k - A k * (C i * A j) = if k=i then -A j else 0 := by
  rw [mul_assoc,aa j k,← mul_assoc (A k),ac]
  exact a_help (C i) (A k) (A j) (k=i)

lemma leib {R : Type} [Ring R] (a b c : R) : a*(b*c) - b*c*a = (a*b-b*a)*c + b*(a*c-c*a) := by
  noncomm_ring

lemma swap_hops (i j : ℤ) :
    C i * A (i+1) * (C (j+1) * A j) - C (j+1) * A j * (C i * A (i+1)) =
    if i=j then C j * A j - C (j+1) * A (j+1) else 0 := by
  have hl (a b c : Op) : a*(b*c) - b*c*a = (a*b-b*a)*c + b*(a*c-c*a) := leib a b c
  rw [hl,c_move,a_move]
  by_cases h : i=j
  · subst j
    simp only [if_true]
    have hh {R : Type} [Ring R] (a b c : R) : a + b * -c = a - b*c := by
      rw [mul_neg,sub_eq_add_neg]
    exact hh (C i * A i) (C (i+1)) (A (i+1))
  simp [h,Ne.symm h]

lemma telesc {R : Type} [AddCommGroup R] (a b : ℤ) (h : a ≤ b) (g : ℤ → R) :
    ∑ i ∈ Finset.Ico a b, (g i - g (i+1)) = g a - g b := by
  rw [Finset.sum_sub_distrib,Finset.sum_Ico_add']
  have e : insert b (Finset.Ico a b) = insert a (Finset.Ico (a+1) (b+1)) := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_Ico]
    omega
  have he := congrArg (fun s => ∑ i ∈ s, g i) e
  rw [Finset.sum_insert (by simp),Finset.sum_insert (by simp)] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (g b)]; exact he)

/- The commutator telescopes to a difference of occupations at the
boundary. On paths of length n this acts as the identity for m at least n.
Consequently the squared norm of the path vector is n factorial. -/

lemma sub_sums (s : Finset ℤ) (f g : ℤ → Op) :
    ∑ i ∈ s, f i - ∑ i ∈ s, g i = ∑ i ∈ s, (f i - g i) :=
  (Finset.sum_sub_distrib (s := s) (f := f) (g := g)).symm

lemma du (m : ℕ) : D m * U m - U m * D m =
    C (-(m:ℤ)-1) * A (-(m:ℤ)-1) - C m * A m := by
  rw [U,Finset.mul_sum,Finset.sum_mul,sub_sums]
  refine Eq.trans ?_ (telesc (-(m:ℤ)-1) m (by omega) (fun i => C i * A i))
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [D,Finset.sum_mul,Finset.mul_sum,sub_sums]
  simp only [swap_hops]
  rw [Finset.sum_ite_eq',if_pos (show j ∈ band m from hj)]

lemma duV {m : ℕ} (h : n ≤ m) : D m (U m (V n)) - U m (D m (V n)) = V n := by
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← LinearMap.sub_apply,du]
  conv => rhs; rw [V]
  rw [V,map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hl,hu⟩ := walk_bound hp
  have he : ¬(terminal p).occ (m:ℤ) := fun hh => by have := hu _ hh; omega
  rw [LinearMap.sub_apply,number,number,if_pos (hl _ (by omega)),if_neg he,sub_zero]

lemma DV {m : ℕ} (h : n ≤ m) : D m (V (n+1)) = ((n:ℝ)+1) • V n := by
  have ht := duV h
  rw [V_succ h] at ht
  induction n with
  | zero =>
    rw [V_zero,D_vac,map_zero,sub_zero] at ht
    simpa [V_zero] using ht
  | succ n ih =>
    rw [ih (by omega) (by rw [← V_succ (show n ≤ m by omega)]; exact duV (by omega)),
      map_smul,V_succ (show n ≤ m by omega)] at ht
    rw [sub_eq_iff_eq_add.mp ht,Nat.cast_succ,add_comm (V (n+1)),add_smul ((n:ℝ)+1) 1,one_smul]

lemma ortho (n m : ℕ) : ip (V n) (V m) = if n=m then (n.factorial:ℝ) else 0 := by
  have hz (k : ℕ) : ip (V (k+1)) (V 0) = 0 := by
    rw [← V_succ le_rfl,ud_adj k,V_zero,D_vac,map_zero]
  induction n generalizing m with
  | zero =>
    cases m
    · simp [V_zero,ip_pair]
    · rw [ip_symm,hz]; simp
  | succ n ih =>
    cases m with
    | zero => rw [hz]; simp
    | succ m =>
      rw [← V_succ (le_max_left n m),ud_adj (max n m),DV (le_max_right n m),
        map_smul,smul_eq_mul,ih]
      by_cases h : n=m
      · simp [h,Nat.factorial_succ]
      simp [h]

lemma normV (n : ℕ) : ip (V n) (V n) = (n.factorial:ℝ) := by simp [ortho]

/- Counting now upgrades the injective growth diagram to a bijection. -/

lemma ip_diagonal {a : Op} {r : State → ℝ} (h : ∀ x, a (ket x) = r x • ket x)
    (n m : ℕ) : ip (V n) (a (V m)) =
    ∑ p ∈ walks n, ∑ q ∈ walks m, if terminal p = terminal q then r (terminal q) else 0 := by
  simp only [V,map_sum,LinearMap.sum_apply,h,map_smul,smul_eq_mul,ip_pair,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]

lemma card_pairs (n : ℕ) : (pairs n).card = n.factorial := by
  have he := ip_diagonal (a := 1) (r := fun _ => 1) (by simp) n n
  rw [Module.End.one_apply,normV] at he
  have hh : ((pairs n).card:ℝ) = n.factorial := by
    rw [he,← show (∑ p ∈ pairs n, (1:ℝ)) = ((pairs n).card:ℝ) by simp,
      pairs,Finset.sum_filter,Finset.sum_product]
  exact_mod_cast hh

lemma rsk_all (n : ℕ) : Finset.univ.image (@rsk n) = pairs n := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hp
    exact rsk_mem σ
  rw [Finset.card_image_of_injective _ (rsk_inj n),card_pairs,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin]

lemma ip_perm {a : Op} {r : State → ℝ} (h : ∀ x, a (ket x) = r x • ket x)
    (n : ℕ) : ip (V n) (a (V n)) =
    ∑ σ : Equiv.Perm (Fin n), r (grid (seqOf σ) n n) := by
  rw [ip_diagonal h]
  have he : (∑ p ∈ pairs n, r (terminal p.2)) =
      ∑ σ : Equiv.Perm (Fin n), r (grid (seqOf σ) n n) := by
    rw [← rsk_all,Finset.sum_image (rsk_inj n).injOn]
    simp only [rsk,trace_end]
  rw [← he,pairs,Finset.sum_filter,Finset.sum_product]

/- 3. Poissonization and correlations

A word of annihilations tests simultaneous occupation. Pair the results
for two label tuples and two path lengths. The norm estimate controls
both the exponential generating series and its derivative. -/

lemma ip_nn (u : Vec) : 0 ≤ ip u u := by
  change 0 ≤ (Finsupp.linearCombination ℝ (fun x => Finsupp.lapply x) u) u
  rw [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply]
  exact Finset.sum_nonneg (fun x _ => by
    change 0 ≤ u x * u x
    exact mul_self_nonneg _)

lemma ip_cs (u v : Vec) : (ip u v)^2 ≤ ip u u * ip v v := by
  have h (b : ℝ) := ip_nn (u - b • v)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    ip_symm v u] at h
  rcases (ip_nn v).eq_or_lt with hz | hp
  · rw [← hz] at h ⊢
    by_cases he : ip u v = 0
    · simp [he]
    specialize h ((ip u u + 1) / ip u v)
    rw [mul_zero,sub_zero,div_mul_cancel₀ _ he] at h
    linarith [ip_nn u]
  specialize h (ip u v / ip v v)
  field_simp at h
  nlinarith

lemma A_norm (i : ℤ) (u : Vec) : ip (A i u) (A i u) ≤ ip u u := by
  have h := ip_nn (C i u)
  rw [ca_adj _,← Module.End.mul_apply,ac,if_pos rfl,LinearMap.sub_apply,
    Module.End.one_apply,map_sub,Module.End.mul_apply,← (ca_adj _).rev] at h
  linarith

def word : {k : ℕ} → (Fin k → ℤ) → Op
  | 0, _ => 1
  | _+1, s => A (s 0) * word (s ∘ Fin.succ)

variable {k : ℕ}

lemma word_norm (s : Fin k → ℤ) (u : Vec) :
    ip (word s u) (word s u) ≤ ip u u := by
  induction k with
  | zero => simp [word]
  | succ k ih => rw [word,Module.End.mul_apply]; exact (A_norm ..).trans (ih _)

def entry (s t : Fin k → ℤ) (n m : ℕ) := ip (word s (V n)) (word t (V m))

lemma entry_bound (s t : Fin k → ℤ) (n m : ℕ) :
    |entry s t n m| ≤ Real.sqrt n.factorial * Real.sqrt m.factorial := by
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine (ip_cs ..).trans ?_
  rw [← normV,← normV]
  exact mul_le_mul (word_norm s _) (word_norm t _) (ip_nn _) (ip_nn _)

/- Commuting U minus D through a word shifts each label by one in
both directions, with opposite signs. -/

def H (n : ℕ) : Op := U n - D n

lemma skew (n : ℕ) (u v : Vec) : ip (H n u) v = - ip u (H n v) := by
  rw [H,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,ud_adj n,(ud_adj n).rev,
    LinearMap.sub_apply,map_sub]
  ring

lemma ahop (i j k : ℤ) :
    A k * (C i * A j) - C i * A j * A k = if k=i then A j else 0 := by
  have h := congrArg Neg.neg (a_move i j k)
  have e (a b : Op) : -(a-b) = b-a := neg_sub a b
  rw [e] at h
  rw [h]
  split
  · exact neg_neg (A j)
  · exact neg_zero (G := Op)

def near (m : ℕ) (i : ℤ) := i ∈ band m ∧ i-1 ∈ band m

lemma ah {m : ℕ} (h : near m i) :
    A i * H m - H m * A i = A (i-1) - A (i+1) := by
  have hu : A i * U m - U m * A i = A (i-1) := by
    rw [U,Finset.mul_sum,Finset.sum_mul,sub_sums]
    simp only [ahop,← sub_eq_iff_eq_add]
    rw [Finset.sum_ite_eq,if_pos h.2]
  have hd : A i * D m - D m * A i = A (i+1) := by
    rw [D,Finset.mul_sum,Finset.sum_mul,sub_sums]
    simp only [ahop]
    rw [Finset.sum_ite_eq,if_pos h.1]
  have hh {R : Type} [Ring R] (a b c : R) :
      a*(b-c)-(b-c)*a = (a*b-b*a)-(a*c-c*a) := by noncomm_ring
  exact (hh (A i) (U m) (D m)).trans (congrArg₂ (· - ·) hu hd)

def shift (s : Fin k → ℤ) (j : Fin k) (d : ℤ) :=
  Function.update s j (s j+d)

lemma shift0 (s : Fin (k+1) → ℤ) (d : ℤ) :
    word (shift s 0 d) = A (s 0 + d) * word (s ∘ Fin.succ) := by
  have e : shift s 0 d ∘ Fin.succ = s ∘ Fin.succ := by ext; simp [shift]
  rw [word,e,shift,Function.update_self]

lemma shiftS (s : Fin (k+1) → ℤ) (j : Fin k) (d : ℤ) :
    word (shift s j.succ d) = A (s 0) * word (shift (s ∘ Fin.succ) j d) := by
  have e : shift s j.succ d ∘ Fin.succ = shift (s ∘ Fin.succ) j d := by
    ext i
    by_cases he : i=j <;> simp [he,shift]
  rw [word,e]
  simp only [shift,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j))]

lemma wh (s : Fin k → ℤ) {m : ℕ} (h : ∀ j, near m (s j)) (u : Vec) :
    word s (H m u) - H m (word s u) =
    ∑ j, (word (shift s j (-1)) u - word (shift s j 1) u) := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    let t := s ∘ Fin.succ
    have e := ih t (fun j => h j.succ)
    have hh := DFunLike.congr_fun (ah (h 0)) (word t u)
    rw [LinearMap.sub_apply,LinearMap.sub_apply,Module.End.mul_apply,
      Module.End.mul_apply] at hh
    rw [word,Fin.sum_univ_succ,shift0,shift0]
    simp only [shiftS,Module.End.mul_apply,← map_sub,← map_sum]
    change A (s 0) (word t (H m u)) - H m (A (s 0) (word t u)) =
      _ + A (s 0) _
    rw [← e,map_sub]
    rw [← show A (s 0) (H m (word t u)) - H m (A (s 0) (word t u)) =
      A (s 0 + -1) (word t u) - A (s 0 + 1) (word t u) from hh]
    abel

def changeAt (s : Fin k → ℤ) (f : (Fin k → ℤ) → ℝ) :=
  ∑ j, (f (shift s j (-1)) - f (shift s j 1))

lemma wh_left (s : Fin k → ℤ) {m : ℕ} (h : ∀ j, near m (s j)) (u v : Vec) :
    ip (word s (H m u)) v =
    changeAt s (fun a => ip (word a u) v) + ip (H m (word s u)) v := by
  rw [sub_eq_iff_eq_add.mp (wh s h u)]
  simp only [map_add,map_sum,map_sub,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.sub_apply,changeAt]

lemma wh_right (s : Fin k → ℤ) {m : ℕ} (h : ∀ j, near m (s j)) (u v : Vec) :
    ip v (word s (H m u)) =
    changeAt s (fun a => ip v (word a u)) + ip v (H m (word s u)) := by
  rw [sub_eq_iff_eq_add.mp (wh s h u)]
  simp only [map_add,map_sum,map_sub,changeAt]

lemma HV (n m : ℕ) (h : n ≤ m) : V (n+1) = H m (V n) + (n:ℝ) • V (n-1) := by
  rw [H,LinearMap.sub_apply,V_succ h]
  cases n
  · simp [V_zero,D_vac]
  · rw [DV (by omega),Nat.cast_succ,Nat.add_sub_cancel,sub_add_cancel]

lemma near_all (s : Fin k → ℤ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ j, near m (s j) := by
  rw [Filter.eventually_all]
  intro j
  filter_upwards [Filter.eventually_ge_atTop ((s j).natAbs+1)] with m hm
  simp only [near,band,Finset.mem_Ico]
  omega

lemma entry_succ (s t : Fin k → ℤ) (n m : ℕ) :
    entry s t (n+1) m + entry s t n (m+1) =
      changeAt s (fun a => entry a t n m) + changeAt t (fun b => entry s b n m) +
      (n:ℝ) * entry s t (n-1) m + (m:ℝ) * entry s t n (m-1) := by
  obtain ⟨p,hs,ht,hn,hm⟩ := ((near_all s).and ((near_all t).and
    ((Filter.eventually_ge_atTop n).and (Filter.eventually_ge_atTop m)))).exists
  unfold entry
  rw [HV n p hn,HV m p hm]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [wh_left s hs,wh_right t ht,skew]
  ring

open Filter Topology

def wt (t : ℝ) (n : ℕ) := t^n / (n.factorial:ℝ)
def dw (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => wt t n

def major (r : ℝ) (n : ℕ) := r^n / Real.sqrt n.factorial

lemma major_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < major r n := by
  unfold major; positivity

lemma summable_major {r : ℝ} (hr : 0 < r) : Summable (major r) := by
  apply summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    (Eventually.of_forall fun n => (major_pos hr n).ne')
  have ht : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  refine (tendsto_const_nhds (x := r) |>.div_atTop ht).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (major_pos hr _).le,Real.norm_of_nonneg (major_pos hr _).le,
    major,major,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.sqrt_mul
      (by positivity),pow_succ]
  field_simp

lemma wt_deriv (n : ℕ) (t : ℝ) : HasDerivAt (fun x => wt x n) (dw t n) t := by
  cases n with
  | zero => simpa [wt,dw] using hasDerivAt_const t (1:ℝ)
  | succ n =>
    have h := ((hasDerivAt_id' t).pow (n+1)).div_const ((n+1).factorial:ℝ)
    have e : dw t (n+1) = ((n+1:ℕ):ℝ) * t^(n+1-1) * 1 / ((n+1).factorial:ℝ) := by
      simp only [dw,wt,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp
    rw [e]
    exact h

lemma wt_bound {r t : ℝ} (hr : 1 ≤ r) (ht : |t| ≤ r) (n : ℕ) :
    |wt t n| * Real.sqrt n.factorial ≤ major (2*r) n ∧
    |dw t n| * Real.sqrt n.factorial ≤ major (2*r) n := by
  have hs (v : ℝ) (m : ℕ) : |v| * Real.sqrt m.factorial ≤ major (2*r) m ↔
      |v| * m.factorial ≤ (2*r)^m := by
    rw [major,le_div_iff₀ (by positivity),mul_assoc,Real.mul_self_sqrt (by positivity)]
  rw [hs,hs,wt,abs_div,abs_pow, Nat.abs_cast,div_mul_cancel₀ _ (by positivity)]
  constructor
  · exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  cases n
  · simp [dw]
  · rename_i n
    rw [dw,wt,abs_div,abs_pow,Nat.abs_cast,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,mul_comm ((n:ℝ)+1),← mul_assoc,div_mul_cancel₀ _ (by positivity),
      mul_pow,mul_comm]
    apply mul_le_mul
    · exact_mod_cast (show n+1 ≤ 2^(n+1) from Nat.lt_two_pow_self.le)
    · exact (pow_le_pow_left₀ (abs_nonneg _) ht n).trans (pow_le_pow_right₀ hr (by omega))
    all_goals positivity

abbrev Idx := ℕ × ℕ

def term (s t : Fin k → ℤ) (p : Idx) (x : ℝ) :=
  wt x p.1 * wt x p.2 * entry s t p.1 p.2

def dterm (s t : Fin k → ℤ) (p : Idx) (x : ℝ) :=
  (dw x p.1 * wt x p.2 + wt x p.1 * dw x p.2) * entry s t p.1 p.2

def raw (s t : Fin k → ℤ) (x : ℝ) := ∑' p, term s t p x

def bound2 (r : ℝ) (p : Idx) := major (2*r) p.1 * major (2*r) p.2

lemma bound_sum {r : ℝ} (hr : 1 ≤ r) : Summable (bound2 r) :=
  (summable_major (r := 2*r) (by linarith)).mul_of_nonneg
    (summable_major (by linarith)) (fun n => (major_pos (by linarith) n).le)
    (fun n => (major_pos (by linarith) n).le)

lemma bound_term (s t : Fin k → ℤ) (p : Idx) {r a b : ℝ} (hr : 1 ≤ r)
    (ha : |a| * Real.sqrt p.1.factorial ≤ major (2*r) p.1)
    (hb : |b| * Real.sqrt p.2.factorial ≤ major (2*r) p.2) :
    ‖a*b*entry s t p.1 p.2‖ ≤ bound2 r p := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (entry_bound ..) (by positivity : 0 ≤ |a| * |b|)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul ha hb (by positivity) (major_pos (by linarith) _).le

lemma sum_term (s t : Fin k → ℤ) (x : ℝ) : Summable (fun p => term s t p x) := by
  have h : 1 ≤ |x|+1 := by linarith [abs_nonneg x]
  have h' := wt_bound h (show |x| ≤ |x|+1 by linarith)
  exact Summable.of_norm_bounded (bound_sum h)
    (fun p => bound_term s t p h (h' _).1 (h' _).1)

lemma raw_deriv (s t : Fin k → ℤ) (x : ℝ) :
    HasDerivAt (raw s t) (∑' p, dterm s t p x) x := by
  let r := |x|+1
  have hr : 1 ≤ r := by unfold r; linarith [abs_nonneg x]
  have hx : x ∈ Set.Ioo (-r) r := abs_lt.mp (by unfold r; linarith)
  apply hasDerivAt_tsum_of_isPreconnected (g := term s t) (g' := dterm s t)
    ((bound_sum hr).add (bound_sum hr)) isOpen_Ioo isPreconnected_Ioo _ _ hx (sum_term _ _ x) hx
  · exact fun p y _ => ((wt_deriv p.1 y).mul (wt_deriv p.2 y)).mul_const _
  intro p y hy
  have h := wt_bound hr (abs_lt.mpr hy).le
  rw [dterm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (bound_term s t p hr (h _).2 (h _).1)
    (bound_term s t p hr (h _).1 (h _).2))

def nextL (p : Idx) : Idx := (p.1+1,p.2)
def nextR (p : Idx) : Idx := (p.1,p.2+1)

lemma sumL {a : Idx → ℝ} {z : ℝ} (h : ∀ m, a (0,m) = 0) :
    HasSum (fun p => a (nextL p)) z ↔ HasSum a z := by
  apply Function.Injective.hasSum_iff (g := nextL)
  · rintro ⟨n,m⟩ ⟨i,j⟩ hg
    simpa [nextL] using hg
  · rintro ⟨_|n,m⟩ hp
    · exact h m
    · exact (hp ⟨(n,m),rfl⟩).elim

lemma sumR {a : Idx → ℝ} {z : ℝ} (h : ∀ m, a (m,0) = 0) :
    HasSum (fun p => a (nextR p)) z ↔ HasSum a z := by
  apply Function.Injective.hasSum_iff (g := nextR)
  · rintro ⟨n,m⟩ ⟨i,j⟩ hg
    simpa [nextR] using hg
  · rintro ⟨n,_|m⟩ hp
    · exact h n
    · exact (hp ⟨(n,m),rfl⟩).elim

lemma wt_succ (x : ℝ) (n : ℕ) : wt x (n+1) * ((n:ℝ)+1) = x * wt x n := by
  rw [wt,wt,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

lemma sum_entry (s t : Fin k → ℤ) (x : ℝ) :
    HasSum (fun p => term s t p x) (raw s t x) := (sum_term ..).hasSum

lemma lowerL (s t : Fin k → ℤ) (x : ℝ) :
    HasSum (fun p : Idx => wt x p.1 * wt x p.2 * (p.1 * entry s t (p.1-1) p.2))
      (x * raw s t x) := by
  rw [← sumL (by simp)]
  refine ((sum_entry s t x).mul_left x).congr_fun fun p => ?_
  simp only [nextL,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,term]
  linear_combination wt x p.2 * entry s t p.1 p.2 * wt_succ x p.1

lemma lowerR (s t : Fin k → ℤ) (x : ℝ) :
    HasSum (fun p : Idx => wt x p.1 * wt x p.2 * (p.2 * entry s t p.1 (p.2-1)))
      (x * raw s t x) := by
  rw [← sumR (by simp)]
  refine ((sum_entry s t x).mul_left x).congr_fun fun p => ?_
  simp only [nextR,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,term]
  linear_combination wt x p.1 * entry s t p.1 p.2 * wt_succ x p.2

lemma change_sum (s : Fin k → ℤ) (g : (Fin k → ℤ) → Idx → ℝ) (z : (Fin k → ℤ) → ℝ)
    (hg : ∀ a, HasSum (g a) (z a)) :
    HasSum (fun p => changeAt s (fun a => g a p)) (changeAt s z) :=
  hasSum_sum (fun j _ => (hg (shift s j (-1))).sub (hg (shift s j 1)))

lemma change_mul (s : Fin k → ℤ) (g : (Fin k → ℤ) → ℝ) (z : ℝ) :
    z * changeAt s g = changeAt s (fun a => z * g a) := by
  simp only [changeAt,Finset.mul_sum,mul_sub]

lemma dsum (s t : Fin k → ℤ) (x : ℝ) :
    HasSum (fun p => dterm s t p x)
      (changeAt s (fun a => raw a t x) + changeAt t (fun a => raw s a x) +
        x * raw s t x + x * raw s t x) := by
  let g (p : Idx) := dw x p.1 * wt x p.2 * entry s t p.1 p.2
  let f (p : Idx) := wt x p.1 * dw x p.2 * entry s t p.1 p.2
  have hx : 1 ≤ |x|+1 := by linarith [abs_nonneg x]
  have hb := wt_bound hx (show |x| ≤ |x|+1 by linarith)
  have hg : Summable g := Summable.of_norm_bounded (bound_sum hx)
    (fun p => bound_term s t p hx (hb _).2 (hb _).1)
  have hf : Summable f := Summable.of_norm_bounded (bound_sum hx)
    (fun p => bound_term s t p hx (hb _).1 (hb _).2)
  have hl := (sumL (a := g) (by simp [g,dw])).mpr hg.hasSum
  have hr := (sumR (a := f) (by simp [f,dw])).mpr hf.hasSum
  have hh := (((change_sum s (fun a p => term a t p x) _ (fun a => sum_entry a t x)).add
    (change_sum t (fun a p => term s a p x) _ (fun a => sum_entry s a x))).add
    (lowerL s t x)).add (lowerR s t x)
  have he : (∑' p, g p) + (∑' p, f p) =
      changeAt s (fun a => raw a t x) + changeAt t (fun a => raw s a x) +
        x * raw s t x + x * raw s t x := by
    apply (hl.add hr).unique
    convert hh using 1
    funext p
    simp only [g,f,term,nextL,nextR,dw]
    rw [← mul_add,entry_succ]
    simp only [mul_add,change_mul]
  rw [← he]
  simpa only [g,f,dterm,add_mul] using hg.hasSum.add hf.hasSum

/- Normalizing by the exponential of minus the squared parameter
cancels both lowering terms. Only the shifts remain. -/

def corr (x : ℝ) (s t : Fin k → ℤ) := Real.exp (-(x^2)) * raw s t x

def evolves (K : ℝ → (Fin k → ℤ) → (Fin k → ℤ) → ℝ) :=
  ∀ x s t, HasDerivAt (fun y => K y s t)
    (changeAt s (fun a => K x a t) + changeAt t (fun b => K x s b)) x

lemma evolution (k : ℕ) : evolves (@corr k) := by
  intro x s t
  have h := raw_deriv s t x
  rw [(dsum s t x).tsum_eq] at h
  convert (((hasDerivAt_id' x).pow 2).neg.exp.mul h) using 1 <;> try rfl
  simp only [corr,← change_mul,Pi.neg_apply,Pi.pow_apply]
  ring

lemma corr_zero (s t : Fin k → ℤ) : corr 0 s t = entry s t 0 0 := by
  rw [corr,raw,tsum_eq_single (0,0)]
  · simp [term,wt]
  rintro ⟨n,m⟩ hp
  cases n <;> cases m <;> simp_all [term,wt]

lemma bound_corr {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    ∃ c : ℝ, ∀ x ∈ Set.Icc 0 r, ∀ s t : Fin k → ℤ, |corr x s t| ≤ c := by
  refine ⟨∑' p, bound2 r p,fun x hx s t => ?_⟩
  have h := wt_bound hr (show |x| ≤ r by rw [abs_of_nonneg hx.1]; exact hx.2)
  rw [corr,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (sq_nonneg _))))
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (sum_term s t x).norm).trans
    ((sum_term s t x).norm.tsum_le_tsum
      (fun p => bound_term s t p hr (h _).1 (h _).1) (bound_sum hr))

/- Uniqueness on a bounded time interval follows by iterating the
differential inequality. After n iterations the bound has denominator n
factorial, uniformly over the infinitely many label tuples. -/

lemma derive_le {f g df dg : ℝ → ℝ} {r : ℝ} (h0 : f 0 ≤ g 0)
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (h : ∀ x ∈ Set.Icc 0 r, df x ≤ dg x) (y : ℝ) (hy : y ∈ Set.Icc 0 r) :
    f y ≤ g y := by
  have hd (x : ℝ) := (hg x).sub (hf x)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => sub_nonneg.mpr (h x (interior_subset hx)))
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans
    (hm (Set.left_mem_Icc.mpr (hy.1.trans hy.2)) hy hy.1))

lemma change_bound (s : Fin k → ℤ) (f g : (Fin k → ℤ) → ℝ) {c : ℝ}
    (h : ∀ a, |f a - g a| ≤ c) :
    |changeAt s f - changeAt s g| ≤ k * (c+c) := by
  rw [changeAt,changeAt,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply le_trans _ (show ∑ _ : Fin k, (c+c) ≤ (k:ℝ)*(c+c) by simp [mul_add])
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (h _) (h _))

lemma unique {f g : ℝ → (Fin k → ℤ) → (Fin k → ℤ) → ℝ} (hf : evolves f) (hg : evolves g)
    (he : ∀ s t, f 0 s t = g 0 s t) {r B : ℝ}
    (hb : ∀ x ∈ Set.Icc 0 r, ∀ s t, |f x s t - g x s t| ≤ B)
    (y : ℝ) (hy : y ∈ Set.Icc 0 r) (s t : Fin k → ℤ) : f y s t = g y s t := by
  let a := 4*(k:ℝ)
  have ha (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc 0 r) (u v : Fin k → ℤ) :
      |f x u v - g x u v| ≤ B * wt (a*x) n := by
    induction n generalizing x u v with
    | zero => simpa [wt] using hb x hx u v
    | succ n ih =>
      have hd (z : ℝ) := (hf z u v).sub (hg z u v)
      have hs (z : ℝ) := ((wt_deriv (n+1) (a*z)).comp z
        ((hasDerivAt_id' z).const_mul a)).const_mul B
      have h0 : B * wt (a*0) (n+1) = 0 := by simp [wt]
      apply abs_le.mpr
      have h (z : ℝ) (hz : z ∈ Set.Icc 0 r) :=
        (abs_add_le _ _).trans (add_le_add
          (change_bound u (fun w => f z w v) (fun w => g z w v) (fun w => ih z hz w v))
          (change_bound v (f z u) (g z u) (ih z hz u)))
      constructor
      · apply derive_le (f := fun z => -(B * wt (a*z) (n+1)))
          (g := fun z => f z u v - g z u v) (by rw [h0,he]; simp) (fun z => (hs z).neg) hd _ x hx
        intro z hz
        rw [add_sub_add_comm]
        simp only [dw,a]
        unfold a at *
        linarith only [(abs_le.mp (h z hz)).1]
      · apply derive_le (g := fun z => B * wt (a*z) (n+1))
          (f := fun z => f z u v - g z u v) (by rw [h0,he]; simp) hd hs _ x hx
        intro z hz
        rw [add_sub_add_comm]
        simp only [dw,a]
        unfold a at *
        linarith only [(abs_le.mp (h z hz)).2]
  have ht : Tendsto (fun n => B * wt (a*y) n) atTop (𝓝 0) := by
    simpa only [wt,mul_zero] using
      ((Real.summable_pow_div_factorial (a*y)).tendsto_atTop_zero.const_mul B)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto ht
    (Eventually.of_forall fun n => ha n y hy s t)))

/- The initial correlations are determinants. Moving one creation
through a word of annihilations gives expansion along the first row. -/

def vacuumK (i j : ℤ) : ℝ := if i=j ∧ i<0 then 1 else 0
def block {α : Type} (K : α → α → ℝ) (s t : Fin k → α) :=
  Matrix.of fun i j => K (s i) (t j)
def minor {α : Type} (K : α → α → ℝ) (s t : Fin k → α) := (block K s t).det

lemma no_add (hi : i < 0) : C i (ket vac) = 0 := by
  simp [C,field_ket,vac,hi]

lemma no_drop (hi : ¬i < 0) (s : Fin k → ℤ) : A i (word s (ket vac)) = 0 := by
  induction k with
  | zero => simp [word,A,field_ket,vac,hi]
  | succ k ih =>
    rw [word,Module.End.mul_apply,← Module.End.mul_apply,aa,
      LinearMap.neg_apply,Module.End.mul_apply,ih,map_zero,neg_zero]

lemma ca (i j : ℤ) (v : Vec) :
    C i (A j v) = (if i=j then v else 0) - A j (C i v) := by
  have h := DFunLike.congr_fun (ac j i) v
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply] at h
  by_cases e : i=j
  · subst j
    rw [if_pos rfl,Module.End.one_apply] at h
    rw [if_pos rfl,h]
    abel
  rw [if_neg (Ne.symm e),LinearMap.zero_apply] at h
  rw [if_neg e,h]
  abel

lemma pushC (hi : i < 0) (t : Fin (k+1) → ℤ) :
    C i (word t (ket vac)) =
      ∑ j, ((-1:ℝ)^j.val * vacuumK i (t j)) • word (t ∘ j.succAbove) (ket vac) := by
  induction k with
  | zero =>
    rw [word,Module.End.mul_apply,ca,Fin.sum_univ_succ]
    simp [word,no_add hi,vacuumK,hi,ite_smul]
  | succ k ih =>
    rw [word,Module.End.mul_apply,ca,Fin.sum_univ_succ,ih]
    have he (j : Fin (k+1)) :
        word (t ∘ j.succ.succAbove) =
        A (t 0) * word ((t ∘ Fin.succ) ∘ j.succAbove) := by
      have hh : (t ∘ j.succ.succAbove) ∘ Fin.succ = (t ∘ Fin.succ) ∘ j.succAbove := by
        ext l
        simp [Fin.succ_succAbove_succ]
      rw [word,hh,Function.comp_apply,Fin.succ_succAbove_zero]
    simp only [he,Fin.succAbove_zero,Fin.val_zero,pow_zero,one_mul,map_sum,map_smul,
      Fin.val_succ,pow_succ,mul_neg_one,neg_mul,neg_smul,Module.End.mul_apply,
      Function.comp_apply,Finset.sum_neg_distrib,sub_eq_add_neg]
    congr 1
    simp [vacuumK,hi,ite_smul]

lemma vacuum_entry (s t : Fin k → ℤ) :
    ip (word s (ket vac)) (word t (ket vac)) = minor vacuumK s t := by
  induction k with
  | zero => simp [word,ip_pair,minor]
  | succ k ih =>
    rw [minor,Matrix.det_succ_row_zero,word,Module.End.mul_apply]
    by_cases h : s 0 < 0
    · rw [(ca_adj _).rev,pushC h,map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,smul_eq_mul,ih]
      rfl
    rw [no_drop h,map_zero,LinearMap.zero_apply]
    simp [block,vacuumK,h]

lemma start (s t : Fin k → ℤ) : corr 0 s t = minor vacuumK s t := by
  rw [corr_zero,entry,V_zero,vacuum_entry]

/- Differentiate the finite product for each permutation. The same
evolution and initial data identify all correlations from a scalar kernel. -/

def productTerm (K : ℤ → ℤ → ℝ) (σ : Equiv.Perm (Fin k)) (s t : Fin k → ℤ) :=
  ∏ j, K (s (σ j)) (t j)

lemma row_term (K : ℤ → ℤ → ℝ) (σ : Equiv.Perm (Fin k)) (s t : Fin k → ℤ)
    (j : Fin k) (d : ℤ) :
    productTerm K σ (shift s (σ j) d) t =
    (∏ a ∈ Finset.univ.erase j, K (s (σ a)) (t a)) * K (s (σ j)+d) (t j) := by
  unfold productTerm
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  · refine Finset.prod_congr rfl fun a ha => ?_
    rw [shift,Function.update_of_ne (σ.injective.ne (Finset.mem_erase.mp ha).1)]
  simp [shift]

lemma col_term (K : ℤ → ℤ → ℝ) (σ : Equiv.Perm (Fin k)) (s t : Fin k → ℤ)
    (j : Fin k) (d : ℤ) :
    productTerm K σ s (shift t j d) =
    (∏ a ∈ Finset.univ.erase j, K (s (σ a)) (t a)) * K (s (σ j)) (t j+d) := by
  unfold productTerm
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  · refine Finset.prod_congr rfl fun a ha => ?_
    rw [shift,Function.update_of_ne (Finset.mem_erase.mp ha).1]
  simp [shift]

def transport (K : ℝ → ℤ → ℤ → ℝ) :=
  ∀ x i j, HasDerivAt (fun y => K y i j)
    (K x (i-1) j - K x (i+1) j + (K x i (j-1) - K x i (j+1))) x

lemma term_evolves {K : ℝ → ℤ → ℤ → ℝ} (h : transport K)
    (σ : Equiv.Perm (Fin k)) : evolves (fun x => productTerm (K x) σ) := by
  intro x s t
  have ht := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i y => K y (s (σ i)) (t i)) (fun i _ => h x (s (σ i)) (t i))
  apply ht.congr_deriv
  conv => rhs; lhs; rw [changeAt,← Equiv.sum_comp σ]
  rw [changeAt,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [row_term,row_term,col_term,col_term,smul_eq_mul]
  simp only [sub_eq_add_neg,mul_add,mul_neg]

lemma change_total {ι : Type} [Fintype ι] (s : Fin k → ℤ)
    (f : ι → (Fin k → ℤ) → ℝ) (u : ι → ℝ) :
    changeAt s (fun a => ∑ i, u i * f i a) = ∑ i, u i * changeAt s (f i) := by
  simp only [changeAt,← Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]
  rw [Finset.sum_comm]

lemma minor_apply (K : ℤ → ℤ → ℝ) (s t : Fin k → ℤ) :
    minor K s t = ∑ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ:ℤˣ):ℤ) * productTerm K σ s t :=
  Matrix.det_apply' _

lemma det_evolves {K : ℝ → ℤ → ℤ → ℝ} (h : transport K) (k : ℕ) :
    evolves (fun x => @minor k ℤ (K x)) := by
  intro x s t
  simp only [minor_apply]
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun (σ : Equiv.Perm (Fin k)) _ =>
    (term_evolves h σ x s t).const_mul (((Equiv.Perm.sign σ:ℤˣ):ℤ):ℝ))
  apply hh.congr_deriv
  rw [change_total s (fun σ a => productTerm (K x) σ a t),
    change_total t (fun σ b => productTerm (K x) σ s b)]
  simp only [mul_add,Finset.sum_add_distrib]

lemma minor_bound (K : ℤ → ℤ → ℝ) (s t : Fin k → ℤ) (b : ℝ)
    (h : ∀ i j, |K i j| ≤ b) :
    |minor K s t| ≤ (k.factorial:ℝ) * b^k := by
  rw [minor_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans _ (show (∑ _ : Equiv.Perm (Fin k), b^k) ≤ _ by simp [Fintype.card_perm])
  refine Finset.sum_le_sum fun σ _ => ?_
  have he : |(((Equiv.Perm.sign σ:ℤˣ):ℤ):ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  rw [abs_mul,he,one_mul,productTerm,Finset.abs_prod]
  exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (s (σ i)) (t i))).trans
    (by simp)

lemma wick {K : ℝ → ℤ → ℤ → ℝ} (h : transport K) (hz : K 0 = vacuumK)
    (hb : ∀ r, 1 ≤ r → ∃ b, ∀ x ∈ Set.Icc 0 r, ∀ i j, |K x i j| ≤ b)
    {x : ℝ} (hx : 0 ≤ x) (s t : Fin k → ℤ) : corr x s t = minor (K x) s t := by
  let r := max 1 x
  obtain ⟨b,hb'⟩ := hb r (le_max_left ..)
  obtain ⟨c,hc⟩ := bound_corr (r := r) (le_max_left ..) k
  refine unique (evolution k) (det_evolves h k) (fun a d => by rw [hz,start])
    (r := r) (B := c + k.factorial*b^k) ?_ x ⟨hx,le_max_right ..⟩ s t
  exact fun y hy u v => (abs_sub ..).trans
    (add_le_add (hc y hy u v) (minor_bound _ u v b (hb' y hy)))

/- On the diagonal, repeated labels give zero. For distinct labels the
correlation is the Poisson mixture of the joint occupation probabilities. -/

def active (s : Fin k → ℤ) (x : State) := Function.Injective s ∧ ∀ j, x.occ (s j)
def prob (s : Fin k → ℤ) (x : State) : ℝ := if active s x then 1 else 0

lemma active_succ (s : Fin (k+1) → ℤ) (x : State) : active s x ↔
    (x.occ (s 0) ∧ ∀ a : Fin k, s a.succ ≠ s 0) ∧ active (s ∘ Fin.succ) x := by
  constructor
  · rintro ⟨hi,ho⟩
    exact ⟨⟨ho 0,fun a => hi.ne (Fin.succ_ne_zero a)⟩,hi.comp (Fin.succ_injective _),fun a => ho _⟩
  rintro ⟨⟨h,h'⟩,hi,ho⟩
  refine ⟨?_,Fin.forall_fin_succ.mpr ⟨h,ho⟩⟩
  intro a b
  cases a using Fin.cases <;> cases b using Fin.cases
  · exact fun _ => rfl
  · exact fun e => (h' _ e.symm).elim
  · exact fun e => (h' _ e).elim
  · exact fun e => congrArg Fin.succ (hi e)

lemma numA (i j : ℤ) (v : Vec) :
    (C i * A i) (A j v) = if j=i then 0 else A j ((C i * A i) v) := by
  have h (x : State) :
      (C i * A i) (A j (ket x)) = if j=i then 0 else A j ((C i * A i) (ket x)) := by
    rw [number]
    by_cases h : x.occ j
    · have e : A j (ket x) = sign j x • ket (flipAt j x) := by simp [A,field_ket,h]
      rw [e,map_smul,number]
      by_cases he : j=i
      · subst j; simp [flip_occ,h]
      by_cases hh : x.occ i <;> simp [he,Ne.symm he,flip_occ,hh,e]
    have e : A j (ket x) = 0 := by simp [A,field_ket,h]
    rw [e,map_zero]
    split_ifs <;> simp [e]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,hv,hw]; split <;> simp
  | single x b => rw [single_ket,map_smul,map_smul,h]; split <;> simp

lemma num_word (i : ℤ) (s : Fin k → ℤ) (x : State) :
    (C i * A i) (word s (ket x)) =
      if x.occ i ∧ ∀ a, s a ≠ i then word s (ket x) else 0 := by
  induction k with
  | zero => simp only [word,Module.End.one_apply,number]; simp
  | succ k ih =>
    rw [word,Module.End.mul_apply (A (s 0)),numA,ih]
    simp only [Fin.forall_fin_succ]
    by_cases h : s 0=i <;> by_cases g : x.occ i <;>
      simp [h,g,Function.comp_def,apply_ite (A (s 0))]

lemma occ_ip (s : Fin k → ℤ) (x : State) (v : Vec) :
    ip (word s v) (word s (ket x)) = prob s x * ip v (ket x) := by
  induction k with
  | zero =>
    have h : Function.Injective s := by intro i; exact Fin.elim0 i
    simp [word,prob,active,h]
  | succ k ih =>
    rw [word,Module.End.mul_apply,Module.End.mul_apply,(ca_adj _).rev,
      ← Module.End.mul_apply (C _),num_word,prob,active_succ]
    by_cases h : x.occ (s 0) ∧ ∀ a : Fin k, s a.succ ≠ s 0
    · simp only [Function.comp_apply]
      rw [if_pos h,and_iff_right h]
      exact ih _
    · simp [h]

def project (s : Fin k → ℤ) : Op :=
  Finsupp.linearCombination ℝ (fun x => prob s x • ket x)

lemma project_on (s : Fin k → ℤ) (x : State) : project s (ket x) = prob s x • ket x := by
  rw [project,ket,Finsupp.linearCombination_single,one_smul]; rfl

lemma diag_entry (s : Fin k → ℤ) (n m : ℕ) : entry s s n m = ip (V n) (project s (V m)) := by
  unfold entry
  generalize V n = v
  rw [V]
  simp only [map_sum,occ_ip,project_on,map_smul,smul_eq_mul]

lemma entry_ne (s : Fin k → ℤ) {n m : ℕ} (h : n ≠ m) : entry s s n m = 0 := by
  rw [diag_entry,ip_diagonal (project_on s)]
  have he := ip_diagonal (a := 1) (r := fun _ => 1) (by simp) n m
  rw [Module.End.one_apply,ortho,if_neg h] at he
  apply le_antisymm
  · apply le_trans _ he.ge
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
      unfold prob
      split_ifs <;> norm_num
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by
    unfold prob
    split_ifs <;> norm_num

def mass (x : ℝ) (n : ℕ) := Real.exp (-(x^2)) * wt (x^2) n

lemma corr_expansion (s : Fin k → ℤ) (x : ℝ) :
    HasSum (fun n => mass x n *
      ((∑ σ : Equiv.Perm (Fin n), prob s (grid (seqOf σ) n n)) / n.factorial)) (corr x s s) := by
  have hi : Function.Injective (fun n : ℕ => (n,n)) := fun _ _ e => (Prod.mk.inj e).1
  have h := (hi.hasSum_iff (f := fun p => term s s p x) (by
    rintro ⟨n,m⟩ hp
    have hn : n ≠ m := fun e => hp ⟨n,by rw [e]⟩
    simp [term,entry_ne _ hn])).mpr (sum_entry s s x)
  refine (h.mul_left (Real.exp (-(x^2)))).congr_fun fun n => ?_
  simp only [Function.comp_apply,term,diag_entry,ip_perm (project_on s),mass,wt,
    ← pow_mul,mul_comm 2 n]
  rw [pow_mul]
  ring

/- 4. An integral kernel

J i t is the Fourier integral for the Bessel function of integer order i
at argument 2t. A change of logarithmic radius leaves the integral fixed
because the derivative is an angular derivative with equal endpoint values. -/

open Real MeasureTheory

lemma diff_int {F G : ℝ → ℝ → ℝ} (hf : ∀ x, Continuous (F x))
    (hg : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hd : ∀ x t, HasDerivAt (fun z => F z t) (G x t) x)
    (a b x : ℝ) :
    HasDerivAt (fun z => ∫ y in a..b, F z y) (∫ y in a..b, G x y) x := by
  let s := Set.Icc (x-1) (x+1)
  have hs : s ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨c,hc⟩ := ((isCompact_Icc (a := x-1) (b := x+1)).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hg.continuousOn
  have h : Continuous (G x) := hg.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => c) hs
    (Eventually.of_forall fun z => (hf z).aestronglyMeasurable)
    ((hf x).intervalIntegrable a b) h.aestronglyMeasurable
    (Eventually.of_forall fun y hy z hz => hc (z,y) ⟨hz,Set.uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const (Eventually.of_forall fun t _ x _ => hd x t)).2

def ash (u : ℝ) := exp u - exp (-u)
def ach (u : ℝ) := exp u + exp (-u)
def amp (i : ℤ) (t u y : ℝ) := t * ash u * cos y - i*u
def phase (i : ℤ) (t u y : ℝ) := t * ach u * sin y - i*y
def wave (i : ℤ) (t u y : ℝ) := exp (amp i t u y) * cos (phase i t u y)
def waveD (i : ℤ) (t u y : ℝ) := exp (amp i t u y) *
  ((t * ach u * cos y - i) * cos (phase i t u y) - t * ash u * sin y * sin (phase i t u y))

lemma wave_du (i : ℤ) (t y u : ℝ) :
    HasDerivAt (fun z => wave i t z y) (waveD i t u y) u := by
  have hs : HasDerivAt ash (ach u) u := by
    convert (hasDerivAt_exp u).sub (hasDerivAt_id' u).neg.exp using 1 <;> try rfl
    simp [ach]
  have hc : HasDerivAt ach (ash u) u := by
    convert (hasDerivAt_exp u).add (hasDerivAt_id' u).neg.exp using 1 <;> try rfl
    simp [ash,sub_eq_add_neg]
  have ha := (((hs.const_mul t).mul_const (cos y)).sub ((hasDerivAt_id' u).const_mul (i:ℝ))).exp
  have hp := (((hc.const_mul t).mul_const (sin y)).sub_const ((i:ℝ)*y)).cos
  apply (ha.mul hp).congr_deriv
  simp only [waveD,phase,amp,Pi.sub_apply]
  ring

lemma wave_dy (i : ℤ) (t u y : ℝ) :
    HasDerivAt (fun z => exp (amp i t u z) * sin (phase i t u z)) (waveD i t u y) y := by
  have ha := (((hasDerivAt_cos y).const_mul (t*ash u)).sub_const ((i:ℝ)*u)).exp
  have hp := (((hasDerivAt_sin y).const_mul (t*ach u)).sub ((hasDerivAt_id' y).const_mul (i:ℝ))).sin
  apply (ha.mul hp).congr_deriv
  simp only [waveD,phase,amp,Pi.sub_apply]
  ring

def J (i : ℤ) (t : ℝ) := (∫ y in -π..π, wave i t 0 y) / (2*π)

lemma flat {f : ℝ → ℝ} (h : ∀ y, HasDerivAt f 0 y) (u v : ℝ) : f u = f v :=
  is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) u v

lemma wave_cont (i : ℤ) (t u : ℝ) : Continuous (wave i t u) := by
  unfold wave amp phase
  fun_prop

lemma tilt (i : ℤ) (t u : ℝ) : J i t = (∫ y in -π..π, wave i t u y) / (2*π) := by
  suffices h : ∀ z, HasDerivAt (fun w => ∫ y in -π..π, wave i t w y) 0 z by
    exact congrArg (· / (2*π)) (flat h 0 u)
  intro z
  have hd : Continuous (fun p : ℝ × ℝ => waveD i t p.1 p.2) := by
    unfold waveD phase amp ash ach
    fun_prop
  apply (diff_int (wave_cont i t) hd (fun x y => wave_du i t y x) (-π) π z).congr_deriv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => wave_dy i t z y)
    ((show Continuous (waveD i t z) by unfold waveD phase amp; fun_prop).intervalIntegrable (-π) π)]
  simp [phase,Real.sin_int_mul_pi]

lemma wave0 (i : ℤ) (t y : ℝ) : wave i t 0 y = cos (t*2*sin y-i*y) := by
  simp [wave,amp,phase,ash,ach,one_add_one_eq_two]

/- The scalar kernel is its initial value plus the integral of a sum
of two products of neighboring Bessel functions. -/

lemma J_zero (i : ℤ) : J i 0 = if i=0 then 1 else 0 := by
  by_cases hi : i=0
  · subst i
    simp [J,wave0]
    field_simp
    ring
  have he : (i:ℝ) ≠ 0 := by exact_mod_cast hi
  have h (y : ℝ) : HasDerivAt (fun z => sin ((i:ℝ)*z) / i) (wave i 0 0 y) y := by
    apply (((hasDerivAt_id' y).const_mul (i:ℝ)).sin.div_const _).congr_deriv
    simp [wave0,he]
  rw [J,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y)
    ((wave_cont i 0 0).intervalIntegrable ..)]
  simp [Real.sin_int_mul_pi,hi]

lemma J_bound (i : ℤ) (x : ℝ) : |J i x| ≤ 1 := by
  have h : ‖∫ y in -π..π, wave i x 0 y‖ ≤ 1 * |π - -π| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y _ => by rw [Real.norm_eq_abs,wave0]; exact abs_cos_le_one _)
  rw [Real.norm_eq_abs,one_mul,sub_neg_eq_add,← two_mul,abs_of_pos (by positivity : 0 < 2*π)] at h
  rw [J,abs_div,abs_of_pos (by positivity : 0 < 2*π)]
  exact (div_le_one (by positivity)).mpr h

lemma wave_dt (i : ℤ) (x y : ℝ) :
    HasDerivAt (fun t => wave i t 0 y) (wave (i-1) x 0 y - wave (i+1) x 0 y) x := by
  simp only [wave0]
  apply ((((hasDerivAt_id' x).mul_const 2).mul_const (sin y)).sub_const
    ((i:ℝ)*y)).cos.congr_deriv
  push_cast
  rw [show x*2*sin y - (i-1:ℝ)*y = (x*2*sin y-i*y)+y by ring,
    show x*2*sin y - (i+1:ℝ)*y = (x*2*sin y-i*y)-y by ring,cos_add _ y,cos_sub _ y]
  ring

lemma J_deriv (i : ℤ) (x : ℝ) :
    HasDerivAt (J i) (J (i-1) x - J (i+1) x) x := by
  have h := diff_int (F := fun t => wave i t 0)
    (G := fun t y => wave (i-1) t 0 y - wave (i+1) t 0 y)
    (fun t => wave_cont ..) (by simp only [wave0]; fun_prop) (wave_dt i) (-π) π x
  rw [intervalIntegral.integral_sub ((wave_cont _ _ _).intervalIntegrable ..)
    ((wave_cont _ _ _).intervalIntegrable ..)] at h
  apply (h.div_const (2*π)).congr_deriv
  rw [sub_div]; rfl

lemma J_cont (i : ℤ) : Continuous (J i) := continuous_iff_continuousAt.mpr
  fun x => (J_deriv i x).continuousAt

def flux (i j : ℤ) (x : ℝ) := J (i+1) x * J j x + J i x * J (j+1) x

lemma flux_cont (i j : ℤ) : Continuous (flux i j) :=
  ((J_cont _).mul (J_cont _)).add ((J_cont _).mul (J_cont _))

def ker (x : ℝ) (i j : ℤ) := vacuumK i j + ∫ y in (0:ℝ)..x, flux i j y

lemma ker_zero : ker 0 = vacuumK := by ext; simp [ker]

lemma ker_deriv (i j : ℤ) (x : ℝ) : HasDerivAt (fun t => ker t i j) (flux i j x) x :=
  (intervalIntegral.integral_hasDerivAt_right ((flux_cont i j).intervalIntegrable _ _)
    (flux_cont i j).aestronglyMeasurable.stronglyMeasurableAtFilter
    (flux_cont i j).continuousAt).const_add _

lemma ker_transport : transport ker := by
  intro x i j
  let f := fun t => ker t (i-1) j - ker t (i+1) j + (ker t i (j-1) - ker t i (j+1))
  have h (z : ℝ) : HasDerivAt (fun t => f t - flux i j t) 0 z := by
    have hg := (((J_deriv (i+1) z).mul (J_deriv j z)).add
      ((J_deriv i z).mul (J_deriv (j+1) z)))
    apply ((((ker_deriv (i-1) j z).sub (ker_deriv (i+1) j z)).add
      ((ker_deriv i (j-1) z).sub (ker_deriv i (j+1) z))).sub hg).congr_deriv
    simp only [flux,add_sub_cancel_right,sub_add_cancel]
    ring
  have hh : f 0 = flux i j 0 := by
    simp only [f,ker_zero,vacuumK,flux,J_zero]
    split_ifs <;> first | norm_num1; done | omega
  have ht := flat h x 0
  rw [hh,sub_self,sub_eq_zero] at ht
  exact (ker_deriv i j x).congr_deriv ht.symm

lemma ker_bound (r : ℝ) (_hr : 1 ≤ r) :
    ∃ b, ∀ x ∈ Set.Icc 0 r, ∀ i j, |ker x i j| ≤ b := by
  refine ⟨1+2*r,fun x hx i j => (abs_add_le ..).trans (add_le_add ?_ ?_)⟩
  · unfold vacuumK; split <;> simp
  have h : ‖∫ y in (0:ℝ)..x, flux i j y‖ ≤ 2*|x-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y _
    have h' (a b : ℤ) : |J a y * J b y| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (J_bound ..) (abs_nonneg _) (J_bound ..)
    rw [Real.norm_eq_abs]
    exact (abs_add_le ..).trans (by linarith [h' (i+1) j,h' i (j+1)])
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hx.1] at h
  exact h.trans (by linarith [hx.2])

lemma correlations (s : Fin k → ℤ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => mass x n *
      ((∑ σ : Equiv.Perm (Fin n), prob s (grid (seqOf σ) n n)) / n.factorial))
      (minor (ker x) s s) :=
  wick ker_transport ker_zero ker_bound hx s s ▸ corr_expansion s x

/- 5. Edge scaling

Write time as d cubed minus r times d, the site as twice d cubed plus
X times d, and the logarithmic radius and angle as u and y divided by d.
Keep the cubic term of the exponent. -/

lemma ash_err {z : ℝ} (h : |z| ≤ 1) :
    |ash z - 2*z - z^3/3| ≤ |z|^4 ∧ |ach z - 2 - z^2| ≤ |z|^4 := by
  have hp := exp_bound h (n := 4) (by decide)
  have hm := exp_bound (x := -z) (by simpa using h) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hp hm
  have hh := pow_nonneg (abs_nonneg z) 4
  unfold ash ach
  rw [abs_le] at hp hm
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma sin_err {z : ℝ} (h : |z| ≤ 1) :
    |sin z - z + z^3/6| ≤ |z|^4 := by
  rw [show sin z - z + z^3/6 = sin z - (z - z^3/6) by ring]
  refine (Real.sin_bound h).trans ?_
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg z) 4),
      pow_nonneg (abs_nonneg z) 4]

lemma scaled_small {f : ℝ → ℝ} (h : ∀ {z}, |z| ≤ 1 → |f z| ≤ |z|^4) (u : ℝ) :
    Tendsto (fun d : ℝ => d^3*f (u/d)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := |u|^4) |>.div_atTop
    (tendsto_id (α := ℝ)))
  filter_upwards [eventually_ge_atTop (|u|+1)] with d hd
  have hd' : 0 < d := by linarith [abs_nonneg u]
  have hu : |u/d| ≤ 1 := by rw [abs_div,abs_of_pos hd',div_le_one hd']; linarith
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hd' 3)]
  apply (mul_le_mul_of_nonneg_left (h hu) (pow_pos hd' 3).le).trans
  rw [abs_div,abs_of_pos hd']
  change _ ≤ |u|^4/d
  field_simp
  exact le_rfl

lemma scaled_small2 {f : ℝ → ℝ} (h : ∀ {z}, |z| ≤ 1 → |f z| ≤ |z|^4) (u : ℝ) :
    Tendsto (fun d : ℝ => d^2*f (u/d)) atTop (𝓝 0) := by
  refine ((scaled_small h u).div_atTop (tendsto_id (α := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  change d^3*f (u/d) / d = _
  field_simp

lemma ash_limit (u : ℝ) :
    Tendsto (fun d : ℝ => d^3*(ash (u/d) - 2*(u/d))) atTop (𝓝 (u^3/3)) := by
  have h := scaled_small (f := fun z => ash z - 2*z - z^3/3) (fun h => (ash_err h).1) u
  rw [← zero_add (u^3/3)]
  refine (h.add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  field_simp
  ring

lemma ach_limit (u : ℝ) :
    Tendsto (fun d : ℝ => d^2*(ach (u/d) - 2)) atTop (𝓝 (u^2)) := by
  have h := scaled_small2 (f := fun z => ach z - 2 - z^2) (fun h => (ash_err h).2) u
  rw [← zero_add (u^2)]
  refine (h.add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  field_simp
  ring

lemma cos_limit (y : ℝ) :
    Tendsto (fun d : ℝ => d^2*(cos (y/d) - 1)) atTop (𝓝 (-(y^2)/2)) := by
  have h := scaled_small2 (f := fun z => cos z - (1-z^2/2)) (fun {z} h =>
    (cos_bound h).trans (by nlinarith [pow_nonneg (abs_nonneg z) 4])) y
  rw [← zero_add (-(y^2)/2)]
  refine (h.add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  field_simp
  ring

lemma sin_limit (y : ℝ) :
    Tendsto (fun d : ℝ => d^3*(sin (y/d) - y/d)) atTop (𝓝 (-(y^3)/6)) := by
  have h := scaled_small (f := fun z => sin z - z + z^3/6) (fun h => sin_err h) y
  rw [← zero_add (-(y^3)/6)]
  refine (h.add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  field_simp
  ring

lemma scale_linear (f : ℝ → ℝ) (b c : ℝ)
    (h : Tendsto (fun d : ℝ => d^3*(f d - b/d)) atTop (𝓝 c)) :
    Tendsto (fun d : ℝ => d*f d) atTop (𝓝 b) := by
  rw [← zero_add b]
  refine ((h.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).add_const b).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  field_simp
  ring

lemma ash_first (u : ℝ) :
    Tendsto (fun d : ℝ => d*ash (u/d)) atTop (𝓝 (2*u)) := by
  apply scale_linear (fun d => ash (u/d)) (2*u) (u^3/3)
  simpa only [mul_div_assoc] using ash_limit u

lemma sin_first (y : ℝ) :
    Tendsto (fun d : ℝ => d*sin (y/d)) atTop (𝓝 y) :=
  scale_linear (fun d => sin (y/d)) y _ (sin_limit y)

def edgePos (d : ℝ) (i : ℤ) := ((i:ℝ) - 2*d^3) / d
def atTime (d r : ℝ) := d^3 - r*d

def airyWave (u x y : ℝ) := exp (u^3/3 - x*u - u*y^2) *
  cos ((u^2 - x)*y - y^3/3)

lemma amp_eq {d : ℝ} (hd : 0 < d) (i : ℤ) (r u y : ℝ) :
    amp i (atTime d r) (u/d) (y/d) =
      d^3*(ash (u/d)-2*(u/d)) + d*ash (u/d)*(d^2*(cos (y/d)-1)) -
      r*(d*ash (u/d))*cos (y/d) - edgePos d i*u := by
  unfold amp atTime edgePos
  field_simp
  ring

lemma phase_eq {d : ℝ} (hd : 0 < d) (i : ℤ) (r u y : ℝ) :
    phase i (atTime d r) (u/d) (y/d) =
      2*(d^3*(sin (y/d)-y/d)) + d^2*(ach (u/d)-2)*(d*sin (y/d)) -
      r*ach (u/d)*(d*sin (y/d)) - edgePos d i*y := by
  unfold phase atTime edgePos
  field_simp
  ring

variable {d : ℕ → ℝ} {ι : ℕ → ℤ} {X : ℝ}

lemma wave_limit (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X)) (r u y : ℝ) :
    Tendsto (fun n => wave (ι n) (atTime (d n) r) (u/d n) (y/d n))
      atTop (𝓝 (airyWave u (X+2*r) y)) := by
  have hc : Tendsto (fun n => cos (y/d n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp
      ((tendsto_const_nhds (x := y)).div_atTop hd)
  have hb : Tendsto (fun n => ach (u/d n)) atTop (𝓝 2) := by
    have ht := (tendsto_const_nhds (x := u)).div_atTop hd
    have hc : Continuous ach := by unfold ach; fun_prop
    simpa [ach,one_add_one_eq_two,Function.comp_def] using (hc.tendsto 0).comp ht
  have ha := (ash_first u).comp hd
  have hs := (sin_first y).comp hd
  have hf := ((((ash_limit u).comp hd).add (ha.mul ((cos_limit y).comp hd))).sub
    ((ha.const_mul r).mul hc)).sub (hi.mul_const u)
  have hg := (((((sin_limit y).comp hd).const_mul 2).add
    (((ach_limit u).comp hd).mul hs)).sub ((hb.const_mul r).mul hs)).sub (hi.mul_const y)
  unfold airyWave
  have he : u^3/3 - (X+2*r)*u - u*y^2 = u^3/3 + 2*u*(-(y^2)/2) - r*(2*u)*1 - X*u := by ring
  have he' : (u^2-(X+2*r))*y-y^3/3 = 2*(-(y^3)/6)+u^2*y-r*2*y-X*y := by ring
  rw [he,he']
  refine (((Real.continuous_exp.tendsto _).comp hf).mul ((Real.continuous_cos.tendsto _).comp hg)).congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
  rw [wave,amp_eq hn,phase_eq hn]
  rfl

/- The loss from time r and angle y gives integrable decay in both.
Near the far end of the time interval, r alone absorbs the angular loss. -/

lemma ash_ge {u d : ℝ} (hu : 0 < u) (hd : 0 < d) : 2*u ≤ d*ash (u/d) := by
  have h := Real.self_le_sinh_iff.mpr (div_pos hu hd).le
  rw [Real.sinh_eq] at h
  have hh : 2*u/d ≤ ash (u/d) := by rw [mul_div_assoc]; unfold ash; linarith
  rwa [div_le_iff₀ hd,mul_comm _ d] at hh

lemma angle_loss {y d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hr' : r ≤ d^2)
    (hy : |y| ≤ π*d) :
    r/2 + y^2/(4*π^2) ≤ r + (d^2-r)*(1-cos (y/d)) := by
  have hc : 0 ≤ 1 - cos (y/d) := sub_nonneg.mpr (cos_le_one _)
  rcases le_total (d^2/2) r with h|h
  · have hh : y^2/(4*π^2) ≤ r/2 := by
      rw [div_le_iff₀ (by positivity)]
      have ht := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rw [sq_abs] at ht
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg π)]
    linarith [mul_nonneg (sub_nonneg.mpr hr') hc]
  have ht := Real.cos_le_one_sub_mul_cos_sq (show |y/d| ≤ π by
    rw [abs_div,abs_of_pos hd]; exact (div_le_iff₀ hd).mpr hy)
  have hh : y^2/(4*π^2) ≤ d^2/2 * (1-cos (y/d)) := by
    calc
      _ ≤ d^2/2 * (2/π^2 * (y/d)^2) := by field_simp; nlinarith [sq_nonneg y]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [mul_le_mul_of_nonneg_right (show d^2/2 ≤ d^2-r by linarith) hc]

def rad (u : ℝ) := u/(2*π^2)
def high (d u : ℝ) := 0 < d ∧ d^3*(ash (u/d)-2*(u/d)) ≤ u^3/3+1

lemma eventually_high (u : ℝ) : ∀ᶠ d in atTop, high d u :=
  (eventually_gt_atTop _).and ((ash_limit u).eventually
    (ge_mem_nhds (show u^3/3 < u^3/3+1 by linarith)))

lemma amp_bound {d r u y : ℝ} (hu : 0 < u) (hd : high d u) (i : ℤ)
    (hr : 0 ≤ r) (hr' : r ≤ d^2) (hy : |y| ≤ π*d) :
    amp i (atTime d r) (u/d) (y/d) ≤
      u^3/3+1 - edgePos d i*u - r*u + -rad u*y^2 := by
  have h := mul_le_mul (ash_ge hu hd.1) (angle_loss hd.1 hr hr' hy)
    (by positivity) ((by positivity : 0 ≤ 2*u).trans (ash_ge hu hd.1))
  rw [amp_eq hd.1]
  have he : -rad u*y^2 = -2*u*(y^2/(4*π^2)) := by unfold rad; ring
  rw [he]
  linarith only [h,hd.2]

def cutWave (d : ℝ) (i : ℤ) (r u : ℝ) :=
  (Set.Ioc (-π*d) (π*d)).indicator (fun y => wave i (atTime d r) (u/d) (y/d))

lemma cw_bound {d r u : ℝ} (hu : 0 < u) (hd : high d u) (i : ℤ)
    (hr : 0 ≤ r) (hr' : r ≤ d^2) (y : ℝ) :
    ‖cutWave d i r u y‖ ≤ exp (u^3/3+1 - edgePos d i*u - r*u) * exp (-rad u*y^2) := by
  by_cases h : y ∈ Set.Ioc (-π*d) (π*d)
  · rw [cutWave,Set.indicator_of_mem h,wave,Real.norm_eq_abs,abs_mul,
      abs_of_pos (exp_pos _),← Real.exp_add]
    apply le_trans (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _))
    exact exp_le_exp.mpr (amp_bound hu hd i hr hr' (abs_le.mpr ⟨by
      rw [← neg_mul]; exact h.1.le,h.2⟩))
  rw [cutWave,Set.indicator_of_notMem h,norm_zero]
  positivity

def airy (u x : ℝ) := (∫ y, airyWave u x y) / (2*π)

lemma cw_integral {d : ℝ} (hd : 0 < d) (i : ℤ) (r u : ℝ) :
    d * J i (atTime d r) = (∫ y, cutWave d i r u y) / (2*π) := by
  rw [tilt i _ (u/d),cutWave,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (show -π*d ≤ π*d from
      mul_le_mul_of_nonneg_right (by linarith [pi_pos]) hd.le)]
  have e := intervalIntegral.integral_comp_mul_right (a := -π*d) (b := π*d)
    (wave i (atTime d r) (u/d)) (inv_ne_zero hd.ne')
  simp only [inv_inv,smul_eq_mul,mul_inv_cancel_right₀ hd.ne'] at e
  simp only [div_eq_mul_inv] at *
  rw [e,mul_assoc]

lemma cw_meas (d : ℝ) (i : ℤ) (r u : ℝ) : AEStronglyMeasurable (cutWave d i r u) volume :=
  ((wave_cont ..).comp (continuous_id.div_const d)).aestronglyMeasurable.indicator
    measurableSet_Ioc

lemma cw_limit (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X))
    (r u y : ℝ) : Tendsto (fun n => cutWave (d n) (ι n) r u y) atTop
      (𝓝 (airyWave u (X+2*r) y)) := by
  refine (wave_limit hd hi r u y).congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop (|y|/π))] with n hn
  have h := abs_lt.mp (show |y| < π*d n by
    rw [mul_comm]; exact (div_lt_iff₀ pi_pos).mp hn)
  rw [cutWave,Set.indicator_of_mem (show y ∈ Set.Ioc (-π*d n) (π*d n) from
    ⟨by rw [neg_mul]; exact h.1,h.2.le⟩)]

lemma J_limit (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X))
    {r u : ℝ} (hu : 0 < u) (hr : 0 ≤ r) :
    Tendsto (fun n => d n * J (ι n) (atTime (d n) r)) atTop (𝓝 (airy u (X+2*r))) := by
  let b := exp (u^3/3+1 - (X-1)*u - r*u)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun n => cutWave (d n) (ι n) r u) (f := airyWave u (X+2*r))
    (μ := volume) (fun y => b * exp (-rad u*y^2))
    (Eventually.of_forall fun _ => cw_meas ..) (by
      filter_upwards [hd.eventually (eventually_high u),
        ((tendsto_pow_atTop two_ne_zero).comp hd).eventually (eventually_ge_atTop r),
        hi.eventually (le_mem_nhds (show X-1 < X by linarith))] with n hn hs he
      apply Eventually.of_forall
      intro y
      apply (cw_bound hu hn (ι n) hr hs y).trans
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact exp_le_exp.mpr (by gcongr))
    ((integrable_exp_neg_mul_sq (show 0 < rad u by unfold rad; positivity)).const_mul b)
    (Eventually.of_forall (cw_limit hd hi r u))
  refine (ht.div_const (2*π)).congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
  exact (cw_integral hn _ _ _).symm

/- Rounding sites shows all positive tilts yield the same limiting
integral. With a large tilt and a matching positive site the integral
becomes Gaussian after rescaling, which proves nonvanishing. -/

def Airy := airy 1
def C₀ := exp (1/3+1) * Real.sqrt (π/rad 1) / (2*π)

lemma C₀pos : 0 < C₀ := by unfold C₀ rad; positivity

lemma J_tail {d r : ℝ} (hd : high d 1) (i : ℤ) (hr : 0 ≤ r) (hr' : r ≤ d^2) :
    |d * J i (atTime d r)| ≤ C₀ * exp (-edgePos d i-r) := by
  let a := exp (1/3+1 - edgePos d i - r)
  have h (y : ℝ) : ‖cutWave d i r 1 y‖ ≤ a * exp (-rad 1*y^2) := by
    simpa only [a,one_pow,mul_one] using cw_bound zero_lt_one hd i hr hr' y
  have ht := norm_integral_le_of_norm_le
    ((integrable_exp_neg_mul_sq (show 0 < rad 1 by unfold rad; positivity)).const_mul a)
    (ae_of_all _ h)
  rw [Real.norm_eq_abs,integral_const_mul,integral_gaussian] at ht
  rw [cw_integral hd.1,abs_div,abs_of_pos (by positivity : 0 < 2*π)]
  apply (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 2*π)).trans
  unfold C₀ a
  rw [show 1/3+1 - edgePos d i - r = 1/3+1 + (-edgePos d i-r) by ring,Real.exp_add]
  exact le_of_eq (by ring)

def slot (d x : ℝ) : ℤ := ⌊2*d^3+x*d⌋

lemma slot_bound {d : ℝ} (hd : 0 < d) (x : ℝ) :
    x - 1/d ≤ edgePos d (slot d x) ∧ edgePos d (slot d x) ≤ x := by
  unfold edgePos slot
  rw [le_div_iff₀ hd,div_le_iff₀ hd,sub_mul,div_mul_cancel₀ _ hd.ne']
  exact ⟨by linarith [Int.lt_floor_add_one (2*d^3+x*d)],by linarith [Int.floor_le (2*d^3+x*d)]⟩

lemma slot_limit (hd : Tendsto d atTop atTop) (x : ℝ) :
    Tendsto (fun n => edgePos (d n) (slot (d n) x)) atTop (𝓝 x) := by
  have h := hd.eventually (eventually_gt_atTop (0:ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => x - 1/d n) atTop (𝓝 x) by
      simpa using tendsto_const_nhds (x := x) |>.sub ((tendsto_const_nhds (x := 1)).div_atTop hd))
    tendsto_const_nhds (h.mono fun n hn => (slot_bound hn x).1)
    (h.mono fun n hn => (slot_bound hn x).2)

lemma airy_unique {u : ℝ} (hu : 0 < u) (x : ℝ) : Airy x = airy u x := by
  have hi := slot_limit (d := fun n => (n:ℝ)) tendsto_natCast_atTop_atTop x
  simpa only [zero_mul,mul_zero,add_zero,Airy] using
    tendsto_nhds_unique (J_limit tendsto_natCast_atTop_atTop hi zero_lt_one (le_refl 0))
      (J_limit tendsto_natCast_atTop_atTop hi hu le_rfl)

lemma Airy_bound (x : ℝ) : |Airy x| ≤ C₀ * exp (-x) := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := slot_limit hd x
  have ht := (J_limit hd hi zero_lt_one (le_refl 0)).abs
  have hu := ((Real.continuous_exp.tendsto _).comp hi.neg).const_mul C₀
  simp only [mul_zero,add_zero] at ht
  refine le_of_tendsto_of_tendsto ht hu ?_
  filter_upwards [hd.eventually (eventually_high 1)] with n hn
  simpa only [sub_zero,Function.comp_apply] using J_tail hn (slot n x) (le_refl 0) (sq_nonneg _)

lemma airyWave_cont (u x : ℝ) : Continuous (airyWave u x) := by
  unfold airyWave
  fun_prop

lemma Airy_cont : Continuous Airy := by
  rw [continuous_iff_continuousAt]
  intro x
  let b := exp (1/3-(x-1))
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := airyWave 1) (f := airyWave 1 x) (μ := volume) (l := 𝓝 x)
    (fun y => b * exp (-1*y^2))
    (Eventually.of_forall (fun z => (airyWave_cont 1 z).aestronglyMeasurable)) (by
      filter_upwards [le_mem_nhds (show x-1 < x by linarith)] with z hz
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs,airyWave,abs_mul,abs_of_pos (exp_pos _)]
      apply le_trans (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _))
      unfold b
      rw [← Real.exp_add]
      apply exp_le_exp.mpr
      linarith)
    ((integrable_exp_neg_mul_sq zero_lt_one).const_mul b)
    (ae_of_all _ (fun y => (show Continuous (fun z => airyWave 1 z y) by
      unfold airyWave; fun_prop).tendsto x))
  exact h.div_const (2*π)

def pulse (s y : ℝ) := exp (-1*y^2) * cos ((y/s)^3/3)

lemma pulse_limit : Tendsto (fun s => ∫ y, pulse s y) atTop (𝓝 (Real.sqrt π)) := by
  have h : (∫ y : ℝ, exp (-1*y^2)) = Real.sqrt π := by rw [integral_gaussian,div_one]
  rw [← h]
  refine tendsto_integral_filter_of_dominated_convergence (F := pulse) _
    (Eventually.of_forall fun s => (show Continuous (pulse s) by unfold pulse; fun_prop).aestronglyMeasurable)
    ?_ (integrable_exp_neg_mul_sq zero_lt_one) ?_
  · exact Eventually.of_forall fun s => ae_of_all _ fun y => by
      rw [pulse,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  refine ae_of_all _ fun y => ?_
  have ht := ((tendsto_const_nhds (x := y)).div_atTop (tendsto_id (α := ℝ))).pow 3
  simpa only [pulse,Function.comp_def,zero_pow (by decide : (3:ℕ) ≠ 0),zero_div,cos_zero,mul_one,id_eq] using
    ((Real.continuous_cos.tendsto _).comp (ht.div_const 3)).const_mul (exp (-1*y^2))

lemma Airy_far (z : ℝ) : ∃ x, z < x ∧ 0 < Airy x := by
  obtain ⟨s,hz,hp⟩ := ((eventually_gt_atTop (max 1 z)).and
    (pulse_limit.eventually (lt_mem_nhds (Real.sqrt_pos.2 pi_pos)))).exists
  have hs : 0 < s := by grind
  let u := s^2
  have hu : 0 < u := pow_pos hs _
  have he (y : ℝ) : airyWave u (u^2) (y/s) = exp (u^3/3 - u^2*u) * pulse s y := by
    have hy : u * (y/s)^2 = y^2 := by unfold u; field_simp
    rw [airyWave,hy,sub_self,zero_mul,zero_sub,cos_neg,pulse,← mul_assoc,
      ← exp_add]
    ring_nf
  have he' := Measure.integral_comp_div (airyWave u (u^2)) s
  simp only [he,integral_const_mul,smul_eq_mul,abs_of_pos hs] at he'
  refine ⟨u^2,?_,?_⟩
  · have h : s ≤ u := by unfold u; nlinarith [le_max_left (1:ℝ) z]
    nlinarith [le_max_right (1:ℝ) z,le_max_left (1:ℝ) z]
  rw [airy_unique hu,airy]
  apply div_pos _ (by positivity)
  exact pos_of_mul_pos_right (he' ▸ mul_pos (exp_pos _) hp) hs.le

/- The rescaled kernel converges to an integral of two Airy factors.
Use exponential bounds uniform in both site coordinates. -/

def layer (d : ℝ) (i j : ℤ) := (Set.Ioc 0 (d^2)).indicator
  (fun r => d^2 * flux i j (atTime d r))

def K (x y : ℝ) := ∫ r in Set.Ioi (0:ℝ), 2 * Airy (x+2*r) * Airy (y+2*r)

lemma layer_integral (d : ℝ) {i j : ℤ} (hi : 0 ≤ i) :
    d * ker (d^3) i j = ∫ r, layer d i j r := by
  have h := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := d^2)
    (flux i j) d (d^3)
  rw [smul_eq_mul,mul_zero,sub_zero,show d^3-d*d^2=0 by ring] at h
  rw [layer,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (sq_nonneg _),
    intervalIntegral.integral_const_mul,ker,vacuumK,if_neg (fun g => hi.not_gt g.2),
    zero_add,← h]
  simp only [atTime, mul_comm d]
  ring

def env (x y : ℝ) := 2*C₀^2 * exp (-x-y)

lemma env_pos (x y : ℝ) : 0 < env x y := by unfold env; have := C₀pos; positivity

lemma env_anti {x y z w : ℝ} (hx : x ≤ z) (hy : y ≤ w) :
    env z w ≤ env x y := by
  unfold env
  gcongr

lemma layer_meas (d : ℝ) (i j : ℤ) {μ : Measure ℝ} : AEStronglyMeasurable (layer d i j) μ := by
  apply AEStronglyMeasurable.indicator _ measurableSet_Ioc
  exact (continuous_const.mul ((flux_cont i j).comp
    (show Continuous (atTime d) by unfold atTime; fun_prop))).aestronglyMeasurable

lemma edge_inc {d : ℝ} (hd : 0 < d) (i : ℤ) :
    edgePos d i ≤ edgePos d (i+1) := by
  unfold edgePos
  push_cast
  gcongr
  linarith

lemma layer_tail {d : ℝ} (hd : high d 1) (i j : ℤ) (r : ℝ) :
    ‖layer d i j r‖ ≤ env (edgePos d i) (edgePos d j) * exp (-r) := by
  by_cases hr : r ∈ Set.Ioc 0 (d^2)
  · have h (a b : ℤ) (ha : i ≤ a) (hb : j ≤ b) :
        |d * J a (atTime d r) * (d * J b (atTime d r))| ≤
          C₀^2 * exp (-edgePos d i-edgePos d j) * exp (-r) := by
      rw [abs_mul]
      apply (mul_le_mul (J_tail hd a hr.1.le hr.2) (J_tail hd b hr.1.le hr.2)
        (abs_nonneg _) (mul_pos C₀pos (exp_pos _)).le).trans
      rw [mul_mul_mul_comm,← exp_add,sq,mul_assoc (C₀*C₀),← exp_add]
      apply mul_le_mul_of_nonneg_left _ (mul_self_nonneg _)
      have hm (u v : ℤ) (h : u ≤ v) : edgePos d u ≤ edgePos d v := by
        have := hd.1
        unfold edgePos
        gcongr
      exact exp_le_exp.mpr (by linarith [hm i a ha,hm j b hb,hr.1])
    rw [layer,Set.indicator_of_mem hr,Real.norm_eq_abs,flux,
      show ∀ a b c e : ℝ, d^2*(a*b+c*e)=d*a*(d*b)+d*c*(d*e) from fun _ _ _ _ => by ring]
    apply (abs_add_le ..).trans
    unfold env
    linarith [h (i+1) j (by omega) le_rfl, h i (j+1) le_rfl (by omega)]
  rw [layer,Set.indicator_of_notMem hr,norm_zero]
  exact (mul_pos (env_pos ..) (exp_pos _)).le

lemma layer_set (d : ℝ) {i j : ℤ} (hi : 0 ≤ i) :
    d * ker (d^3) i j = ∫ r in Set.Ioi 0, layer d i j r := by
  rw [layer_integral d hi,← integral_indicator measurableSet_Ioi]
  congr 1
  ext r
  by_cases hr : 0 < r
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr)]
  rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0:ℝ) from hr),layer,
    Set.indicator_of_notMem (fun h => hr h.1)]

lemma K_tail {d : ℝ} (hd : high d 1) (i j : ℤ) (hi : 0 ≤ i) :
    |d * ker (d^3) i j| ≤ env (edgePos d i) (edgePos d j) := by
  rw [layer_set d hi,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le
    ((integrableOn_exp_neg_Ioi 0).integrable.const_mul (env (edgePos d i) (edgePos d j)))
    (ae_of_all _ (layer_tail hd i j))).trans
  rw [integral_const_mul,integral_exp_neg_Ioi,neg_zero,Real.exp_zero,mul_one]

lemma edge_succ (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X)) :
    Tendsto (fun n => edgePos (d n) (ι n+1)) atTop (𝓝 X) := by
  have h := hi.add ((tendsto_const_nhds (x := 1)).div_atTop hd)
  rw [add_zero] at h
  refine h.congr fun n => ?_
  unfold edgePos
  push_cast
  ring

lemma index_pos (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X)) :
    ∀ᶠ n in atTop, 0 ≤ ι n := by
  filter_upwards [hd.eventually (eventually_gt_atTop 0),
    ((tendsto_pow_atTop two_ne_zero).comp hd).eventually (eventually_ge_atTop (1-X)),
    hi.eventually (le_mem_nhds (show X-1 < X by linarith))] with n hn hs he
  change 1-X ≤ d n ^ 2 at hs
  change X-1 ≤ _ at he
  rw [edgePos,le_div_iff₀ hn] at he
  have : (0:ℝ) ≤ ι n := by
    nlinarith [mul_le_mul_of_nonneg_right hs hn.le,pow_pos hn 3]
  exact_mod_cast this

variable {κ : ℕ → ℤ} {Y : ℝ}

lemma layer_limit (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X))
    (hj : Tendsto (fun n => edgePos (d n) (κ n)) atTop (𝓝 Y)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => layer (d n) (ι n) (κ n) r) atTop
      (𝓝 (2 * Airy (X+2*r) * Airy (Y+2*r))) := by
  have h := ((J_limit hd (edge_succ hd hi) zero_lt_one hr.le).mul
    (J_limit hd hj zero_lt_one hr.le)).add ((J_limit hd hi zero_lt_one hr.le).mul
      (J_limit hd (edge_succ hd hj) zero_lt_one hr.le))
  rw [two_mul (Airy _),add_mul]
  refine h.congr' ?_
  filter_upwards [((tendsto_pow_atTop two_ne_zero).comp hd).eventually
    (eventually_ge_atTop r)] with n hn
  rw [layer,Set.indicator_of_mem (show r ∈ Set.Ioc 0 ((d n)^2) from ⟨hr,hn⟩),flux]
  ring

lemma K_limit (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X))
    (hj : Tendsto (fun n => edgePos (d n) (κ n)) atTop (𝓝 Y)) :
    Tendsto (fun n => d n * ker ((d n)^3) (ι n) (κ n)) atTop (𝓝 (K X Y)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun n => layer (d n) (ι n) (κ n))
    (f := fun r => 2*Airy (X+2*r)*Airy (Y+2*r))
    (μ := volume.restrict (Set.Ioi 0)) (fun r => env (X-1) (Y-1) * exp (-r))
    (Eventually.of_forall (fun _ => layer_meas ..)) (by
      filter_upwards [hd.eventually (eventually_high 1),
        hi.eventually (le_mem_nhds (show X-1 < X by linarith)),
        hj.eventually (le_mem_nhds (show Y-1 < Y by linarith))] with n hn hx hy
      exact ae_of_all _ fun r => (layer_tail hn _ _ r).trans
        (mul_le_mul_of_nonneg_right (env_anti hx hy) (exp_pos _).le))
    ((integrableOn_exp_neg_Ioi 0).integrable.const_mul _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact layer_limit hd hi hj hr)
  refine h.congr' ?_
  filter_upwards [index_pos hd hi] with n hn
  exact (layer_set _ hn).symm

/- 6. Factorial moments and the empty interval probability

A bound on determinants with bounded entries follows from the trace
and eigenvalues of the Gram matrix. Its factorial growth is slow enough
for the limiting inclusion and exclusion series to converge absolutely. -/

lemma det_growth (M : Matrix (Fin k) (Fin k) ℝ) (h : ∀ a b, |M a b| ≤ 1) :
    |M.det| ≤ Real.sqrt k.factorial * exp k := by
  by_cases hk : k=0
  · subst k; simp
  have hp : (0:ℝ) < k := by positivity
  let B := M.conjTranspose * M
  have hB : B.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have ht : B.trace ≤ (k:ℝ)^2 := by
    rw [Matrix.trace]
    apply le_trans _ (show (∑ _ : Fin k, (k:ℝ)) ≤ (k:ℝ)^2 by simp [sq])
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [B,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial]
    apply le_trans _ (show (∑ _ : Fin k, (1:ℝ)) ≤ (k:ℝ) by simp)
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hl,hu⟩ := abs_le.mp (h j i)
    nlinarith
  let a := hB.isHermitian.eigenvalues
  have ha : ∑ i, a i ≤ (k:ℝ)^2 := by
    simpa [hB.isHermitian.trace_eq_sum_eigenvalues,a] using ht
  have he : M.det ^2 = ∏ i, a i := by
    have he : B.det = ∏ i, a i := by
      simpa [a] using hB.isHermitian.det_eq_prod_eigenvalues
    simpa [B,Matrix.det_mul,sq] using he
  have hu (i : Fin k) : a i ≤ (k:ℝ)*exp (a i/k) := by
    rw [mul_comm,← div_le_iff₀ hp]
    linarith [add_one_le_exp (a i / k)]
  have hb : M.det ^2 ≤ (k:ℝ)^k * exp k := by
    rw [he]
    apply (Finset.prod_le_prod (fun i _ => hB.eigenvalues_nonneg i) (fun i _ => hu i)).trans
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum,
      ← Finset.sum_div]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((div_le_iff₀ hp).mpr
      (by simpa [sq] using ha))) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  have hl := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (k:ℝ) hp.le k)
  apply hb.trans
  rw [sq,← mul_assoc,mul_comm (k.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_right hl (exp_pos _).le

/- One mesh coordinate at a time, convert sums into integrals of step
functions. The geometric majorant permits unbounded integration ranges. -/

def point (d x : ℝ) := ⌊x*d⌋₊
def cell (d : ℝ) (a : ℕ) := Set.Ico (a/d) ((a+1:ℝ)/d)

lemma cell_iff {d x : ℝ} (hd : 0 < d) {a : ℕ} :
    x ∈ cell d a ↔ 0 ≤ x ∧ point d x = a := by
  by_cases hx : 0 ≤ x
  · rw [cell,Set.mem_Ico,div_le_iff₀ hd,lt_div_iff₀ hd,point,
      Nat.floor_eq_iff (mul_nonneg hx hd.le),and_iff_right hx]
  exact iff_of_false (fun h => hx ((div_nonneg (Nat.cast_nonneg _) hd.le).trans h.1))
    (fun h => hx h.1)

lemma integrate_cells {d : ℝ} (hd : 0 < d) (f : ℕ → ℝ)
    (hf : IntegrableOn (fun x => f (point d x)) (Set.Ici 0)) :
    (∫ x in Set.Ici 0, f (point d x)) = (∑' a, f a) / d := by
  have hu : (⋃ a, cell d a) = Set.Ici 0 := by
    ext x
    simp [cell_iff hd]
  have h : _root_.Pairwise (Function.onFun _root_.Disjoint (cell d)) := by
    intro a b hn
    exact Set.disjoint_left.mpr (fun x ha hb =>
      hn (((cell_iff hd).mp ha).2.symm.trans ((cell_iff hd).mp hb).2))
  rw [← hu] at hf ⊢
  refine (integral_iUnion (s := cell d) (μ := volume) (fun _ => measurableSet_Ico) h hf).trans ?_
  rw [← tsum_div_const]
  apply tsum_congr
  intro a
  have he : (∫ x in cell d a, f (point d x)) = ∫ _ in cell d a, f a :=
    setIntegral_congr_fun measurableSet_Ico (fun x hx => congrArg f ((cell_iff hd).mp hx).2)
  rw [he,cell,setIntegral_const,Real.volume_real_Ico_of_le (by gcongr; linarith),smul_eq_mul]
  ring

def geom (d : ℝ) (n : ℕ) := exp (-(n:ℝ)/d)

lemma geom_series {d : ℝ} (hd : 1 ≤ d) :
    Summable (geom d) ∧ ∑' n, geom d n ≤ 2*d := by
  have hd' : 0 < d := by linarith
  have ht : exp (-1/d) < 1 := exp_lt_one_iff.mpr (by exact div_neg_of_neg_of_pos (by norm_num) hd')
  have he : geom d = fun n : ℕ => exp (-1/d)^n := by
    ext n
    rw [geom,← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  refine ⟨summable_geometric_of_lt_one (exp_pos _).le ht,?_⟩
  rw [tsum_geometric_of_lt_one (exp_pos _).le ht,← one_div,div_le_iff₀ (by linarith)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (1/d)) (exp_pos (-1/d)).le
  rw [← Real.exp_add,show 1/d + -1/d = 0 by ring,Real.exp_zero] at h
  have hh : 1/d + 1 = (1+d)/d := by field_simp
  rw [hh,div_mul_eq_mul_div,div_le_iff₀ hd'] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ht.le)]

def weight (d : ℝ) (a : Fin k → ℕ) := ∏ j, geom d (a j)

lemma weight_pos (d : ℝ) (a : Fin k → ℕ) : 0 < weight d a :=
  Finset.prod_pos fun _ _ => exp_pos _

def pack {α : Type} (i : α) (a : Fin k → α) : Fin (k+1) → α := Fin.cons i a

lemma weight_pack (d : ℝ) (i : ℕ) (a : Fin k → ℕ) :
    weight d (pack i a) = geom d i * weight d a := by
  simp [weight,Fin.prod_univ_succ,pack]

lemma weight_sum {d : ℝ} (hd : 1 ≤ d) (k : ℕ) :
    HasSum (@weight k d) ((∑' n, geom d n)^k) := by
  induction k with
  | zero => simpa [weight] using hasSum_unique (@weight 0 d)
  | succ k ih =>
    have h := (geom_series hd).1
    rw [pow_succ',← (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).hasSum_iff]
    refine (h.hasSum.mul ih (h.mul_of_nonneg ih.summable (fun i => (exp_pos _).le)
      (fun a => (weight_pos _ _).le))).congr_fun fun p => ?_
    exact weight_pack d p.1 p.2

lemma grid_bound {d B : ℝ} (hd : 1 ≤ d) (hb : 0 ≤ B) {f : (Fin k → ℕ) → ℝ}
    (h : ∀ a, |f a| ≤ B * weight d a) :
    Summable f ∧ |(∑' a, f a) / d^k| ≤ B * 2^k := by
  have hs := (weight_sum hd k).mul_left B
  have hf := Summable.of_norm_bounded hs.summable (f := f)
    (fun a => by rw [Real.norm_eq_abs]; exact h a)
  refine ⟨hf,?_⟩
  have hd' : 0 < d := by linarith
  rw [abs_div,abs_of_pos (pow_pos hd' k),div_le_iff₀ (by positivity),
    ← Real.norm_eq_abs, mul_assoc,← mul_pow]
  apply (norm_tsum_le_tsum_norm hf.norm).trans
  exact (hf.norm.tsum_le_tsum (fun a => by rw [Real.norm_eq_abs]; exact h a)
    hs.summable).trans (by
      rw [hs.tsum_eq]
      gcongr
      · exact tsum_nonneg fun _ => (exp_pos _).le
      · exact (geom_series hd).2)

def quad : {k : ℕ} → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f (fun _ => 0)
  | _+1, f => ∫ x in Set.Ici 0, quad (fun a => f (pack x a))

lemma grid_eq {f : (Fin (k+1) → ℕ) → ℝ} (hf : Summable f) {d : ℝ} (_hd : 0 < d) :
    (∑' a, f a) / d^(k+1) = (∑' i, (∑' a, f (pack i a)) / d^k) / d := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => ℕ)
  rw [← e.tsum_eq f]
  change (∑' p, (f ∘ e) p) / _ = _
  rw [(e.summable_iff.mpr hf).tsum_prod,tsum_div_const,pow_succ]
  change (∑' i, ∑' a, f (pack i a)) / _ = _
  ring

lemma point_bound {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    x - 1/d ≤ point d x / d ∧ (point d x:ℝ) / d ≤ x := by
  rw [le_div_iff₀ hd,div_le_iff₀ hd,sub_mul,div_mul_cancel₀ _ hd.ne']
  exact ⟨by unfold point; linarith [Nat.lt_floor_add_one (x*d)],Nat.floor_le (mul_nonneg hx hd.le)⟩

lemma point_tends (hd : Tendsto d atTop atTop) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (point (d n) x:ℝ) / d n) atTop (𝓝 x) := by
  have h := hd.eventually (eventually_gt_atTop (0:ℝ))
  have ht := (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := 1)).div_atTop hd)
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (h.mono fun n hn => (point_bound hn hx).1) (h.mono fun n hn => (point_bound hn hx).2)

lemma point_meas (d : ℝ) (f : ℕ → ℝ) {μ : Measure ℝ} :
    AEStronglyMeasurable (fun x => f (point d x)) μ :=
  ((measurable_of_countable f).comp (measurable_id.mul_const d).nat_floor).aestronglyMeasurable

lemma exp_bound_grid {d : ℝ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    geom d (point d x) ≤ exp 1 * exp (-x) := by
  rw [geom,← Real.exp_add]
  have h := (point_bound (by linarith : 0 < d) hx).1
  apply exp_le_exp.mpr
  rw [neg_div]
  linarith [one_div_le_one_div_of_le zero_lt_one hd]

lemma one_grid_limit (hd : Tendsto d atTop atTop) {f : ℕ → ℕ → ℝ} {g : ℝ → ℝ}
    {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ᶠ n in atTop, ∀ a, |f n a| ≤ B * geom (d n) a)
    (h : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n => f n (point (d n) x)) atTop (𝓝 (g x))) :
    Tendsto (fun n => (∑' a, f n a) / d n) atTop (𝓝 (∫ x in Set.Ici 0, g x)) := by
  let μ := volume.restrict (Set.Ici (0:ℝ))
  let W := fun x : ℝ => B * (exp 1 * exp (-x))
  have hw : Integrable W μ :=
    (((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_neg_Ioi 0)).integrable.const_mul
      (exp 1)).const_mul B
  have he : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖f n (point (d n) x)‖ ≤ W x := by
    filter_upwards [hd.eventually (eventually_ge_atTop 1),hf] with n hn hf'
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_eq_abs]
    exact (hf' _).trans (mul_le_mul_of_nonneg_left (exp_bound_grid hn hx) hb)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun n x => f n (point (d n) x)) (f := g) W
    (Eventually.of_forall fun n => point_meas _ _) he hw
    (by filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx; exact h x hx)
  refine ht.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0),he] with n hn he'
  exact integrate_cells hn (f n) (hw.mono' (point_meas _ _) he')

lemma grid_limit (hd : Tendsto d atTop atTop) {f : ℕ → (Fin k → ℕ) → ℝ}
    {g : (Fin k → ℝ) → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ᶠ n in atTop, ∀ a, |f n a| ≤ B * weight (d n) a)
    (h : ∀ (a : ℕ → Fin k → ℕ) (z : Fin k → ℝ),
      (∀ i, Tendsto (fun n => (a n i:ℝ) / d n) atTop (𝓝 (z i))) →
      Tendsto (fun n => f n (a n)) atTop (𝓝 (g z))) :
    Tendsto (fun n => (∑' a, f n a) / d n ^ k) atTop (𝓝 (quad g)) := by
  induction k generalizing B with
  | zero =>
    rw [quad]
    refine (h (fun _ _ => 0) (fun _ => 0) (fun i => Fin.elim0 i)).congr fun n => ?_
    rw [tsum_eq_single (fun _ => 0) (fun b hn => (hn (Subsingleton.elim _ _)).elim)]
    simp
  | succ k ih =>
    let F (n i : ℕ) := (∑' a, f n (pack i a)) / d n ^ k
    have hs := hd.eventually (eventually_ge_atTop 1)
    have ht : ∀ᶠ n in atTop, ∀ i, |F n i| ≤ (B * 2^k) * geom (d n) i := by
      filter_upwards [hs,hf] with n hn hn'
      intro i
      have hh := (grid_bound hn (mul_nonneg hb (exp_pos (-(i:ℝ)/d n)).le)
        (f := fun a => f n (pack i a)) (by
          intro a
          rw [mul_assoc]
          simpa only [weight_pack,geom] using hn' (pack i a))).2
      exact hh.trans (le_of_eq (by unfold geom; ring))
    rw [quad]
    refine (one_grid_limit hd (by positivity) ht ?_).congr' ?_
    · intro x hx
      refine ih hb (f := fun n a => f n (pack (point (d n) x) a)) ?_ ?_
      · filter_upwards [hf,hs] with n hn hn'
        intro a
        apply (hn _).trans
        rw [weight_pack]
        apply mul_le_mul_of_nonneg_left _ hb
        apply mul_le_of_le_one_left (weight_pos _ _).le
        exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by linarith))
      · intro a z ha
        refine h (fun n => pack (point (d n) x) (a n)) (pack x z) ?_
        intro i
        cases i using Fin.cases with
        | zero => simpa [pack] using point_tends hd hx
        | succ i => simpa [pack] using ha i
    · filter_upwards [hf,hs] with n hn hn'
      exact (grid_eq (grid_bound hn' hb hn).1 (show 0 < d n by linarith)).symm

/- Count the ordered choices of occupied sites by embeddings. Their
number is a falling factorial. Sum the correlations for all tuples. -/

def labels (m : ℤ) (a : Fin k → ℕ) (i : Fin k) := m + a i
def sites (m : ℤ) (x : State) := {i : ℕ | x.occ (m+i)}
def N (m : ℤ) (x : State) := (sites m x).ncard

lemma finite_sites (m : ℤ) (x : State) : (sites m x).Finite := by
  obtain ⟨b,hb⟩ := x.hi
  apply (Set.finite_Iic (b-m).toNat).subset
  intro i hi
  have := hb _ (show x.occ (m+i) from hi)
  change i ≤ _
  omega

lemma hits (m : ℤ) (x : State) : 0 < N m x ↔ m ≤ rightmost x := by
  rw [N,Set.ncard_pos (finite_sites m x)]
  constructor
  · rintro ⟨i,hi⟩
    have := below (show x.occ (m+i) from hi)
    omega
  · intro h
    refine ⟨(rightmost x-m).toNat,?_⟩
    change x.occ _
    rw [Int.toNat_of_nonneg (by omega),add_sub_cancel]
    exact occupied x

lemma count_occupied (m : ℤ) (x : State) (k : ℕ) :
    HasSum (fun a : Fin k → ℕ => prob (labels m a) x) (((N m x).descFactorial k):ℝ) := by
  let := (finite_sites m x).fintype
  let g : (Fin k ↪ sites m x) → Fin k → ℕ := fun e i => (e i).val
  have hi : Function.Injective g := by
    intro a b e
    ext j
    exact congrFun e j
  rw [← hi.hasSum_iff (by
    intro a ha
    apply if_neg
    rintro ⟨hin,ho⟩
    let e : Fin k ↪ sites m x :=
      ⟨fun i => ⟨a i,ho i⟩,fun i j h => hin (by
        change m + (a i:ℤ) = m + a j
        rw [show a i = a j from congrArg Subtype.val h])⟩
    exact ha ⟨e,rfl⟩)]
  have he (e : Fin k ↪ sites m x) : active (labels m (g e)) x := by
    refine ⟨fun i j h => e.injective (Subtype.ext ?_),fun i => (e i).property⟩
    simpa [labels,g] using h
  have hh := hasSum_fintype (fun _ : Fin k ↪ sites m x => (1:ℝ))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Set.fintypeCard_eq_ncard] at hh
  exact hh.congr_fun fun e => if_pos (he e)

def avg (x : ℝ) (n : ℕ) (f : State → ℝ) :=
  mass x n * ((∑ σ : Equiv.Perm (Fin n), f (grid (seqOf σ) n n)) / n.factorial)

def Law (x : ℝ) (f : State → ℝ) (z : ℝ) := HasSum (fun n => avg x n f) z

lemma mass_nn (x : ℝ) (n : ℕ) : 0 ≤ mass x n := by unfold mass wt; positivity

lemma avg_mono (x : ℝ) (n : ℕ) {f g : State → ℝ} (h : ∀ s, f s ≤ g s) :
    avg x n f ≤ avg x n g := by
  unfold avg
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (by positivity)) (mass_nn ..)

lemma avg_zero (x : ℝ) (n : ℕ) : avg x n (fun _ => 0) = 0 := by simp [avg]

lemma avg_occ (x : ℝ) (m : ℤ) (n k : ℕ) :
    HasSum (fun a : Fin k → ℕ => avg x n (prob (labels m a)))
    (avg x n (fun s => (N m s).descFactorial k)) := by
  exact ((hasSum_sum (s := Finset.univ) (fun (σ : Equiv.Perm (Fin n)) _ =>
    count_occupied m (grid (seqOf σ) n n) k)).div_const (n.factorial:ℝ)).mul_left (mass x n)

def radiusSum (t : ℝ) (m : ℤ) (k : ℕ) :=
  ∑' a : Fin k → ℕ, minor (ker t) (labels m a) (labels m a)

lemma radius_law {t : ℝ} (ht : 0 ≤ t) (m : ℤ) (k : ℕ)
    (hs : Summable (fun a : Fin k → ℕ => minor (ker t) (labels m a) (labels m a))) :
    Law t (fun s => (N m s).descFactorial k) (radiusSum t m k) := by
  let g (a : Fin k → ℕ) (n : ℕ) := avg t n (prob (labels m a))
  have ha (a : Fin k → ℕ) : HasSum (g a) (minor (ker t) (labels m a) (labels m a)) :=
    correlations _ ht
  have hf : Summable (Function.uncurry g) := by
    apply (summable_prod_of_nonneg (fun p => ?_)).mpr
    · exact ⟨fun a => (ha a).summable,hs.congr fun a => (ha a).tsum_eq.symm⟩
    change (0:ℝ) ≤ avg t p.2 (prob (labels m p.1))
    rw [← avg_zero t p.2]
    exact avg_mono t p.2 (fun s => by unfold prob; split <;> norm_num)
  have he : radiusSum t m k = ∑' n, ∑' a, g a n := by
    rw [hf.tsum_comm]
    exact tsum_congr fun a => (ha a).tsum_eq.symm
  rw [he]
  exact hf.prod_symm.prod.hasSum.congr_fun fun n => (avg_occ t m n k).tsum_eq.symm

lemma det_scaled (M : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ)
    (hv : ∀ i, 0 < v i) (h : ∀ i j, |M i j| ≤ v i) :
    |M.det| ≤ Real.sqrt k.factorial * exp k * ∏ i, v i := by
  let W := Matrix.of (fun i j => M i j / v i)
  have he : M = Matrix.of (fun i j => v i * W i j) := by
    ext i j
    simp only [W,Matrix.of_apply]
    field_simp [(hv i).ne']
  have hh : ∀ i j, |W i j| ≤ 1 := by
    intro i j
    rw [show W i j = M i j / v i from rfl,abs_div,abs_of_pos (hv i)]
    exact (div_le_one (hv i)).mpr (h i j)
  have hp := Finset.prod_pos (s := Finset.univ) (fun i _ => hv i)
  rw [he,Matrix.det_mul_column,abs_mul,abs_of_pos hp,mul_comm]
  exact mul_le_mul_of_nonneg_right (det_growth W hh) hp.le

def sample (d : ℝ) (m : ℤ) (a : Fin k → ℕ) := d^k * minor (ker (d^3)) (labels m a) (labels m a)
def coeff (b : ℝ) (k : ℕ) := Real.sqrt k.factorial * exp k * (env b b)^k

lemma coeff_nn (b : ℝ) (k : ℕ) : 0 ≤ coeff b k :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (exp_pos _).le) (pow_nonneg (env_pos ..).le _)

lemma edge_add (d : ℝ) (m : ℤ) (a : Fin k → ℕ) (i : Fin k) :
    edgePos d (labels m a i) = edgePos d m + a i / d := by
  unfold edgePos labels
  push_cast
  ring

lemma sample_bound {d b : ℝ} (hd : high d 1) {m : ℤ} (hm : 0 ≤ m) (he : b ≤ edgePos d m)
    (a : Fin k → ℕ) : |sample d m a| ≤ coeff b k * weight d a := by
  let M := d • block (ker (d^3)) (labels m a) (labels m a)
  have hh : M.det = sample d m a := by
    unfold M; rw [Matrix.det_smul,Fintype.card_fin]; rfl
  rw [← hh]
  let v (i : Fin k) := env b b * geom d (a i)
  have hv (i : Fin k) : 0 < v i := mul_pos (env_pos ..) (exp_pos _)
  have ht (i j : Fin k) : |M i j| ≤ v i := by
    apply (K_tail hd (labels m a i) (labels m a j) (by unfold labels; omega)).trans
    rw [edge_add,edge_add]
    apply le_trans (env_anti (add_le_add_left he _)
      (he.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hd.1.le))))
    unfold v env geom
    rw [mul_assoc (2*C₀^2),← exp_add]
    exact le_of_eq (by congr 2; ring)
  apply (det_scaled M v hv ht).trans
  simp only [v,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    coeff,weight,mul_assoc]
  exact le_rfl

def limitMoment (x : ℝ) (k : ℕ) :=
  quad (fun a : Fin k → ℝ => minor K (fun i => x+a i) (fun i => x+a i))

lemma unscale {d : ℝ} (hd : 0 < d) (m : ℤ) (k : ℕ) :
    radiusSum (d^3) m k = (∑' a : Fin k → ℕ, sample d m a) / d^k := by
  simp only [sample,tsum_mul_left]
  rw [mul_div_cancel_left₀ _ (pow_pos hd _).ne']
  rfl

lemma sample_limit (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X))
    (a : ℕ → Fin k → ℕ) (z : Fin k → ℝ)
    (ha : ∀ i, Tendsto (fun n => (a n i:ℝ)/d n) atTop (𝓝 (z i))) :
    Tendsto (fun n => sample (d n) (ι n) (a n)) atTop
      (𝓝 (minor K (fun i => X+z i) (fun i => X+z i))) := by
  let e n := labels (ι n) (a n)
  let M n := d n • block (ker (d n ^ 3)) (e n) (e n)
  let B := block K (fun i => X+z i) (fun i => X+z i)
  have hj (i : Fin k) : Tendsto (fun n => edgePos (d n) (e n i)) atTop (𝓝 (X+z i)) := by
    simp only [e,edge_add]
    exact hi.add (ha i)
  have ht : Tendsto M atTop (𝓝 B) := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => K_limit hd (hj i) (hj j)
  have hdet : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ => M.det) := continuous_id.matrix_det
  refine ((hdet.tendsto B).comp ht).congr fun n => ?_
  simp only [Function.comp_apply,M,Matrix.det_smul,Fintype.card_fin]
  rfl

lemma moment_limit (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X)) (k : ℕ) :
    Tendsto (fun n => radiusSum (d n ^ 3) (ι n) k) atTop (𝓝 (limitMoment X k)) := by
  have hf : ∀ᶠ n in atTop, ∀ a : Fin k → ℕ, |sample (d n) (ι n) a| ≤
      coeff (X-1) k * weight (d n) a := by
    filter_upwards [hd.eventually (eventually_high 1),index_pos hd hi,
      hi.eventually (le_mem_nhds (show X-1 < X by linarith))] with n hn hm he
    exact sample_bound hn hm he
  refine (grid_limit hd (coeff_nn ..) hf (sample_limit hd hi)).congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
  exact (unscale hn (ι n) k).symm

lemma samples_sum {d : ℝ} (hd : high d 1) (hd' : 1 ≤ d)
    {m : ℤ} (hm : 0 ≤ m) (k : ℕ) :
    Summable (fun a : Fin k → ℕ => minor (ker (d^3)) (labels m a) (labels m a)) := by
  have h := (grid_bound hd' (coeff_nn (edgePos d m) k)
    (sample_bound hd hm le_rfl)).1
  exact (h.div_const (d^k)).congr (fun a => mul_div_cancel_left₀ _ (pow_pos hd.1 k).ne')

lemma law_factorial {d : ℝ} (hd : high d 1) (hd' : 1 ≤ d) {m : ℤ} (hm : 0 ≤ m) (k : ℕ) :
    Law (d^3) (fun s => (N m s).descFactorial k) (radiusSum (d^3) m k) :=
  radius_law (pow_nonneg hd.1.le _) _ _ (samples_sum hd hd' hm k)

lemma moment_bound (X : ℝ) (k : ℕ) :
    |limitMoment X k| ≤ coeff (X-1) k * 2^k := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := slot_limit hd X
  apply le_of_tendsto (moment_limit hd hi k).abs
  filter_upwards [hd.eventually (eventually_high 1),hd.eventually (eventually_ge_atTop 1),
    index_pos hd hi,hi.eventually (le_mem_nhds (show X-1 < X by linarith))] with n hn hd' hm he
  rw [unscale hn.1]
  exact (grid_bound hd' (coeff_nn _ _) (sample_bound hn hm he)).2

def seriesTerm (X : ℝ) (k : ℕ) := (-1:ℝ)^k * (limitMoment X k / k.factorial)
def gapLimit (X : ℝ) := ∑' k, seriesTerm X k

lemma moment_series (X : ℝ) : Summable (seriesTerm X) := by
  let r := exp 1 * env (X-1) (X-1) * 2
  have hr : 0 < r := mul_pos (mul_pos (exp_pos _) (env_pos ..)) zero_lt_two
  apply Summable.of_norm_bounded (summable_major hr)
  intro k
  rw [Real.norm_eq_abs,seriesTerm,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_div,Nat.abs_cast]
  apply (div_le_div_of_nonneg_right (moment_bound X k) (Nat.cast_nonneg _)).trans
  rw [coeff,major,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold r
  rw [mul_pow,mul_pow,← Real.exp_nat_mul, mul_one]
  have e := Real.sq_sqrt (by positivity : 0 ≤ (k.factorial:ℝ))
  apply le_of_eq
  linear_combination exp (k:ℝ) * env (X-1) (X-1)^k * (2:ℝ)^k * e

lemma mass_sum (x : ℝ) : HasSum (mass x) 1 := by
  have h : HasSum (wt (x^2)) (exp (x^2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have ht := h.mul_left (exp (-(x^2)))
  rw [Real.exp_neg,inv_mul_cancel₀ (exp_pos _).ne'] at ht
  exact ht.congr_fun (fun n => by rw [mass,Real.exp_neg])

lemma avg_const (x : ℝ) (n : ℕ) (c : ℝ) : avg x n (fun _ => c) = mass x n * c := by
  simp [avg,Fintype.card_perm,mul_div_cancel_left₀ _ (by positivity : (n.factorial:ℝ) ≠ 0)]

lemma law_const (x c : ℝ) : Law x (fun _ => c) c := by
  unfold Law
  simp only [avg_const]
  simpa using (mass_sum x).mul_right c

variable {p q : State → ℝ} {w a b : ℝ}

lemma Law.le (hp : Law w p a) (hq : Law w q b) (h : ∀ s, p s ≤ q s) : a ≤ b :=
  hasSum_le (fun n => avg_mono w n h) hp hq

lemma Law.add (hp : Law w p a) (hq : Law w q b) :
    Law w (fun s => p s+q s) (a+b) :=
  (HasSum.add hp hq).congr_fun fun n => by rw [avg,Finset.sum_add_distrib,add_div,mul_add]; rfl

lemma Law.sub (hp : Law w p a) (hq : Law w q b) :
    Law w (fun s => p s-q s) (a-b) :=
  (HasSum.sub hp hq).congr_fun fun n => by rw [avg,Finset.sum_sub_distrib,sub_div,mul_sub]; rfl

lemma Law.scale (hp : Law w p a) (z : ℝ) :
    Law w (fun s => z*p s) (z*a) :=
  (HasSum.mul_left z hp).congr_fun fun n => by simp only [avg,← Finset.mul_sum]; ring

lemma law_sum {f : ℕ → State → ℝ} {y : ℕ → ℝ} (r : ℕ)
    (h : ∀ k, Law w (f k) (y k)) :
    Law w (fun s => ∑ k ∈ Finset.range r, f k s) (∑ k ∈ Finset.range r, y k) := by
  induction r with
  | zero => simpa using law_const w 0
  | succ r ih => simp only [Finset.sum_range_succ]; exact ih.add (h r)

def noneAt (m : ℤ) (s : State) : ℝ := if N m s = 0 then 1 else 0

def gap (x : ℝ) (m : ℤ) := ∑' n, avg x n (noneAt m)

lemma gap_law (x : ℝ) (m : ℤ) : Law x (noneAt m) (gap x m) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (mass_sum x).summable
  · rw [← avg_zero x n]
    exact avg_mono x n fun s => by unfold noneAt; split <;> norm_num
  · have e := avg_const x n 1
    rw [mul_one] at e
    rw [← e]
    exact avg_mono x n fun s => by unfold noneAt; split <;> norm_num

/- Even and odd truncations bracket the probability of no particle
at or beyond m. For each fixed truncation the moment limit applies. -/

def trunc (n r : ℕ) : ℝ := ∑ i ∈ Finset.range (r+1), (-1:ℝ)^i * (n.choose i)

lemma trunc_eq (n r : ℕ) : trunc (n+1) r = (-1:ℝ)^r * (n.choose r) := by
  induction r with
  | zero => simp [trunc]
  | succ r ih =>
    rw [trunc,Finset.sum_range_succ,← trunc,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

lemma trunc_zero (r : ℕ) : trunc 0 r = 1 := by
  induction r with
  | zero => simp [trunc]
  | succ r ih =>
    rw [trunc,Finset.sum_range_succ,← trunc,ih,Nat.choose_eq_zero_of_lt (by omega)]
    simp

def boundGap (t : ℝ) (m : ℤ) (r : ℕ) :=
  ∑ k ∈ Finset.range (r+1), (-1:ℝ)^k * (radiusSum t m k / k.factorial)

lemma gap_bounds {d : ℝ} (hd : high d 1) (hd' : 1 ≤ d) {m : ℤ} (hm : 0 ≤ m)
    (r : ℕ) : boundGap (d^3) m (2*r+1) ≤ gap (d^3) m ∧
      gap (d^3) m ≤ boundGap (d^3) m (2*r) := by
  have hh (i : ℕ) : Law (d^3) (fun s => trunc (N m s) i) (boundGap (d^3) m i) := by
    unfold trunc boundGap
    apply law_sum (f := fun k s => (-1:ℝ)^k * (N m s).choose k)
    intro k
    have e := (law_factorial hd hd' hm k).scale ((-1:ℝ)^k / k.factorial)
    rw [div_mul_eq_mul_div, mul_div_assoc] at e
    simpa only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
      ← mul_assoc,div_mul_cancel₀ _ (by positivity : (k.factorial:ℝ) ≠ 0)] using e
  refine ⟨(hh _).le (gap_law ..) ?_, (gap_law ..).le (hh _) ?_⟩ <;>
    intro s <;> unfold noneAt <;> cases N m s <;>
    simp [trunc_zero,trunc_eq,pow_succ,pow_mul]

lemma bound_limit (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X)) (r : ℕ) :
    Tendsto (fun n => boundGap (d n ^3) (ι n) r) atTop
      (𝓝 (∑ k ∈ Finset.range (r+1), seriesTerm X k)) :=
  tendsto_finsetSum _ (fun k _ =>
    ((moment_limit hd hi k).div_const (k.factorial:ℝ)).const_mul ((-1:ℝ)^k))

lemma gap_limit (hd : Tendsto d atTop atTop)
    (hi : Tendsto (fun n => edgePos (d n) (ι n)) atTop (𝓝 X)) :
    Tendsto (fun n => gap (d n ^3) (ι n)) atTop (𝓝 (gapLimit X)) := by
  have h : Tendsto (fun r => ∑ k ∈ Finset.range r, seriesTerm X k) atTop (𝓝 (gapLimit X)) :=
    (moment_series X).hasSum.tendsto_sum_nat
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨r,hr⟩ := ((h.comp (show Tendsto (fun r : ℕ => 2*r+1+1) atTop atTop from
        tendsto_atTop_mono (fun r => show r ≤ 2*r+1+1 by omega) tendsto_id)).eventually
        (lt_mem_nhds ha)).exists
    filter_upwards [hd.eventually (eventually_high 1),hd.eventually (eventually_ge_atTop 1),
      index_pos hd hi, (bound_limit hd hi (2*r+1)).eventually (lt_mem_nhds hr)]
      with n hn hd' hm hh
    exact lt_of_lt_of_le hh (gap_bounds hn hd' hm r).1
  obtain ⟨r,hr⟩ := ((h.comp (show Tendsto (fun r : ℕ => 2*r+1) atTop atTop from
      tendsto_atTop_mono (fun r => show r ≤ 2*r+1 by omega) tendsto_id)).eventually
      (gt_mem_nhds ha)).exists
  filter_upwards [hd.eventually (eventually_high 1),hd.eventually (eventually_ge_atTop 1),
    index_pos hd hi, (bound_limit hd hi (2*r)).eventually (gt_mem_nhds hr)]
    with n hn hd' hm hh
  exact lt_of_le_of_lt (gap_bounds hn hd' hm r).2 hh

/- Two-site determinants bound the variance of the count by its mean.
This controls the small-gap tail when the expected count grows. -/

lemma ker_symm (x : ℝ) (i j : ℤ) : ker x i j = ker x j i := by
  have h : vacuumK i j = vacuumK j i := by
    unfold vacuumK
    split_ifs <;> grind
  have e : flux i j = flux j i := by
    ext y
    unfold flux
    ring
  rw [ker,ker,h,e]

lemma repulse {d : ℝ} (hd : high d 1) (hd' : 1 ≤ d) {m : ℤ} (hm : 0 ≤ m) :
    radiusSum (d^3) m 2 ≤ radiusSum (d^3) m 1 ^ 2 := by
  let t := d^3
  let q (j : ℕ) := ker t (m+j) (m+j)
  have hq : HasSum q (radiusSum t m 1) := by
    have h := (samples_sum hd hd' hm 1).hasSum
    have e := ((Equiv.funUnique (Fin 1) ℕ).symm.hasSum_iff.mpr h)
    exact e.congr_fun (fun a => by simp only [Function.comp_apply,minor,Matrix.det_fin_one]; rfl)
  have hn : 0 ≤ q := by
    intro a
    have hs := correlations (k := 1) (fun _ => m+a) (pow_nonneg hd.1.le 3)
    rw [minor,Matrix.det_fin_one] at hs
    apply hs.nonneg
    intro n
    refine mul_nonneg (mass_nn ..) (div_nonneg ?_ (by positivity))
    exact Finset.sum_nonneg fun _ _ => by unfold prob; split <;> norm_num
  rw [sq]
  have hh := hq.mul hq (hq.summable.mul_of_nonneg hq.summable hn hn)
  have he := (finTwoArrowEquiv ℕ).symm.hasSum_iff.mpr (samples_sum hd hd' hm 2).hasSum
  refine hasSum_le ?_ he hh
  rintro ⟨i,j⟩
  simp only [Function.comp_apply,minor,Matrix.det_fin_two,block,Matrix.of_apply,
    finTwoArrowEquiv_symm_apply,labels,Matrix.cons_val_zero,Matrix.cons_val_one,q,t]
  apply sub_le_self
  rw [ker_symm _ (m+i)]
  exact mul_self_nonneg _

lemma finite_bounds {d : ℝ} (hd : high d 1) (hd' : 1 ≤ d) {m : ℤ} (hm : 0 ≤ m) :
    0 ≤ gap (d^3) m ∧ 1 - radiusSum (d^3) m 1 ≤ gap (d^3) m ∧
    gap (d^3) m * (1 + radiusSum (d^3) m 1) ≤ 1 := by
  let t := d^3
  let a := radiusSum t m 1
  have h₁ : Law t (fun s => (N m s:ℝ)) a := by
    simpa using law_factorial hd hd' hm 1
  have h₂ := law_factorial hd hd' hm 2
  have hn : 0 ≤ a := (law_const t 0).le h₁ (fun _ => by positivity)
  refine ⟨(law_const _ _).le (gap_law ..) (fun s => by unfold noneAt; split <;> norm_num),
    ((law_const _ 1).sub h₁).le (gap_law ..) ?_,?_⟩
  · intro s
    unfold noneAt
    split
    · rename_i he; simp [he]
    · rename_i he
      exact sub_nonpos.mpr (by exact_mod_cast (show 1 ≤ N m s by omega))
  have he := ((gap_law t m).scale ((1+a)^2)).le
    (((law_const t ((1+a)^2)).sub (h₁.scale (2*(1+a)))).add (h₂.add h₁)) (by
      intro s
      rw [Nat.cast_descFactorial_two]
      unfold noneAt
      split
      · rename_i e; simp [e]
      nlinarith [sq_nonneg (1+a-(N m s:ℝ))])
  have hh : radiusSum t m 2 ≤ a^2 := repulse hd hd' hm
  change gap t m * (1+a) ≤ 1
  apply le_of_mul_le_mul_right _ (show 0 < 1+a by linarith)
  change _ ≤ _ + (radiusSum t m 2 + a) at he
  nlinarith only [hh,he]

lemma infinite_bounds (X : ℝ) :
    0 ≤ gapLimit X ∧ 1-limitMoment X 1 ≤ gapLimit X ∧
      gapLimit X * (1+limitMoment X 1) ≤ 1 := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := slot_limit hd X
  have h := (hd.eventually (eventually_high 1)).and
    ((hd.eventually (eventually_ge_atTop 1)).and (index_pos hd hi))
  have hg := gap_limit hd hi
  have ht := moment_limit hd hi 1
  exact ⟨ge_of_tendsto hg (h.mono fun _ p => (finite_bounds p.1 p.2.1 p.2.2).1),
    le_of_tendsto_of_tendsto (ht.const_sub 1) hg
      (h.mono fun _ p => (finite_bounds p.1 p.2.1 p.2.2).2.1),
    le_of_tendsto (hg.mul (ht.const_add 1))
      (h.mono fun _ p => (finite_bounds p.1 p.2.1 p.2.2).2.2)⟩

/- Convergence along moving thresholds implies continuity by a diagonal
argument. The first moment is the integral of the diagonal kernel. -/

lemma moving_slot (hd : Tendsto d atTop atTop) {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 X)) :
    Tendsto (fun n => edgePos (d n) (slot (d n) (z n))) atTop (𝓝 X) := by
  have h := hd.eventually (eventually_gt_atTop (0:ℝ))
  have ht := hz.sub ((tendsto_const_nhds (x := 1)).div_atTop hd)
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hz
    (h.mono fun _ hn => (slot_bound hn _).1)
    (h.mono fun _ hn => (slot_bound hn _).2)

lemma limit_cont (u : ℝ → ℤ → ℝ) (L : ℝ → ℝ)
    (h : ∀ {d : ℕ → ℝ} {i : ℕ → ℤ} {x : ℝ}, Tendsto d atTop atTop →
      Tendsto (fun n => edgePos (d n) (i n)) atTop (𝓝 x) →
      Tendsto (fun n => u (d n) (i n)) atTop (𝓝 (L x))) :
    Continuous L := by
  apply continuous_iff_seqContinuous.mpr
  intro z x hz
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp (j : ℕ) : ∃ m : ℕ, j ≤ m ∧
      |u m (slot m (z j)) - L (z j)| < 1/((j:ℝ)+1) := by
    have ht := h hd (slot_limit hd (z j))
    exact ((eventually_ge_atTop j).and
      ((Metric.tendsto_nhds.mp ht _ (by positivity : 0 < 1/((j:ℝ)+1))).mono
        fun _ he => by rwa [Real.dist_eq] at he)).exists
  choose m hm he using hp
  have ht := hd.comp (tendsto_atTop_mono (show id ≤ m from hm) tendsto_id)
  have hs := h ht (moving_slot ht hz)
  have hh : Tendsto (fun j => u (m j) (slot (m j) (z j)) - L (z j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact (he j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [Function.comp_def] using hs.sub hh

lemma gap_cont : Continuous gapLimit :=
  limit_cont (fun d i => gap (d^3) i) gapLimit (fun hd hi => gap_limit hd hi)

lemma diag_cont : Continuous (fun x => K x x) :=
  limit_cont (fun d i => d * ker (d^3) i i) (fun x => K x x)
    (fun hd hi => K_limit hd hi hi)

lemma diag_bound (x : ℝ) : |K x x| ≤ env x x := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := slot_limit hd x
  have h := (show Continuous (fun z => env z z) by unfold env; fun_prop).tendsto x
  refine le_of_tendsto_of_tendsto (K_limit hd hi hi).abs (h.comp hi) ?_
  filter_upwards [hd.eventually (eventually_high 1),index_pos hd hi] with n hn hp
  exact K_tail hn _ _ hp

lemma chunk {S : Set ℝ} {f : ℝ → ℝ} {a b c : ℝ} (h : IntegrableOn f S)
    (hn : ∀ t, 0 ≤ f t) (hle : a ≤ b) (hs : Set.Icc a b ⊆ S)
    (hc : ∀ y ∈ Set.Icc a b, c ≤ f y) : (b-a)*c ≤ ∫ x in S, f x := by
  have h₁ : (∫ _ in Set.Icc a b, c) ≤ ∫ t in Set.Icc a b, f t :=
    setIntegral_mono_on (integrableOn_const (isCompact_Icc.measure_lt_top.ne)) (h.mono_set hs) measurableSet_Icc hc
  rw [setIntegral_const,Real.volume_real_Icc_of_le hle,smul_eq_mul] at h₁
  exact h₁.trans (setIntegral_mono_set h (ae_of_all _ hn) (ae_of_all _ fun _ h => hs h))

lemma diag_integrable (x : ℝ) :
    IntegrableOn (fun r => 2*Airy (x+2*r)*Airy (x+2*r)) (Set.Ioi 0) := by
  have h : Continuous (fun r => Airy (x+2*r)) := Airy_cont.comp (by fun_prop)
  refine ((integrableOn_exp_neg_Ioi 0).integrable.const_mul (env x x)).mono'
    ((continuous_const.mul h).mul h).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hb := Airy_bound (x+2*r)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hb zero_le_two) hb (abs_nonneg _)
    (by have := C₀pos; positivity)).trans
  unfold env
  rw [mul_assoc (2*C₀^2),← Real.exp_add,mul_assoc 2,mul_mul_mul_comm C₀,
    ← sq,← Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

lemma diag_nn (x : ℝ) : 0 ≤ K x x :=
  integral_nonneg (fun t => by rw [mul_assoc]; exact mul_nonneg zero_le_two (mul_self_nonneg _))

lemma diag_lower (z : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ x ≤ z, c ≤ K x x := by
  obtain ⟨a,ha,hp⟩ := Airy_far z
  have ht := (Airy_cont.tendsto a).eventually
    (lt_mem_nhds (show Airy a/2 < Airy a by linarith))
  obtain ⟨e,he,hh⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨e/4 * (2*(Airy a/2)^2),by positivity,fun x hx => ?_⟩
  have hi : 0 < (a-x)/2 := by linarith
  rw [show e/4 = ((a-x)/2 + e/4) - (a-x)/2 by ring]
  apply chunk (diag_integrable x) (fun t => by
    rw [mul_assoc]; exact mul_nonneg zero_le_two (mul_self_nonneg _)) (by linarith)
  · exact fun t h => hi.trans_le h.1
  intro y hy
  have h : Airy a/2 < Airy (x+2*y) := hh (by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2])
  nlinarith

lemma trace_eq (x : ℝ) : limitMoment x 1 = ∫ u in Set.Ici 0, K (x+u) (x+u) := by
  simp only [limitMoment,quad,minor,Matrix.det_fin_one,block,Matrix.of_apply,pack,Fin.cons_zero]

lemma trace_integrable (x : ℝ) : IntegrableOn (fun u => K (x+u) (x+u)) (Set.Ici 0) := by
  have h : IntegrableOn (fun u : ℝ => exp (-u)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_neg_Ioi _)
  refine (h.integrable.const_mul (env x x)).mono'
    (diag_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  rw [Real.norm_eq_abs]
  apply (diag_bound _).trans
  unfold env
  rw [mul_assoc (2*C₀^2) (exp (-x-x)),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by change 0 ≤ u at hu; linarith)) (by positivity)

lemma trace_lower {x z c : ℝ} (h : ∀ y ≤ z, c ≤ K y y) (hx : x ≤ z) :
    (z-x)*c ≤ limitMoment x 1 := by
  rw [trace_eq]
  have ht := chunk (trace_integrable x) (fun _ => diag_nn _) (sub_nonneg.mpr hx)
    Set.Icc_subset_Ici_self (fun t ht => h (x+t) (by linarith [ht.2]))
  rwa [sub_zero] at ht

lemma trace_pos (x : ℝ) : 0 < limitMoment x 1 := by
  obtain ⟨c,hc,h⟩ := diag_lower (x+1)
  exact (mul_pos (by linarith : 0 < x+1-x) hc).trans_le (trace_lower h (by linarith))

lemma trace_large : Tendsto (fun x => limitMoment x 1) atBot atTop := by
  obtain ⟨c,hc,h⟩ := diag_lower 0
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_le_atBot 0,eventually_le_atBot (-(b/c))] with x hx he
  apply le_trans _ (trace_lower h hx)
  rw [← div_le_iff₀ hc]
  linarith

lemma trace_small : Tendsto (fun x => limitMoment x 1) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => -(x-1)-(x-1)) atTop atBot := by
    refine tendsto_atBot.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (1-a/2)] with x hx
    linarith
  have hs := ((Real.tendsto_exp_atBot.comp ht).const_mul (2*C₀^2)).const_mul (exp 1)
  have he := hs.mul_const 2
  simp only [mul_zero,zero_mul] at he
  refine squeeze_zero_norm (fun x => ?_) he
  rw [Real.norm_eq_abs]
  simpa [coeff,env,Function.comp_def] using moment_bound x 1

lemma gap_lt (x : ℝ) : gapLimit x < 1 := by
  have h := (infinite_bounds x).2.2
  by_contra! hn
  nlinarith [trace_pos x]

lemma gap_left : Tendsto gapLimit atBot (𝓝 0) := by
  have ht : Tendsto (fun x => 1+limitMoment x 1) atBot atTop :=
    tendsto_atTop_mono (fun x => show limitMoment x 1 ≤ 1 + limitMoment x 1 by linarith) trace_large
  exact squeeze_zero (fun x => (infinite_bounds x).1) (fun x =>
    (le_div_iff₀ (show 0 < 1+limitMoment x 1 by linarith [trace_pos x])).mpr
      (infinite_bounds x).2.2) ((tendsto_const_nhds (x := 1)).div_atTop ht)

lemma gap_right : Tendsto gapLimit atTop (𝓝 1) := by
  have h := trace_small.const_sub 1
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun x => (infinite_bounds x).2.1) (fun x => (gap_lt x).le)

lemma gap_mono : Monotone gapLimit := by
  intro x y h
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine le_of_tendsto_of_tendsto (gap_limit hd (slot_limit hd x))
    (gap_limit hd (slot_limit hd y)) (Eventually.of_forall fun n => ?_)
  have hs : slot n x ≤ slot n y := Int.floor_mono (by gcongr)
  refine (gap_law ..).le (gap_law ..) fun s => ?_
  have ht : 0 < N (slot n y) s → 0 < N (slot n x) s :=
    fun hy => (hits ..).mpr (hs.trans ((hits ..).mp hy))
  unfold noneAt
  split_ifs <;> first | omega | norm_num

/- The Poisson mean and variance are both x squared. For monotone
probabilities a sample size separated from the mean by r incurs an error
at most the variance divided by r squared. -/

lemma bias {f : ℕ → ℝ} {x y : ℝ} (h : HasSum (fun n => mass x n * f n) y) :
    HasSum (fun n => mass x n * (n:ℝ) * f (n-1)) (x^2 * y) := by
  have hi : Function.Injective (fun n : ℕ => n+1) := fun _ _ he => Nat.succ.inj he
  rw [← hi.hasSum_iff (by
    rintro (_|n) hn
    · simp
    · exact (hn ⟨n,rfl⟩).elim)]
  refine (h.mul_left _).congr_fun fun n => ?_
  simp only [Function.comp_apply,mass,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  rw [mul_assoc _ (wt _ _) _,wt_succ]
  ring

lemma poisson_variance (x : ℝ) :
    HasSum (fun n => mass x n * ((n:ℝ)-x^2)^2) (x^2) := by
  have hm : HasSum (fun n => mass x n * (n:ℝ)) (x^2) := by
    have h := bias (x := x) (y := 1) (f := fun _ => 1) (by simpa using mass_sum x)
    simpa using h
  have hs := bias (f := fun n => (n:ℝ)) hm
  have ht := (hs.add (hm.mul_left (1-2*x^2))).add ((mass_sum x).mul_left (x^4))
  rw [show x^2*x^2+(1-2*x^2)*x^2+x^4*1=x^2 by ring] at ht
  refine ht.congr_fun fun n => ?_
  cases n <;> simp <;> ring

lemma poisson_error {x z : ℝ} {p : ℕ → ℝ} (hm : Monotone p)
    (hp : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) (hs : HasSum (fun n => mass x n * p n) z)
    (N : ℕ) {r : ℝ} (hr : 0 < r) :
    (x^2 + r ≤ N → z ≤ p N + x^2/r^2) ∧ ((N:ℝ) + r ≤ x^2 → p N ≤ z + x^2/r^2) := by
  have he : HasSum (fun n => mass x n * p N) (p N) := by
    simpa using (mass_sum x).mul_right (p N)
  have hv := (poisson_variance x).div_const (r^2)
  have he' (n : ℕ) : mass x n * ((n:ℝ)-x^2)^2 / r^2 =
      mass x n * (((n:ℝ)-x^2)^2 / r^2) := by ring
  have ht (n : ℕ) : 0 ≤ ((n:ℝ)-x^2)^2 / r^2 := by positivity
  constructor
  · intro h
    refine hasSum_le (fun n => ?_) hs (he.add hv)
    rw [he',← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
    rcases le_total n N with hl|hl
    · exact (hm hl).trans (le_add_of_nonneg_right (ht _))
    have hn : (N:ℝ) ≤ n := by exact_mod_cast hl
    have hh : 1 ≤ ((n:ℝ)-x^2)^2 / r^2 :=
      (one_le_div (by positivity)).mpr (by nlinarith)
    linarith [(hp N).1,(hp n).2]
  · intro h
    refine hasSum_le (fun n => ?_) he (hs.add hv)
    rw [he',← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
    rcases le_total N n with hl|hl
    · exact (hm hl).trans (le_add_of_nonneg_right (ht _))
    have hn : (n:ℝ) ≤ N := by exact_mod_cast hl
    have hh : 1 ≤ ((n:ℝ)-x^2)^2 / r^2 :=
      (one_le_div (by positivity)).mpr (by nlinarith)
    linarith [(hp n).1,(hp N).2]

end
end EdgeLaw

/- 7. Alternating blocks on finite words

Phase s specifies the comparison where a segment begins. Cutting a word
changes the sum of the two optimum lengths by at most two block lengths.
For the lower bound merge the last trough with the next initial letter. -/

open List OMA.S_mo_210098
namespace Waves
noncomputable section
open scoped Classical

variable {α : Type} [LinearOrder α] {m s : ℕ} {x y z : List α} {a b c : α}

def step (m s : ℕ) (a b : α) : Prop :=
  if s % (2*m) < m then a < b else b < a

def Good (m s : ℕ) (x : List α) : Prop :=
  ∀ (j : ℕ) (h : j+1 < x.length), step m (s+j) x[j] x[j+1]

lemma gn (m s : ℕ) : Good m s ([] : List α) := by simp [Good]

lemma gs (m s : ℕ) (a : α) : Good m s [a] := by simp [Good]

lemma gc : Good m s (a::b::x) ↔ step m s a b ∧ Good m (s+1) (b::x) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
    simpa [Nat.add_right_comm s 1, add_assoc, add_comm 1 j] using
      h (j+1) (by simpa using hj)
  · rintro ⟨h,t⟩ (_|j) hj
    · simpa using h
    · have hu := t j (by simpa using hj)
      rw [add_assoc, add_comm 1 j] at hu
      exact hu

lemma ga : Good m s (x ++ a::y) ↔ Good m s (x ++ [a]) ∧ Good m (s+x.length) (a::y) := by
  induction x generalizing s with
  | nil => simp [gs]
  | cons b x ih =>
    cases x with
    | nil => simp [gc, gs]
    | cons c x =>
      simp only [cons_append, gc, length_cons]
      rw [show s + (x.length + 1 + 1) = s+1+(c::x).length by simp; omega]
      exact (and_congr_right fun _ => ih (s := s+1)).trans and_assoc.symm

lemma gt (h : Good m s x) (i : ℕ) : Good m s (x.take i) := by
  intro j hj
  simp only [length_take] at hj
  simpa only [getElem_take] using h j (by omega)

lemma gd (h : Good m s x) (i : ℕ) : Good m (s+i) (x.drop i) := by
  intro j hj
  simp only [length_drop] at hj
  simp only [getElem_drop, add_assoc]
  exact h (i+j) (by omega)

lemma gleft (h : Good m s (x ++ y)) : Good m s x := by
  simpa using gt h x.length

lemma gright (h : Good m s (x ++ y)) : Good m (s+x.length) y := by
  simpa using gd h x.length

lemma gperiod (hs : s % (2*m) = 0) : Good m s x ↔ Good m 0 x := by
  have ht (j : ℕ) : (s+j)%(2*m) = j%(2*m) := by
    rw [← Nat.mod_add_mod, hs, zero_add]
  simp only [Good, step, ht, zero_add]

def size (m : ℕ) (x : List α) : ℕ :=
  (x.sublists.toFinset.filter (Good m 0)).sup List.length

lemma best (m : ℕ) (x : List α) :
    ∃ w, w <+ x ∧ Good m 0 w ∧ size m x = w.length := by
  have hn : (x.sublists.toFinset.filter (Good m 0)).Nonempty := by
    exact ⟨[], by simp [gn]⟩
  obtain ⟨w,hw,he⟩ := Finset.exists_mem_eq_sup _ hn List.length
  exact ⟨w, by simpa using (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2, he⟩

lemma lower (hs : y <+ x) (hg : Good m 0 y) : y.length ≤ size m x :=
  Finset.le_sup (f := List.length) (Finset.mem_filter.mpr ⟨by simpa using hs, hg⟩)

lemma size_mono (m : ℕ) (h : x <+ y) : size m x ≤ size m y := by
  obtain ⟨_,hw,hg,he⟩ := best m x
  exact he.le.trans (lower (hw.trans h) hg)

lemma size_le (m : ℕ) (x : List α) : size m x ≤ x.length := by
  obtain ⟨_,hw,_,he⟩ := best m x
  exact he.le.trans hw.length_le

lemma bound_up (hm : 0 < m) (x y : List α) :
    size m (x ++ y) ≤ size m x + size m y + 2*m := by
  obtain ⟨w,hw,hg,he⟩ := best m (x ++ y)
  obtain ⟨p,q,rfl,hp,hq⟩ := sublist_append_iff.mp hw
  let i := 2*m - p.length % (2*m)
  have hi : (0 + p.length + i) % (2*m) = 0 := by
    rw [zero_add, ← Nat.mod_add_mod]
    unfold i
    rw [Nat.add_sub_of_le (Nat.mod_lt _ (by omega : 0 < 2*m)).le, Nat.mod_self]
  have h₁ := lower hp (gleft hg)
  have h₂ := lower ((drop_sublist i _).trans hq) ((gperiod hi).mp (gd (gright hg) i))
  rw [length_drop] at h₂
  rw [length_append] at he
  unfold i at h₂
  omega

lemma gend (h : Good m 0 (x ++ [a])) (hd : x.length % (2*m) = 0) (hm : 0 < m)
    (hb : b ≤ a) : Good m 0 (x ++ [b]) := by
  intro j hj
  have hj' : j+1 ≤ x.length := by simpa using hj
  have ht := h j (by simpa using hj')
  rcases hj'.eq_or_lt with he | hl
  · have hjx : j < x.length := by omega
    simp only [getElem_append_left hjx, getElem_append_right he.ge, Nat.sub_eq_zero_of_le he.le,
      getElem_cons_zero] at ht ⊢
    have hr := Nat.mod_lt j (by omega : 0 < 2*m)
    rw [← he, ← Nat.mod_add_mod] at hd
    have hn : ¬ j % (2*m) < m := by
      intro hl
      rw [Nat.mod_eq_of_lt (by omega : j%(2*m)+1 < 2*m)] at hd
      omega
    simp [step, hn] at ht ⊢
    exact hb.trans_lt ht
  · rw [getElem_append_left (by omega), getElem_append_left hl] at ht ⊢
    exact ht

lemma gstart (h : Good m 0 (a::x)) (hm : 0 < m) (hb : b ≤ a) :
    Good m 0 (b::x) := by
  cases x with
  | nil => exact gs _ _ _
  | cons c z =>
    rw [gc] at h ⊢
    simp [step, hm] at h ⊢
    exact ⟨hb.trans_lt h.1,h.2⟩

lemma splice (hm : 0 < m) (h : Good m 0 (x ++ [a])) (hd : x.length % (2*m) = 0)
    (h' : Good m 0 (b::y)) :
    ∃ w, w <+ (x ++ [a]) ++ (b::y) ∧ Good m 0 w ∧ w.length = x.length + (b::y).length := by
  rcases le_total a b with ha | hb
  · refine ⟨x ++ (a::y), ?_, ga.mpr ⟨h, ?_⟩, by simp⟩
    · rw [append_assoc]
      exact (Sublist.refl _).append ((Sublist.refl y).cons b |>.cons_cons a)
    · rw [zero_add, gperiod hd]
      exact gstart h' hm ha
  · refine ⟨x ++ (b::y), (sublist_append_left _ _).append (Sublist.refl _),
      ga.mpr ⟨gend h hd hm hb, ?_⟩, by simp⟩
    rwa [zero_add, gperiod hd]

lemma bound_lo (hm : 0 < m) (x y : List α) :
    size m x + size m y ≤ size m (x ++ y) + 2*m := by
  obtain ⟨p,hp,hg,he⟩ := best m x
  obtain ⟨q,hq,hg',he'⟩ := best m y
  cases q with
  | nil =>
    have := size_mono m (sublist_append_left x y)
    simp at he'
    omega
  | cons b q =>
    by_cases h : p.length = 0
    · have := size_mono m (sublist_append_right x y)
      omega
    let i := 2*m*((p.length-1)/(2*m))
    have hi : i < p.length := by
      have : i ≤ p.length - 1 := Nat.mul_div_le _ _
      omega
    have hid : (p.take i).length % (2*m) = 0 := by
      rw [length_take, min_eq_left hi.le]
      exact Nat.mul_mod_right ..
    have hc : p.take i ++ [p[i]] = p.take (i+1) := (take_succ_eq_append_getElem hi).symm
    obtain ⟨w,hw,hwg,hwe⟩ := splice hm (by rw [hc]; exact gt hg _) hid hg'
    rw [hc] at hw
    have ht := lower (hw.trans (((take_sublist _ p).trans hp).append hq)) hwg
    rw [length_take,min_eq_left hi.le] at hwe
    have hq' : i + ((p.length-1) % (2*m)) = p.length-1 := Nat.div_add_mod _ _
    have := Nat.mod_lt (p.length-1) (by omega : 0 < 2*m)
    omega

/- After a sufficiently long high guard the first of four low letters
in relative order 1,3,0,2 can be removed without changing the optimum.
A path reaching the low letters must have visited the guard. -/

lemma two_up (hm : 2 ≤ m) (hs : ¬s % (2*m) < m) (hu : (s+1) % (2*m) < m) :
    (s+1+1) % (2*m) < m := by
  have h := Nat.mod_lt s (by omega : 0 < 2*m)
  rw [← Nat.mod_add_mod] at hu
  have e : s % (2*m) + 1 = 2*m := by
    by_contra hn
    rw [Nat.mod_eq_of_lt (by omega : s % (2*m) + 1 < 2*m)] at hu
    omega
  rw [← Nat.mod_add_mod, ← Nat.mod_add_mod s (2*m) 1, e, Nat.mod_self, zero_add,
    Nat.mod_eq_of_lt (by omega : 1 < 2*m)]
  omega

lemma replace_low {d e : α} (hm : 2 ≤ m) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hs : z <+ d::a::c::y) (hg : Good m s (e::b::z)) :
    ∃ t, t <+ d::a::c::y ∧ t.length = 1 + z.length ∧ Good m s (e::t) := by
  rw [gc] at hg
  have hbe := hbc.trans (hcd.trans hde)
  have hae := hab.trans hbe
  have had := hab.trans (hbc.trans hcd)
  have hac := hab.trans hbc
  have hdn : ¬ s%(2*m) < m := by
    intro hu
    have hh := hg.1
    simp [step,hu, hbe.not_gt] at hh
  rcases sublist_cons_iff.mp hs with hs | ⟨r,rfl,hr⟩
  · by_cases hu : (s+1)%(2*m) < m
    · have hs' : z <+ c::y := by
        rcases sublist_cons_iff.mp hs with h | ⟨r,rfl,_⟩
        · exact h
        · have := (gc.mp hg.2).1
          simp [step,hu,hab.not_gt] at this
      refine ⟨a::z, (hs'.cons_cons _).cons _, by simp [add_comm],
        gc.mpr ⟨by simp [step,hdn,hae], ?_⟩⟩
      cases z with
      | nil => apply gs
      | cons f t =>
        obtain ⟨hb,hg⟩ := gc.mp hg.2
        simp [step,hu] at hb
        exact gc.mpr ⟨by simpa [step,hu] using hab.trans hb,hg⟩
    · refine ⟨d::z, hs.cons_cons _, by simp [add_comm],
        gc.mpr ⟨by simp [step,hdn,hde], ?_⟩⟩
      cases z with
      | nil => apply gs
      | cons f t =>
        obtain ⟨hb,hg⟩ := gc.mp hg.2
        simp [step,hu] at hb
        exact gc.mpr ⟨by simpa [step,hu] using hb.trans (hbc.trans hcd),hg⟩
  · obtain ⟨hbd,hg⟩ := gc.mp hg.2
    have hu : (s+1)%(2*m) < m := by
      by_contra hn
      simp [step,hn,(hbc.trans hcd).not_gt] at hbd
    have hu' := two_up hm hdn hu
    have hy : r <+ y := by
      rcases sublist_cons_iff.mp hr with ht | ⟨t,rfl,_⟩
      · rcases sublist_cons_iff.mp ht with ht | ⟨t,rfl,_⟩
        · exact ht
        · have := (gc.mp hg).1
          simp [step,hu',hcd.not_gt] at this
      · have := (gc.mp hg).1
        simp [step,hu',had.not_gt] at this
    refine ⟨a::c::r, ((hy.cons_cons _).cons_cons _).cons _, by simp [add_comm],
      gc.mpr ⟨by simpa [step,hdn] using hae, gc.mpr ⟨by simpa [step,hu] using hac,?_⟩⟩⟩
    cases r with
    | nil => apply gs
    | cons f t =>
      obtain ⟨hd,hg⟩ := gc.mp hg
      simp [step,hu'] at hd
      exact gc.mpr ⟨by simpa [step,hu'] using hcd.trans hd,hg⟩

omit [LinearOrder α] in
lemma nonempty_last {u : List α} (hu : u ≠ []) : ∃ v e, u = v ++ [e] := by
  induction u using List.reverseRecOn with
  | nil => exact (hu rfl).elim
  | append_singleton u e _ => exact ⟨u,e,rfl⟩

lemma guarded {d : α} (hm : 2 ≤ m) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (high : ∀ e ∈ z, d < e) (rich : 6*m < size m z) (x y : List α) :
    size m (x ++ z ++ (b::d::a::c::y)) = size m (x ++ z ++ (d::a::c::y)) := by
  refine le_antisymm ?_ (size_mono _ ((Sublist.refl _).append ((Sublist.refl _).cons _)))
  have hm' : 0 < m := by omega
  obtain ⟨w,hw,hg,he⟩ := best m (x ++ z ++ (b::d::a::c::y))
  obtain ⟨u,t,rfl,hu,ht⟩ := sublist_append_iff.mp hw
  obtain ⟨p,q,rfl,hp,hq⟩ := sublist_append_iff.mp hu
  have hn : q ≠ [] := by
    intro hq0
    rw [hq0,append_nil] at he hg
    have h1 := lower (hp.append ht) hg
    have h2 := bound_up hm' x (b::d::a::c::y)
    have h3 := bound_lo hm' x z
    have h4 := bound_lo hm' (x ++ z) (b::d::a::c::y)
    omega
  obtain ⟨v,e,rfl⟩ := nonempty_last hn
  rcases sublist_cons_iff.mp ht with h | ⟨r,rfl,hr⟩
  · exact he.le.trans (lower ((hp.append hq).append h) hg)
  rw [← append_assoc, append_assoc (p ++ v), singleton_append] at hg
  obtain ⟨h₁,h₂⟩ := ga.mp hg
  have he' := high e (hq.subset (by simp))
  obtain ⟨f,hf,hfl,hfg⟩ := replace_low hm hab hbc hcd he' hr h₂
  have hg' : Good m 0 ((p ++ (v ++ [e])) ++ f) := by
    rw [← append_assoc, append_assoc (p ++ v), singleton_append]
    exact ga.mpr ⟨h₁,hfg⟩
  have hl := lower ((hp.append hq).append hf) hg'
  simp only [length_append,length_cons] at he hl
  omega

omit [LinearOrder α] in
lemma sub_ofFn {n k : ℕ} (f : Fin n → α) (e : Fin k ↪o Fin n) :
    ofFn (fun i => f (e i)) <+ ofFn f := by
  refine sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    ⟨OrderEmbedding.ofStrictMono
      (fun i => (e (i.cast length_ofFn)).cast length_ofFn.symm) ?_, ?_⟩
  · intro i j hij
    exact e.strictMono (show i.cast length_ofFn < j.cast length_ofFn from hij)
  · intro i
    simp [OrderEmbedding.ofStrictMono]; rfl

lemma size_perm {n : ℕ} (hm : 0 < m) (w : Equiv.Perm (Fin n)) (f : Fin n → α)
    (hf : ∀ i j, f i < f j ↔ w i < w j) :
    size m (ofFn f) = longest w m := by
  have hs (j : ℕ) : j / m % 2 = 0 ↔ j % (2*m) < m := by
    rw [← Nat.mod_mul_left_div_self, Nat.div_eq_zero_iff]
    simp [hm.ne']
  have he {k : ℕ} (e : Fin k ↪o Fin n) :
      Good m 0 (ofFn (fun i => f (e i))) ↔
        ∀ (j : ℕ) (hj : j+1 < k),
          if j / m % 2 = 0 then w (e ⟨j,by omega⟩) < w (e ⟨j+1,hj⟩)
          else w (e ⟨j+1,hj⟩) < w (e ⟨j,by omega⟩) := by
    simp only [Good,step,zero_add,length_ofFn,List.getElem_ofFn,hf,hs]
  unfold longest
  apply le_antisymm
  · obtain ⟨x,hx,hg,hl⟩ := best m (ofFn f)
    rw [hl]
    refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨?_,?_⟩)
    · simpa using hx.length_le
    obtain ⟨i,hi⟩ := sublist_iff_exists_fin_orderEmbedding_get_eq.mp hx
    let e : Fin x.length ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun j => (i j).cast length_ofFn) (fun _ _ h => i.strictMono h)
    refine ⟨e, (he e).mp ?_⟩
    have hr : (fun j => f (e j)) = x.get := by
      funext j
      simp only [hi, get_ofFn]; rfl
    rwa [hr,ofFn_get]
  · refine Finset.sup_le fun k hk => ?_
    obtain ⟨e,hh⟩ := (Finset.mem_filter.mp hk).2
    simpa using lower (sub_ofFn f e) ((he e).mpr hh)

end
end Waves

open scoped BigOperators Classical
namespace Waves
noncomputable section

variable {A K : Type} [Fintype A] [RCLike K]

def av (n : ℕ) (f : List A → K) := 𝔼 x : Fin n → A, f (ofFn x)

variable {n k : ℕ} {f g : List A → K}

lemma av_eq (h : ∀ x, x.length = n → f x = g x) : av n f = av n g :=
  Finset.expect_congr rfl fun _ _ => h _ length_ofFn

lemma av_le {f g : List A → ℝ} (h : ∀ x, x.length = n → f x ≤ g x) :
    av n f ≤ av n g :=
  Finset.expect_le_expect fun _ _ => h _ length_ofFn

lemma av_const [Nonempty A] (n : ℕ) (a : K) : av n (fun _ : List A => a) = a :=
  Fintype.expect_const _

lemma av_zero (f : List A → K) : av 0 f = f [] := by
  simp [av]

lemma av_add (n : ℕ) (f g : List A → K) :
    av n (fun x => f x + g x) = av n f + av n g := Finset.expect_add_distrib ..

lemma av_sub (n : ℕ) (f g : List A → K) :
    av n (fun x => f x - g x) = av n f - av n g := Finset.expect_sub_distrib ..

lemma av_mul (n : ℕ) (f : List A → K) (a : K) :
    av n (fun x => f x * a) = av n f * a := (Finset.expect_mul ..).symm

lemma mul_av (n : ℕ) (a : K) (f : List A → K) :
    av n (fun x => a * f x) = a * av n f := (Finset.mul_expect ..).symm

lemma av_comm (n k : ℕ) (f : List A → List A → K) :
    av n (fun x => av k (fun y => f x y)) = av k (fun y => av n (fun x => f x y)) :=
  Finset.expect_comm _ _ (fun x y => f (ofFn x) (ofFn y))

lemma av_append (n k : ℕ) (f : List A → K) :
    av (n+k) f = av n (fun x => av k (fun y => f (x++y))) := by
  unfold av
  rw [← Finset.expect_product', Finset.univ_product_univ]
  symm
  apply Fintype.expect_equiv (Fin.appendEquiv n k)
  intro i
  change f (ofFn i.1 ++ ofFn i.2) = f (ofFn (Fin.append i.1 i.2))
  rw [ofFn_fin_append]

lemma av_one (f : List A → K) : av 1 f = 𝔼 x, f [x] := by
  unfold av
  apply Fintype.expect_equiv (Equiv.funUnique _ _)
  intro x
  simp [ofFn_succ,Equiv.funUnique]

lemma av_cons (n : ℕ) (f : List A → K) : av (n+1) f = 𝔼 x, av n (fun y => f (x::y)) := by
  rw [add_comm, av_append, av_one]
  simp

lemma av_nonneg {f : List A → ℝ} (h : ∀ x, x.length = n → 0 ≤ f x) : 0 ≤ av n f :=
  Finset.expect_nonneg fun _ _ => h _ length_ofFn

lemma av_upper [Nonempty A] {f : List A → ℝ} {c : ℝ} (h : ∀ x, x.length = n → f x ≤ c) : av n f ≤ c :=
  Finset.expect_le Finset.univ_nonempty fun _ _ => h _ length_ofFn

lemma av_lower [Nonempty A] {f : List A → ℝ} {c : ℝ} (h : ∀ x, x.length = n → c ≤ f x) : c ≤ av n f :=
  Finset.le_expect Finset.univ_nonempty fun _ _ => h _ length_ofFn

lemma av_cs (n : ℕ) (f g : List A → ℝ) :
    av n (fun x => f x * g x) ^ 2 ≤ av n (fun x => f x ^ 2) * av n (fun x => g x ^ 2) :=
  Finset.expect_mul_sq_le_sq_mul_sq _ (fun x => f (ofFn x)) (fun x => g (ofFn x))

lemma av_norm (n : ℕ) (f : List A → K) : ‖av n f‖ ≤ av n (fun x => ‖f x‖) :=
  RCLike.norm_expect_le (K := K)

lemma av_abs (n : ℕ) (f : List A → ℝ) : |av n f| ≤ av n (fun x => |f x|) :=
  Finset.abs_expect_le ..

def variance (n : ℕ) (f : List A → ℝ) := av n (fun x => (f x - av n f)^2)

lemma var_pos (n : ℕ) (f : List A → ℝ) : 0 ≤ variance n f := av_nonneg fun _ _ => sq_nonneg _

lemma second [Nonempty A] (n : ℕ) (f : List A → ℝ) (c : ℝ) :
    av n (fun x => (f x - c)^2) = av n (fun x => f x ^ 2) - 2 * c * av n f + c^2 := by
  simp_rw [show ∀ x, (f x - c)^2 = f x ^ 2 - 2*c*f x + c^2 from fun x => by ring]
  rw [av_add, av_sub, mul_av, av_const]

lemma var_eq [Nonempty A] (n : ℕ) (f : List A → ℝ) :
    variance n f = av n (fun x => f x ^ 2) - (av n f)^2 := by
  rw [variance,second]
  ring

lemma var_le [Nonempty A] (n : ℕ) (f : List A → ℝ) (c : ℝ) :
    variance n f ≤ av n (fun x => (f x - c)^2) := by
  rw [var_eq, second]
  nlinarith [sq_nonneg (av n f - c)]

/- 8. Variance from an insertion preserving the score

Match equal-mean weights on windows of two adjacent lengths. Sum over
disjoint windows and use Cauchy-Schwarz. Telescoping gives a block length
with a large standard deviation whenever the mean gains at least one. -/

variable [Nonempty A]

def windows (d : ℕ) (P : List A → ℝ) : ℕ → List A → ℝ
  | 0, _ => 0
  | r+1, x => P (x.take d) + windows d P r (x.drop d)

omit [Fintype A] [Nonempty A] in
lemma windows_app (d r : ℕ) (P : List A → ℝ) {x : List A} (hx : x.length = d) (y : List A) :
    windows d P (r+1) (x++y) = P x + windows d P r y := by
  subst d
  simp [windows]

lemma windows_mom {d : ℕ} {P : List A → ℝ} (hp : ∀ x, x.length = d → P x ∈ Set.Icc (0:ℝ) 1)
    {r n : ℕ} (hn : r*d ≤ n) :
    av n (windows d P r) = r * av d P ∧ variance n (windows d P r) ≤ r := by
  induction r generalizing n with
  | zero =>
    simp [show windows d P 0 = fun _ => 0 from rfl, variance, av_const]
  | succ r ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
    obtain ⟨h1,h2⟩ := ih (n := k) (by omega)
    let W := windows d P r
    have ha : av (d+k) (windows d P (r+1)) = av d P + av k W := by
      rw [av_append]
      refine Eq.trans (av_eq (g := fun x => P x + av k W) ?_) (by rw [av_add, av_const])
      intro x hx
      simp_rw [windows_app d r P hx]
      rw [av_add, av_const]
    refine ⟨by rw [ha, Nat.cast_succ,add_mul,one_mul,add_comm,← h1], ?_⟩
    have h3 : av d (fun x => P x ^2) ≤ 1 := av_upper fun x hx => by
      obtain ⟨h₀,h₁⟩ := hp x hx
      nlinarith
    rw [var_eq,ha,av_append]
    have hb : av d (fun x => av k (fun y => windows d P (r+1) (x++y) ^2)) =
        av d (fun x => P x ^2) + 2 * av d P * av k W + av k (fun y => W y ^2) := by
      refine Eq.trans (av_eq (g := fun x => P x ^2 + 2 * P x * av k W +
        av k (fun y => W y ^2)) ?_) (by rw [av_add,av_add,av_mul,mul_av,av_const])
      intro x hx
      simp_rw [windows_app d r P hx,add_sq]
      rw [av_add,av_add,av_const,mul_av]
    rw [hb,Nat.cast_succ]
    rw [var_eq] at h2
    change av k (fun y => W y ^2) - av k W ^2 ≤ _ at h2
    nlinarith [sq_nonneg (av d P)]

def Balance (d : ℕ) (P Q F : List A → ℝ) :=
  ∀ x y, av d (fun w => P w * F (x ++ w ++ y)) =
    av (d+1) (fun w => Q (w.take d) * F (x ++ w ++ y))

omit [Nonempty A] in
lemma windows_expand (d k r : ℕ) (P F : List A → ℝ) (x : List A) :
    av (d+k) (fun w => windows d P (r+1) w * F (x++w)) =
    av k (fun y => av d (fun w => P w * F (x++w++y))) +
    av d (fun w => av k (fun y => windows d P r y * F (x++w++y))) := by
  rw [av_append, av_comm k d, ← av_add]
  apply av_eq
  intro w hw
  simp_rw [windows_app d r P hw,add_mul,append_assoc]
  rw [av_add]

lemma windows_balance {d : ℕ} {P Q F : List A → ℝ} (hb : Balance d P Q F)
    {r n : ℕ} (hn : r*d ≤ n) (x : List A) :
    av n (fun w => windows d P r w * F (x++w)) =
    av (n+1) (fun w => windows d Q r w * F (x++w)) := by
  induction r generalizing n x with
  | zero => simp [windows, av_const]
  | succ r ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
    rw [windows_expand, Nat.add_assoc, windows_expand]
    congr 1
    · simp_rw [hb x]
      rw [show k+1 = 1+k by omega, av_append 1 k, av_comm 1 k]
      apply av_eq
      intro y _
      rw [av_append d 1, av_comm d 1]
      apply av_eq
      intro v _
      apply av_eq
      intro w hw
      rw [← hw, take_left]
      simp [append_assoc]
    · exact av_eq fun w _ => ih (by omega) (x++w)

lemma windows_cov {d : ℕ} {P : List A → ℝ} (hp : ∀ x, x.length = d → P x ∈ Set.Icc (0:ℝ) 1)
    {r n : ℕ} (hn : r*d ≤ n) (F : List A → ℝ) :
    |av n (fun w => windows d P r w * F w) - r * av d P * av n F| ≤
      Real.sqrt r * Real.sqrt (variance n F) := by
  obtain ⟨h₁,h₂⟩ := windows_mom hp hn
  let W := windows d P r
  have h₃ := av_cs n (fun x => W x - av n W) (fun x => F x - av n F)
  change _ ≤ variance n W * variance n F at h₃
  have he : av n (fun x => (W x - av n W) * (F x - av n F)) =
      av n (fun w => W w * F w) - r * av d P * av n F := by
    simp_rw [sub_mul, mul_sub]
    rw [av_sub, av_sub, av_sub, av_mul, mul_av, av_const]
    change av n W = _ at h₁
    rw [h₁]
    ring
  rw [he] at h₃
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact h₃.trans (mul_le_mul_of_nonneg_right h₂ (var_pos ..))

structure Switch (d : ℕ) (F : List A → ℝ) where
  P : List A → ℝ
  Q : List A → ℝ
  short : ∀ x, x.length = d → P x ∈ Set.Icc (0:ℝ) 1
  long : ∀ x, x.length = d → Q x ∈ Set.Icc (0:ℝ) 1
  prob : av d P = av d Q
  bal : Balance d P Q F

variable {d : ℕ} {F : List A → ℝ}

lemma change_mean (S : Switch d F) {r n : ℕ} (hn : r*d ≤ n) :
    r * av d S.P * (av (n+1) F - av n F) ≤
    Real.sqrt r * (Real.sqrt (variance (n+1) F) + Real.sqrt (variance n F)) := by
  have h := windows_balance S.bal hn []
  simp only [nil_append] at h
  have h₁ := (abs_le.mp (windows_cov S.short hn F)).2
  have h₂ := (abs_le.mp (windows_cov S.long (hn.trans (Nat.le_succ _)) F)).1
  rw [← S.prob,← h] at h₂
  linarith

lemma large_sd (S : Switch d F) {r : ℕ} (hr : 0 < r)
    (gain : av (r*d) F + 1 ≤ av (r*d+d) F) :
    ∃ k, r*d ≤ k ∧ k ≤ r*d+d ∧
      Real.sqrt r * av d S.P ≤ 2 * d * Real.sqrt (variance k F) := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image (Finset.Icc (r*d) (r*d+d))
      (fun k => Real.sqrt (variance k F)) ⟨r*d,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
  refine ⟨k,hk₁,hk₂,?_⟩
  have hpos : 0 < Real.sqrt (r : ℝ) := by positivity
  have hv (i : ℕ) (hi : i ≤ d) :
      Real.sqrt r * av d S.P * (av (r*d+i) F - av (r*d) F) ≤
        2 * i * Real.sqrt (variance k F) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := change_mean S (r := r) (n := r*d+i) (by omega)
      rw [show (r : ℝ) * av d S.P = Real.sqrt r * (Real.sqrt r * av d S.P) by
        rw [← mul_assoc, ← sq,Real.sq_sqrt (by positivity)],mul_assoc] at h
      have h' := le_of_mul_le_mul_left h hpos
      rw [← add_assoc (r*d) i 1]
      push_cast
      linarith [ih (by omega),hm (r*d+i) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),
        hm (r*d+i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
  have hp : 0 ≤ av d S.P := av_nonneg fun x hx => (S.short x hx).1
  exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ av (r*d+d) F - av (r*d) F)).trans
    (hv d le_rfl)

/- Construct the guard by requesting a sequence of ranks, allowing
many trials for each. Exclude low tags by a union bound. -/

def bit (p : Prop) : ℝ := if p then 1 else 0

lemma bit01 (p : Prop) : bit p ∈ Set.Icc (0:ℝ) 1 := by unfold bit; split <;> simp

lemma bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases h : p <;> simp [bit,h]

lemma bit_or (p q r : Prop) (h : p ∧ q → r) : bit p + bit q - 1 ≤ bit r := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit,hp,hq] at * <;> split_ifs <;> simp_all

lemma freq_high (key : A → ℕ) (n : ℕ) (eps : ℝ)
    (h : 1-eps ≤ 𝔼 a, bit (4 ≤ key a)) :
    1 - n * eps ≤ av n (fun z => bit (∀ a ∈ z, 4 ≤ key a)) := by
  induction n with
  | zero => simp [av_zero,bit]
  | succ n ih =>
    rw [av_cons]
    have h' : 𝔼 a, (bit (4 ≤ key a) + av n (fun z => bit (∀ a ∈ z, 4 ≤ key a)) - 1) ≤
        𝔼 a, av n (fun z => bit (∀ t ∈ a::z, 4 ≤ key t)) := by
      apply Finset.expect_le_expect
      intro a _
      refine (show _ = av n (fun z => bit (4 ≤ key a) +
        bit (∀ t ∈ z, 4 ≤ key t) - 1) by rw [av_sub,av_add,av_const,av_const]).le.trans ?_
      apply av_le
      intro z _
      exact bit_or _ _ _ (by simp)
    rw [Finset.expect_sub_distrib,Finset.expect_add_distrib,
      Fintype.expect_const,Fintype.expect_const] at h'
    push_cast
    linarith

lemma miss (key : A → ℕ) (i n : ℕ) :
    av n (fun z => bit (i ∉ z.map key)) = (1 - 𝔼 a, bit (key a = i))^n := by
  induction n with
  | zero => simp [av_zero,bit]
  | succ n ih =>
    rw [av_cons,pow_succ']
    have he (a : A) (z : List A) :
        bit (i ∉ (a::z).map key) = (1-bit (key a = i)) * bit (i ∉ z.map key) := by
      by_cases h : key a = i <;> simp [bit,h,Ne.symm]
    simp_rw [he,mul_av,ih]
    rw [← Finset.expect_mul,Finset.expect_sub_distrib,Fintype.expect_const]

lemma hit_pattern (key : A → ℕ) (b : ℕ) (eps : ℝ) (p : List ℕ)
    (h : ∀ i ∈ p, (1 - 𝔼 a, bit (key a = i))^b ≤ eps) :
    1 - p.length * eps ≤ av (p.length*b) (fun z => bit (p <+ z.map key)) := by
  induction p with
  | nil => simp [av_zero,bit]
  | cons i p ih =>
    specialize ih (fun j hj => h j (by simp [hj]))
    have hi := h i (by simp)
    rw [← miss] at hi
    rw [length_cons,Nat.succ_mul,add_comm (p.length*b),av_append]
    have hh : av b (fun w => av (p.length*b) (fun z =>
        bit (p <+ z.map key) - bit (i ∉ w.map key))) ≤
        av b (fun w => av (p.length*b) (fun z => bit (i::p <+ (w++z).map key))) := by
      apply av_le
      intro w _
      apply av_le
      intro z _
      by_cases hiw : i ∈ w.map key
      · have u : [i] <+ w.map key := singleton_sublist.mpr hiw
        by_cases hp : p <+ z.map key
        · have hv : i::p <+ (w++z).map key := by rw [map_append]; exact u.append hp
          simp [bit,hiw,hp,hv,-map_append]
        · simpa [bit,hiw,hp] using (bit01 (i::p <+ (w++z).map key)).1
      · have := (bit01 (p <+ z.map key)).2
        rw [show bit (i ∉ w.map key) = 1 by simp [bit,hiw]]
        exact (sub_nonpos.mpr this).trans (bit01 _).1
    simp_rw [av_sub,av_const] at hh
    push_cast
    linarith

def peak (m j : ℕ) := 4 + min (j%(2*m)) (2*m-j%(2*m))

lemma peak_bounds (m j : ℕ) : 4 ≤ peak m j ∧ peak m j ≤ 4 + m := by
  unfold peak
  omega

lemma peak_steps (m j : ℕ) (hm : 0 < m) : step m j (peak m j) (peak m (j+1)) := by
  unfold step peak
  have hj := Nat.mod_lt j (by omega : 0 < 2*m)
  rw [← Nat.mod_add_mod j (2*m) 1]
  rcases lt_or_eq_of_le (show j%(2*m)+1 ≤ 2*m by omega) with h|h
  · rw [Nat.mod_eq_of_lt h]
    split <;> omega
  · rw [h, Nat.mod_self]
    split <;> omega

def pattern (m : ℕ) := ofFn (fun i : Fin (6*m+1) => peak m i)

lemma pattern_good (hm : 0 < m) : Good m 0 (pattern m) := by
  intro j hj
  simp only [pattern,zero_add,List.getElem_ofFn]
  exact peak_steps m j hm

variable {m : ℕ} {B : Type} [LinearOrder B]

omit [Fintype A] [Nonempty A] in
lemma raise_good {key : A → ℕ} {v : A → B} (hv : ∀ a b, key a < key b → v a < v b)
    {z : List A} (hz : Good m 0 (z.map key)) : Good m 0 (z.map v) := by
  intro j hj
  have h := hz j (by simpa using hj)
  simp only [step,getElem_map] at h ⊢
  split at h
  · rename_i hh; rw [if_pos hh]; exact hv _ _ h
  · rename_i hh; rw [if_neg hh]; exact hv _ _ h

omit [Fintype A] [Nonempty A] in
lemma pattern_large {key : A → ℕ} {v : A → B} (hv : ∀ a b, key a < key b → v a < v b)
    (hm : 0 < m) {z : List A} (hz : pattern m <+ z.map key) :
    6*m < size m (z.map v) := by
  obtain ⟨p,hp,he⟩ := sublist_map_iff.mp hz
  have h := pattern_good hm
  rw [he] at h
  have hl := lower (hp.map v) (raise_good hv h)
  have he' := congrArg List.length he
  simp [pattern] at he'
  simp [← he'] at hl
  omega

def trials (m : ℕ) := 8 * (6*m+1) * (m+1)
def gap (m : ℕ) := (6*m+1) * trials m
def sides (m : ℕ) := 16 * (gap m + 1)

lemma trial_bound {p : ℝ} (h : p ≤ 1) (h' : 1 / (2*((m:ℝ)+1)) ≤ p) :
    (1-p)^(trials m) ≤ 1 / (4*(6*(m:ℝ)+1)) := by
  let a := 1 / (2*((m:ℝ)+1))
  have ha : 0 ≤ a := by unfold a; positivity
  have hp : 0 ≤ 1-p := by linarith
  have h1 : 4*(6*(m:ℝ)+1) ≤ (1+a)^(trials m) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ a) (trials m))
    unfold a trials
    push_cast
    field_simp
    linarith
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hp _)).trans ?_
  rw [← mul_pow]
  apply pow_le_one₀ (by positivity)
  change a ≤ p at h'
  nlinarith

def ready (m : ℕ) (key : A → ℕ) (z : List A) : Prop :=
  (∀ a ∈ z, 4 ≤ key a) ∧ pattern m <+ z.map key

lemma ready_freq (key : A → ℕ)
    (hi : 1-4/(sides m:ℝ) ≤ 𝔼 a, bit (4 ≤ key a))
    (hr : ∀ i, 4 ≤ i → i ≤ 4 + m → 1 / (2*((m:ℝ)+1)) ≤ 𝔼 a, bit (key a = i)) :
    1/2 ≤ av (gap m) (fun z => bit (ready m key z)) := by
  have ht := hit_pattern key (trials m) (1/(4*(6*(m:ℝ)+1))) (pattern m) (by
    intro i hi
    have hb : 4 ≤ i ∧ i ≤ 4+m := by
      obtain ⟨j,rfl⟩ := mem_ofFn.mp hi
      apply peak_bounds
    exact trial_bound (Finset.expect_le Finset.univ_nonempty fun _ _ => (bit01 _).2)
      (hr i hb.1 hb.2))
  have hp : (pattern m).length = 6*m+1 := length_ofFn
  rw [hp, ← gap] at ht
  have hu := freq_high key (gap m) _ hi
  have hv : av (gap m) (fun z => bit (∀ a ∈ z, 4 ≤ key a) +
      bit (pattern m <+ z.map key) - 1) ≤ av (gap m) (fun z => bit (ready m key z)) :=
    av_le fun _ _ => bit_or _ _ _ id
  rw [av_sub,av_add,av_const] at hv
  apply le_trans _ hv
  have he : (gap m:ℝ) * (4/(sides m:ℝ)) ≤ 1/4 := by
    unfold sides
    push_cast
    field_simp
    linarith
  have hf : ((6*m+1:ℕ):ℝ) * (1/(4*(6*(m:ℝ)+1))) = 1/4 := by
    push_cast
    field_simp
  linarith

def score (m : ℕ) (v : A → B) (x : List A) := (size m (x.map v) : ℝ)

def width (m : ℕ) := gap m + 4

def longWeight (m : ℕ) (key : A → ℕ) (w : List A) :=
  bit (ready m key (w.take (gap m)) ∧ ((w.drop (gap m)).map key).take 4 = [1,3,0,2])

def shortWeight (m : ℕ) (key : A → ℕ) (w : List A) :=
  av 1 (fun u => longWeight m key (w.take (gap m) ++ u ++ w.drop (gap m)))

omit [Nonempty A] in
lemma insert_avg (m : ℕ) (H : List A → ℝ) :
    av (width m) (fun w => av 1 (fun u => H (w.take (gap m) ++ u ++ w.drop (gap m)))) =
      av (width m + 1) H := by
  unfold width
  rw [show gap m + 4 + 1 = gap m + (1+4) by omega, av_append, av_append (gap m) (1+4)]
  apply av_eq
  intro z hz
  rw [av_comm 4 1, av_append 1 4]
  apply av_eq
  intro u _
  apply av_eq
  intro y _
  rw [← hz,take_left,drop_left,append_assoc]

omit [Fintype A] [Nonempty A] in
lemma long_take (m : ℕ) (key : A → ℕ) (w : List A) :
    longWeight m key (w.take (width m)) = longWeight m key w := by
  simp [longWeight,width,take_take,drop_take,map_take]

omit [Fintype A] [Nonempty A] in
lemma silent (hm : 2 ≤ m) {key : A → ℕ} {v : A → B}
    (hv : ∀ a b, key a < key b → v a < v b)
    (x y z w : List A) (hz : z.length = gap m) (b : A)
    (h : longWeight m key (z ++ [b] ++ w) ≠ 0) :
    score m v (x ++ (z ++ [b] ++ w) ++ y) = score m v (x ++ (z ++ w) ++ y) := by
  have hq : ready m key z ∧ ((b::w).map key).take 4 = [1,3,0,2] := by
    rw [longWeight,← hz,append_assoc,singleton_append,take_left,drop_left] at h
    unfold bit at h
    split at h
    · assumption
    · contradiction
  obtain ⟨⟨hi,hp⟩,hw⟩ := hq
  match w with
  | [] | [_] | [_,_] => simp at hw
  | d::a::c::r =>
    simp at hw
    obtain ⟨hb,hd,ha,hc⟩ := hw
    have hh : ∀ e ∈ z.map v, v d < e := by
      intro e he
      obtain ⟨q,hq,rfl⟩ := mem_map.mp he
      exact hv _ _ (by have := hi q hq; omega)
    have h' := guarded hm (hv a b (by omega)) (hv b c (by omega)) (hv c d (by omega))
      hh (pattern_large hv (by omega) hp) (x.map v) ((r++y).map v)
    simpa [score,append_assoc] using congrArg Nat.cast (α := ℕ) (β := ℝ) h'

omit [Nonempty A] in
lemma switch_bal (hm : 2 ≤ m) {key : A → ℕ} {v : A → B}
    (hv : ∀ a b, key a < key b → v a < v b) :
    Balance (width m) (shortWeight m key) (longWeight m key) (score m v) := by
  intro x y
  rw [← insert_avg]
  apply av_eq
  intro w hw
  rw [shortWeight,← av_mul]
  apply av_eq
  intro u hu
  rw [long_take]
  by_cases h : longWeight m key (w.take (gap m) ++ u ++ w.drop (gap m)) = 0
  · rw [h,zero_mul,zero_mul]
  obtain ⟨b,rfl⟩ := length_eq_one_iff.mp hu
  have hz : (w.take (gap m)).length = gap m := by simp [hw,width]
  rw [silent hm hv x y _ _ hz b h,take_append_drop]

def makeSwitch (hm : 2 ≤ m) {key : A → ℕ} {v : A → B}
    (hv : ∀ a b, key a < key b → v a < v b) :
    Switch (width m) (score m v) where
  P := shortWeight m key
  Q := longWeight m key
  short _ _ := ⟨av_nonneg fun _ _ => (bit01 _).1, av_upper fun _ _ => (bit01 _).2⟩
  long _ _ := bit01 _
  prob := by
    unfold shortWeight
    rw [insert_avg, av_append (width m) 1]
    apply av_eq
    intro w hw
    refine Eq.trans (av_eq (g := fun _ => longWeight m key w) ?_) (av_const _ _)
    intro u _
    rw [← long_take m key (w++u),← hw,take_left]
  bal := switch_bal hm hv

omit [Nonempty A] in
lemma exact_tags (key : A → ℕ) (p : List ℕ) (q : ℝ) (h : ∀ i ∈ p, (𝔼 a, bit (key a = i)) = q) :
    av p.length (fun x => bit (x.map key = p)) = q ^ p.length := by
  induction p with
  | nil => simp [av_zero,bit]
  | cons i p ih =>
    have he (x : A) (y : List A) : bit ((x::y).map key = i::p) =
        bit (key x = i) * bit (y.map key = p) := by simp [bit_and]
    rw [length_cons,av_cons,pow_succ']
    simp_rw [he,mul_av, ih (fun j hj => h j (by simp [hj]))]
    rw [← Finset.expect_mul,h i (by simp)]

omit [Nonempty A] in
lemma long_freq {key : A → ℕ} {q : ℝ}
    (ht : ∀ i, i < 4 → (𝔼 a, bit (key a = i)) = q) :
    av (width m) (longWeight m key) = av (gap m) (fun z => bit (ready m key z)) * q^4 := by
  unfold width
  rw [av_append,← av_mul]
  apply av_eq
  intro z hz
  have he : av 4 (fun x => bit (x.map key = [1,3,0,2])) = q ^ 4 := by
    exact exact_tags key [1,3,0,2] q (fun i hi => ht i (by simp at hi; omega))
  rw [← he, ← mul_av]
  apply av_eq
  intro x hx
  rw [longWeight,← hz,take_left,drop_left, take_of_length_le (by simp [hx]),bit_and]

omit [Fintype A] [Nonempty A] in
lemma score_add (hm : 1 ≤ m) (v : A → B) (x y : List A) :
    |score m v (x++y) - (score m v x + score m v y)| ≤ 2*m := by
  unfold score
  rw [map_append,abs_sub_le_iff]
  constructor
  · have h := bound_up hm (x.map v) (y.map v)
    rw [sub_le_iff_le_add']
    exact_mod_cast h
  · have h := bound_lo hm (x.map v) (y.map v)
    rw [sub_le_iff_le_add']
    exact_mod_cast h

lemma score_gain (hm : 2 ≤ m) {key : A → ℕ} {v : A → B}
    (hv : ∀ a b, key a < key b → v a < v b)
    (hf : 1/2 ≤ av (gap m) (fun z => bit (ready m key z))) (n : ℕ) :
    av n (score m v) + 1 ≤ av (n+width m) (score m v) := by
  have h : 2*(m:ℝ)+1 ≤ av (width m) (score m v) := by
    unfold width
    rw [av_append]
    have he : 2*(m:ℝ)+1 ≤ 6*(m:ℝ) * av (gap m) (fun z => bit (ready m key z)) := by
      have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    refine he.trans ?_
    rw [← mul_av]
    apply av_le
    intro z _
    apply av_lower
    intro y _
    by_cases hr : ready m key z
    · have h' := pattern_large hv (by omega : 0 < m) hr.2
      have h'' := size_mono m (sublist_append_left (z.map v) (y.map v))
      simp [bit,hr,score]
      exact_mod_cast (h'.le.trans h'')
    · simp [bit,hr,score]
  rw [av_append]
  have he : av n (score m v) + 1 = av n (fun x => score m v x + 1) := by
    rw [av_add,av_const]
  rw [he]
  apply av_le
  intro x _
  have hu : av (width m) (fun y => score m v x + score m v y - 2*m) ≤
      av (width m) (fun y => score m v (x++y)) := by
    refine av_le fun y _ => ?_
    linarith [(abs_le.mp (score_add (by omega : 1 ≤ m) v x y)).1]
  rw [av_sub,av_add,av_const,av_const] at hu
  linarith

abbrev Tile (m t : ℕ) := Fin (sides m) × Fin (m+1) × Fin (t+1)

def tag {m t : ℕ} (x : Tile m t) := if x.1.val < 4 then x.1.val else 4+x.2.1.val

def value {m t : ℕ} (x : Tile m t) := toLex (tag x, x.2.2)

lemma tag_lift {m t : ℕ} (x y : Tile m t) (h : tag x < tag y) : value x < value y :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

lemma many (m : ℕ) : 16 ≤ sides m := by unfold sides; omega

lemma prod_av {U V : Type} [Fintype U] [Fintype V] (f : U × V → ℝ) :
    (𝔼 x, f x) = 𝔼 u, 𝔼 v, f (u,v) := by
  rw [← Finset.expect_product, Finset.univ_product_univ]

lemma fin_freq {i n : ℕ} (hi : i < n) :
    (𝔼 x : Fin n, bit (x.val = i)) = 1/(n:ℝ) := by
  simp only [bit, show ∀ x : Fin n, x.val = i ↔ x = ⟨i,hi⟩ from
      fun x => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩,
    Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.card_fin]

lemma hi_first (m : ℕ) :
    (𝔼 a : Fin (sides m), bit (4 ≤ a.val)) = 1 - 4/(sides m:ℝ) := by
  have : NeZero (sides m) := ⟨by have := many m; omega⟩
  have e (x : ℕ) : bit (4 ≤ x) = 1 - bit (x = 0) - bit (x = 1) - bit (x = 2) - bit (x = 3) := by
    unfold bit
    split_ifs <;> first | omega | norm_num
  have := many m
  simp_rw [e,Finset.expect_sub_distrib,Fintype.expect_const]
  rw [fin_freq (by omega : 0 < sides m),fin_freq (by omega : 1 < sides m),
    fin_freq (by omega : 2 < sides m),fin_freq (by omega : 3 < sides m)]
  ring

lemma tag_high (m t : ℕ) :
    1-4/(sides m:ℝ) ≤ 𝔼 x : Tile m t, bit (4 ≤ tag x) := by
  have e (x : Tile m t) : 4 ≤ tag x ↔ 4 ≤ x.1.val := by unfold tag; split <;> omega
  rw [prod_av]
  simp only [e,Fintype.expect_const,hi_first,le_refl]

lemma tag_low (m t i : ℕ) (hi : i < 4) :
    (𝔼 x : Tile m t, bit (tag x = i)) = 1/(sides m:ℝ) := by
  have e (x : Tile m t) : tag x = i ↔ x.1.val = i := by unfold tag; split <;> omega
  rw [prod_av]
  simp only [e,Fintype.expect_const]
  exact fin_freq (lt_of_lt_of_le hi (by have := many m; omega))

lemma tag_rank (m t i : ℕ) (h : 4 ≤ i) (h' : i ≤ 4+m) :
    1 / (2*((m:ℝ)+1)) ≤ 𝔼 x : Tile m t, bit (tag x = i) := by
  have he (x : Tile m t) : tag x = i ↔ 4 ≤ x.1.val ∧ x.2.1.val = i-4 := by
    unfold tag
    split <;> omega
  rw [prod_av]
  simp_rw [he,bit_and,← Finset.mul_expect]
  have hr : (𝔼 y : Fin (m+1) × Fin (t+1), bit (y.1.val = i-4)) = 1/((m:ℝ)+1) := by
    rw [prod_av]
    simp only [Fintype.expect_const,fin_freq (by omega : i-4 < m+1),Nat.cast_add,Nat.cast_one]
  rw [hr, ← Finset.expect_mul,hi_first]
  have hm : (16:ℝ) ≤ sides m := by exact_mod_cast many m
  have hs : (0:ℝ) < sides m := by linarith
  field_simp
  nlinarith

def statistic (m t : ℕ) := score m (@value m t)

lemma sd_tile (hm : 2 ≤ m) (t : ℕ) {r : ℕ} (hr : 0 < r) :
    ∃ k, r * width m ≤ k ∧ k ≤ r * width m + width m ∧
      Real.sqrt r ≤ (4 * width m * (sides m:ℝ)^4) * Real.sqrt (variance k (statistic m t)) := by
  have : NeZero (sides m) := ⟨by have := many m; omega⟩
  have hf := ready_freq _ (tag_high m t) (tag_rank m t)
  let S := makeSwitch hm (@tag_lift m t)
  obtain ⟨k,h₁,h₂,h₃⟩ := large_sd S hr (score_gain hm tag_lift hf _)
  refine ⟨k,h₁,h₂,?_⟩
  rw [S.prob] at h₃
  change Real.sqrt r * av (width m) (longWeight m (@tag m t)) ≤
    2 * width m * Real.sqrt (variance k (statistic m t)) at h₃
  rw [long_freq (tag_low m t)] at h₃
  have h₄ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ) ≤ (1/(sides m:ℝ))^4))
    (Real.sqrt_nonneg (r:ℝ))).trans h₃
  have hs : (0:ℝ) < sides m := by exact_mod_cast (show 0 < sides m by have := many m; omega)
  field_simp at h₄
  linarith

/- 9. A triangular array of independent blocks

Bounded changes give second and fourth moment estimates. A Taylor
estimate for characteristic functions controls the sum of the blocks.
The cost at joins is negligible on the chosen scale. -/

def Stable (D : ℝ) (F : List A → ℝ) :=
  ∀ x y a b, |F (x ++ a::y) - F (x ++ b::y)| ≤ D

omit [Fintype A] [Nonempty A] in
lemma stable_score (hm : 1 ≤ m) (v : A → B) : Stable (8*m) (score m v) := by
  intro x y a b
  have ha := abs_le.mp (score_add hm v x (a::y))
  have hb := abs_le.mp (score_add hm v x (b::y))
  have ha' := abs_le.mp (score_add hm v [a] y)
  have hb' := abs_le.mp (score_add hm v [b] y)
  have he (q : A) : score m v [q] = 1 := by
    have hu := size_le m [v q]
    have hl := lower (Sublist.refl _) (gs m 0 (v q))
    simp only [length_singleton] at hu hl
    simp [score, le_antisymm hu hl]
  rw [he,singleton_append] at ha' hb'
  rw [abs_le]
  constructor <;> linarith

def smooth (F : List A → ℝ) (x : List A) := av 1 (fun u => F (x++u))

lemma stable_smooth {D : ℝ} (h : Stable D F) : Stable D (smooth F) := by
  intro x y a b
  rw [smooth,smooth,← av_sub]
  exact (av_abs ..).trans (av_upper (fun u _ => by simpa [append_assoc] using h x (y++u) a b))

lemma near_smooth {D : ℝ} (h : Stable D F) (x u : List A) (hu : u.length = 1) :
    |F (x++u) - smooth F x| ≤ D := by
  obtain ⟨a,rfl⟩ := length_eq_one_iff.mp hu
  unfold smooth
  refine (show F (x++[a]) - av 1 (fun u => F (x++u)) =
      av 1 (fun v => F (x++[a]) - F (x++v)) by rw [av_sub,av_const]).symm ▸ ?_
  refine (av_abs ..).trans (av_upper ?_)
  intro v hv
  obtain ⟨b,rfl⟩ := length_eq_one_iff.mp hv
  exact h x [] a b

lemma fourth_step {z D : ℝ} (y : ℝ) (h : |z-y| ≤ D) :
    z^4 ≤ y^4 + 4 * y^3 * (z-y) + 8 * y^2 * D^2 + 3 * D^4 := by
  have hs : (z-y)^2 ≤ D^2 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have ht := pow_le_pow_left₀ (sq_nonneg _) hs 2
  have hu := mul_le_mul_of_nonneg_left hs (sq_nonneg y)
  linarith only [hu,ht,sq_nonneg (y*(z-y)-(z-y)^2)]

lemma moment_step {D : ℝ} (h : Stable D F) (x : List A) (c : ℝ) :
    av 1 (fun u => (F (x++u) - c)^2) ≤ (smooth F x - c)^2 + D^2 ∧
    av 1 (fun u => (F (x++u) - c)^4) ≤
      (smooth F x - c)^4 + 8 * (smooth F x - c)^2 * D^2 + 3 * D^4 := by
  let Y := smooth F x - c
  have hzero : av 1 (fun u => F (x++u) - c - Y) = 0 := by
    rw [av_sub,av_sub,av_const,av_const]
    exact sub_self _
  have hu (u : List A) (hu : u.length = 1) : |F (x++u) - c - Y| ≤ D := by
    unfold Y
    rw [sub_sub_sub_cancel_right]
    exact near_smooth h _ _ hu
  constructor
  · refine (av_le (g := fun u => Y^2 + 2 * Y * (F (x++u) - c - Y) + D^2) ?_).trans ?_
    · intro u hlu
      have h' := pow_le_pow_left₀ (abs_nonneg _) (hu u hlu) 2
      rw [sq_abs] at h'
      linarith only [h']
    · rw [av_add,av_add,av_const,av_const,mul_av,hzero,mul_zero,add_zero]
  · refine (av_le (g := fun u => Y^4 + 4 * Y^3 * (F (x++u) - c - Y) +
        8 * Y^2 * D^2 + 3 * D^4) (fun u hlu => fourth_step Y (hu u hlu))).trans ?_
    rw [av_add,av_add,av_add,av_const,av_const,av_const,mul_av,hzero,mul_zero,add_zero]

lemma moments {D : ℝ} (h : Stable D F) (n : ℕ) :
    variance n F ≤ n * D^2 ∧ av n (fun x => (F x - av n F)^4) ≤ 4 * n^2 * D^4 := by
  induction n generalizing F with
  | zero => simp [variance,av_zero]
  | succ n ih =>
    obtain ⟨h2,h4⟩ := ih (stable_smooth h)
    have he : av (n+1) F = av n (smooth F) := av_append _ _ _
    unfold variance at *
    rw [he,av_append,av_append]
    constructor
    · refine (av_le (fun x _ => (moment_step h x (av n (smooth F))).1)).trans ?_
      rw [av_add,av_const]
      push_cast
      linarith
    · refine (av_le (fun x _ => (moment_step h x (av n (smooth F))).2)).trans ?_
      rw [av_add,av_add,av_mul,mul_av,av_const]
      push_cast
      linarith only [h4,mul_le_mul_of_nonneg_right h2 (sq_nonneg D),show 0 ≤ D^4 by positivity]

lemma third_moment {D : ℝ} (h : Stable D F) (n : ℕ) :
    av n (fun x => |F x - av n F|^3) ≤ Real.sqrt (variance n F) * (2 * n * D^2) := by
  have ht := av_cs n (fun x => |F x - av n F|) (fun x => (F x - av n F)^2)
  simp_rw [show ∀ x : ℝ, |x| * x^2 = |x|^3 from fun x => by rw [pow_succ' |x| 2,sq_abs],
    sq_abs, ← pow_mul] at ht
  refine (Real.le_sqrt_of_sq_le ht).trans ?_
  change Real.sqrt (variance n F * av n (fun x => (F x - av n F)^4)) ≤ _
  rw [Real.sqrt_mul (var_pos ..)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, (moments h n).2.trans (le_of_eq (by ring))⟩

open Complex

def wave (a : ℝ) := Complex.exp (I * a)

lemma wave_unit (a : ℝ) : ‖wave a‖ = 1 := norm_exp_I_mul_ofReal _

lemma wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  simp [wave, mul_add, Complex.exp_add]

lemma wave_bound (a : ℝ) : ‖wave a - 1‖ ≤ |a| := by
  rw [wave,norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.abs_sin_le_abs (x := a/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

lemma wave_diff (u a b : ℝ) : ‖wave (u*a) - wave (u*b)‖ ≤ |u| * |a-b| := by
  rw [show u*a = u*b + u*(a-b) by ring, wave_add, ← mul_sub_one, norm_mul,wave_unit,one_mul,
    ← abs_mul]
  exact wave_bound _

def cf (n : ℕ) (F : List A → ℝ) (u c : ℝ) := av n (fun x => wave (u * (F x - c)))

lemma cf_bound (n : ℕ) (F : List A → ℝ) (u c : ℝ) : ‖cf n F u c‖ ≤ 1 :=
  (av_norm ..).trans (av_upper fun _ _ => (wave_unit _).le)

lemma av_close {f g : List A → ℂ} {b : ℝ} (h : ∀ x, x.length = n → ‖f x - g x‖ ≤ b) :
    ‖av n f - av n g‖ ≤ b := by
  rw [← av_sub]
  exact (av_norm ..).trans (av_upper h)

lemma cf_join (hm : 1 ≤ m) (v : A → B) (u c d : ℝ) (n k : ℕ) :
    ‖cf (n+k) (score m v) u (c+d) - cf n (score m v) u c * cf k (score m v) u d‖ ≤
      |u| * (2*m) := by
  unfold cf
  rw [av_append,← av_mul]
  apply av_close
  intro x _
  rw [← mul_av]
  apply av_close
  intro y _
  rw [← wave_add,← mul_add]
  refine (wave_diff ..).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  rw [show score m v (x++y) - (c+d) - (score m v x - c + (score m v y - d)) =
    score m v (x++y) - (score m v x + score m v y) by ring]
  exact score_add hm v x y

lemma chain_norm {x y z : ℂ} {a b : ℝ} (h : ‖x-y‖ ≤ a) (g : ‖y-z‖ ≤ b) :
    ‖x-z‖ ≤ a+b := by
  simpa [dist_eq_norm] using (dist_triangle x y z).trans (by simpa [dist_eq_norm] using add_le_add h g : _ ≤ a+b)

lemma cf_many (hm : 1 ≤ m) (v : A → B) (u c : ℝ) (r k a : ℕ) :
    ‖cf (r*k+a) (score m v) u (r*c) - cf k (score m v) u c ^ r‖ ≤
      |u| * (a + 2*(m:ℝ)*r) := by
  induction r with
  | zero =>
    simp only [zero_mul,zero_add,Nat.cast_zero,mul_zero,pow_zero,add_zero]
    unfold cf
    rw [← av_const (A := A) a (1:ℂ)]
    apply av_close
    intro x hx
    rw [sub_zero]
    refine (wave_bound _).trans ?_
    rw [abs_mul,score,abs_of_nonneg (by positivity : 0 ≤ (size m (x.map v):ℝ))]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact_mod_cast (show size m (x.map v) ≤ a by simpa [hx] using size_le m (x.map v))
  | succ r ih =>
    rw [Nat.succ_mul,add_right_comm,Nat.cast_succ,add_mul,one_mul,pow_succ]
    refine (chain_norm (cf_join hm v u (r*c) c (r*k+a) k)
      (show ‖cf (r*k+a) (score m v) u (r*c) * cf k (score m v) u c -
        cf k (score m v) u c ^ r * cf k (score m v) u c‖ ≤ |u| * (a+2*(m:ℝ)*r) from ?_)).trans ?_
    · rw [← sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (cf_bound ..)).trans ih
    · exact le_of_eq (by ring)

lemma wave_taylor (a : ℝ) : ‖wave a - (1 + I*a - (a:ℂ)^2/2)‖ ≤ 4*|a|^3 := by
  by_cases ha : |a| ≤ 1
  · have h := Complex.exp_bound (x := I*a) (by simpa) (n := 3) (by decide)
    unfold wave
    rw [show (1 + I*a - (a:ℂ)^2/2) =
        ∑ j ∈ Finset.range 3, (I*a)^j/(j.factorial:ℂ) by
      norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,I_sq]; ring]
    refine h.trans ?_
    norm_num [Nat.factorial]
    linarith [show 0 ≤ |a|^3 by positivity]
  · rw [show wave a - (1 + I*a - (a:ℂ)^2/2) =
        (wave a - 1) - I*a + (a:ℂ)^2/2 by ring]
    refine (norm_add_le ..).trans ((add_le_add
      (norm_sub_le_of_le (wave_bound a) (le_refl _)) (le_refl _)).trans ?_)
    norm_num
    have h1 : |a| ≤ |a|^2 := by nlinarith
    have h2 : |a|^2 ≤ |a|^3 := by nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg a)]
    linarith [sq_abs a]

omit [Nonempty A] in
lemma av_cast (n : ℕ) (f : List A → ℝ) :
    av n (fun x => (f x:ℂ)) = ((av n f : ℝ) : ℂ) := by
  simp [av, Fintype.expect_eq_sum_div_card]

lemma cf_second (F : List A → ℝ) (k : ℕ) (u : ℝ) :
    ‖cf k F u (av k F) - (1 - (u:ℂ)^2 * variance k F / 2)‖ ≤
    4 * |u|^3 * av k (fun x => |F x - av k F|^3) := by
  let L (x : List A) := F x - av k F
  have he : av k L = 0 := by unfold L; rw [av_sub,av_const,sub_self]
  let H (x : List A) := (1:ℂ) + (I*u)*(L x:ℂ) - ((u:ℂ)^2/2)*((L x ^ 2:ℝ):ℂ)
  have hh : av k H = 1 - (u:ℂ)^2 * variance k F / 2 := by
    unfold H
    rw [av_sub,av_add,av_const,mul_av,mul_av,av_cast,av_cast,he]
    change 1 + I * (u:ℂ) * ((0:ℝ):ℂ) - (u:ℂ)^2 / 2 * variance k F = _
    push_cast
    ring
  rw [← hh,cf,← av_sub,← mul_av]
  apply (av_norm ..).trans
  apply av_le
  intro x _
  have hb := wave_taylor (u * L x)
  rw [abs_mul, mul_pow] at hb
  change ‖wave (u * L x) - H x‖ ≤ 4 * |u|^3 * |L x|^3
  unfold H
  push_cast at hb ⊢
  convert hb using 1 <;> ring_nf

lemma cf_error {D : ℝ} (h : Stable D F) (k : ℕ) (u : ℝ) :
    ‖cf k F u (av k F) - (1 - (u:ℂ)^2 * variance k F / 2)‖ ≤
      8 * |u|^3 * Real.sqrt (variance k F) * k * D^2 := by
  refine (cf_second ..).trans ((mul_le_mul_of_nonneg_left (third_moment h k)
    (by positivity : 0 ≤ 4 * |u|^3)).trans ?_)
  exact le_of_eq (by ring)

lemma unit_powers {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (r : ℕ) :
    ‖x^r-y^r‖ ≤ r * ‖x-y‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    have h₁ : ‖x^r * x - x^r * y‖ ≤ ‖x-y‖ := by
      rw [← mul_sub,norm_mul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
    have h₂ : ‖x^r * y - y^r * y‖ ≤ r * ‖x-y‖ := by
      rw [← sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans ih
    exact (chain_norm h₁ h₂).trans (le_of_eq (by push_cast; ring))

def poly (m : ℕ) := 4 * width m * (sides m)^4 + width m + 8*m + 2

lemma poly_ge (m : ℕ) :
    2 ≤ poly m ∧ 8*m ≤ poly m ∧ width m ≤ poly m ∧ 4 * width m * (sides m)^4 ≤ poly m := by
  unfold poly
  omega

lemma block_params {z n d : ℕ} (hz : 2 ≤ z) (hd : 0 < d) (hd' : d ≤ z) (hn : 2*z^47 ≤ n) :
    ∃ r : ℕ, z^26 ≤ r ∧ (r*d+d)*z^20 ≤ n ∧ n ≤ (r*d+2*z)*z^20 := by
  have hp : 0 < z := by omega
  have hpow : 0 < z^26 := by positivity
  have h₁ : (z^26+1)*(d*z^20) ≤ n := calc
    _ ≤ (2*z^26)*(z*z^20) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hd')
    _ = 2*z^47 := by ring
    _ ≤ n := hn
  let a := n/(d*z^20)
  have ha : z^26+1 ≤ a := (Nat.le_div_iff_mul_le (by positivity)).mpr h₁
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  refine ⟨r, by omega, ?_, ?_⟩
  · rw [← Nat.succ_mul, mul_assoc,← hr]
    exact Nat.div_mul_le_self _ _
  · have hr' : a*(d*z^20) + n%(d*z^20) = n := Nat.div_add_mod' _ _
    have hb := Nat.mod_lt n (by positivity : 0 < d*z^20)
    rw [hr,Nat.succ_mul] at hr'
    calc
      n ≤ r*(d*z^20) + 2*(d*z^20) := by omega
      _ = (r*d + 2*d)*z^20 := by ring
      _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
lemma pick_block (hm : 2 ≤ m) (t : ℕ) (hn : 2*(poly m)^47 ≤ n) :
    ∃ k a : ℕ, n = (poly m)^20 * k + a ∧ a ≤ 2*(poly m)^21 ∧
      (poly m:ℝ)^12 ≤ Real.sqrt (variance k (statistic m t)) ∧
      (k:ℝ) ≤ 2 * (poly m:ℝ)^3 * Real.sqrt (variance k (statistic m t))^2 := by
  obtain ⟨hz,hD,hd,hC⟩ := poly_ge m
  have hd' : 0 < width m := by unfold width; omega
  have hz' : 0 < poly m := by omega
  obtain ⟨r,hr,hr',hr''⟩ := block_params hz hd' hd hn
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨k,hk,hk',hs⟩ := sd_tile hm t hrp
  have h₁ : (poly m)^20*k ≤ n := by rw [mul_comm]; exact (Nat.mul_le_mul_right _ hk').trans hr'
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h₁
  refine ⟨k,a,ha,?_,?_,?_⟩
  · have h₂ : n ≤ (poly m)^20*k + 2*(poly m)^21 := calc
      n ≤ _ := hr''
      _ ≤ (k+2*poly m)*(poly m)^20 := by gcongr
      _ = _ := by ring
    omega
  · have hs' : Real.sqrt r ≤ (poly m:ℝ) * Real.sqrt (variance k (statistic m t)) :=
      hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Real.sqrt_nonneg _))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < poly m by positivity)
    refine le_trans (Real.le_sqrt_of_sq_le ?_) hs'
    rw [show ((poly m:ℝ) * (poly m:ℝ)^12)^2 = (poly m:ℝ)^26 by ring]
    exact_mod_cast hr
  · have hk'' : k ≤ 2 * poly m * r := calc
      k ≤ _ := hk'
      _ = (r+1)*width m := by ring
      _ ≤ (2*r)*poly m := Nat.mul_le_mul (by omega) hd
      _ = _ := by ring
    have hs' : Real.sqrt r ≤ (poly m:ℝ) * Real.sqrt (variance k (statistic m t)) :=
      hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Real.sqrt_nonneg _))
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs' 2
    rw [Real.sq_sqrt (Nat.cast_nonneg r)] at hh
    calc
      (k:ℝ) ≤ 2 * (poly m:ℝ) * r := by exact_mod_cast hk''
      _ ≤ 2 * (poly m:ℝ) * ((poly m:ℝ) * Real.sqrt (variance k (statistic m t)))^2 := by gcongr
      _ = _ := by ring

def basic (t : ℝ) (r : ℕ) : ℂ := 1 + (-(t:ℂ)^2/2)/r

lemma basic_bound {t : ℝ} {r : ℕ} (hr : 0 < r) (ht : t^2 ≤ (r:ℝ)) :
    ‖basic t r‖ ≤ 1 := by
  rw [show basic t r = ((1 + (-t^2/2)/r:ℝ):ℂ) by simp [basic],Complex.norm_real,Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

lemma basic_error {z u t s D : ℝ} (hz : 1 ≤ z) (hs : 0 < s) (hu : u = t / (z^10*s))
    (hd : 0 ≤ D) (hd' : D ≤ z) (hk : (k:ℝ) ≤ 2 * z^3 * s^2) :
    z^20 * (8 * |u|^3 * s * k * D^2) ≤ 16 * |t|^3 / z := by
  have hp : 0 < z := by linarith
  rw [hu, abs_div, abs_of_pos (show 0 < z^10*s by positivity)]
  calc
    _ ≤ z^20 * (8 * (|t|/(z^10*s))^3 * s * (2*z^3*s^2) * z^2) := by gcongr
    _ = 16 * |t|^3 / z^5 := by field_simp; ring
    _ ≤ _ := by gcongr; exact le_self_pow₀ hz (by decide)

lemma join_error {z t a s D : ℝ} (hz : 1 ≤ z) (hs : z^12 ≤ s) (hd : D ≤ z)
    (ha : a ≤ 2*z^21) :
    |t / (z^10*s)| * (a + D*z^20) ≤ 3 * |t| / z := by
  have hp : 0 < z := by linarith
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [abs_div, abs_of_pos (show 0 < z^10*s by positivity)]
  calc
    _ ≤ |t| / (z^10*s) * (2*z^21 + z*z^20) := by gcongr
    _ ≤ |t| / (z^10*z^12) * (2*z^21 + z*z^20) := by gcongr
    _ = _ := by field_simp; ring

set_option maxHeartbeats 1000000 in
lemma score_normal (hm : 2 ≤ m) (t : ℕ) (hn : 2*(poly m)^47 ≤ n) :
    ∃ c s : ℝ, 0 < s ∧ ∀ u : ℝ, u^2 ≤ ((poly m)^20:ℕ) →
      ‖cf n (statistic m t) (u/s) c - basic u ((poly m)^20) ^ ((poly m)^20)‖ ≤
        3 * |u| / (poly m:ℝ) + 16 * |u|^3 / (poly m:ℝ) := by
  have : NeZero (sides m) := ⟨by have := many m; omega⟩
  obtain ⟨k,a,he,ha,hs,hk⟩ := pick_block hm t hn
  obtain ⟨hz₀,hd₀,_⟩ := poly_ge m
  generalize hzEq : poly m = z at he ha hs hk hz₀ hd₀ ⊢
  let L := statistic m t
  let s := Real.sqrt (variance k L)
  have hz : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hp : (0:ℝ) < z := by linarith
  have hs' : 0 < s := lt_of_lt_of_le (pow_pos hp 12) hs
  let R := z^20
  have hr : (0:ℝ) < R := by rw [show (R:ℝ) = (z:ℝ)^20 from Nat.cast_pow z 20]; exact pow_pos hp _
  have hd : (8:ℝ) * m ≤ z := by exact_mod_cast hd₀
  refine ⟨R * av k L, (z:ℝ)^10*s, mul_pos (pow_pos hp _) hs', ?_⟩
  intro u hu
  let v := u / ((z:ℝ)^10*s)
  have h1 : ‖cf n L v (R * av k L) - cf k L v (av k L)^R‖ ≤ 3*|u|/z := by
    rw [he]
    have h := cf_many (by omega : 1 ≤ m) (@value m t) v (av k L) R k a
    refine h.trans ?_
    rw [show (R:ℝ) = (z:ℝ)^20 from Nat.cast_pow z 20]
    exact join_error hz hs (by linarith) (by exact_mod_cast ha)
  have hu' : 1 - (v:ℂ)^2 * variance k L / 2 = basic u R := by
    have ht : s^2 = variance k L := Real.sq_sqrt (var_pos ..)
    rw [← ht]
    unfold v basic R
    push_cast
    have hp' : (z:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hs'' : (s:ℂ) ≠ 0 := by exact_mod_cast hs'.ne'
    field_simp
    ring
  have h2 := cf_error (stable_score (by omega : 1 ≤ m) (@value m t)) k v
  change ‖cf k L v (av k L) - (1 - (v:ℂ)^2 * variance k L / 2)‖ ≤ _ at h2
  rw [hu'] at h2
  refine chain_norm h1 ((unit_powers (cf_bound ..) (basic_bound (by exact_mod_cast hr) hu) R).trans ?_)
  refine (mul_le_mul_of_nonneg_left h2 hr.le).trans ?_
  rw [show (R:ℝ) = (z:ℝ)^20 from Nat.cast_pow z 20]
  exact basic_error hz hs' rfl (by positivity) hd hk

/- A final independent coordinate breaks ties. Symmetrizing by a
permutation transfers the iid result up to the collision probability. -/

def lastTag {m t : ℕ} (x : Tile m t) := x.2.2

lemma lastTag_freq (m t : ℕ) (i : Fin (t+1)) :
    (𝔼 x : Tile m t, bit (lastTag x = i)) = 1 / ((t:ℝ)+1) := by
  have : NeZero (sides m) := ⟨by have := many m; omega⟩
  rw [prod_av]
  simp only [lastTag,Fintype.expect_const]
  rw [prod_av]
  simp only [Fintype.expect_const,Fin.ext_iff,fin_freq i.isLt,Nat.cast_add,Nat.cast_one]

lemma tag_mem (m t : ℕ) (l : List (Fin (t+1))) :
    (𝔼 x : Tile m t, bit (lastTag x ∈ l)) ≤ l.length / ((t:ℝ)+1) := by
  induction l with
  | nil => simp [bit]
  | cons i l ih =>
    have h : (𝔼 x : Tile m t, bit (lastTag x ∈ i::l)) ≤
        𝔼 x : Tile m t, (bit (lastTag x = i) + bit (lastTag x ∈ l)) := by
      apply Finset.expect_le_expect
      intro x _
      by_cases hi : lastTag x = i <;> by_cases hl : lastTag x ∈ l <;>
        simp only [mem_cons,bit] <;> split_ifs <;> (norm_num; all_goals tauto)
    rw [Finset.expect_add_distrib,lastTag_freq] at h
    rw [length_cons,Nat.cast_add,Nat.cast_one,add_div]
    linarith

lemma tag_collision (m t n : ℕ) :
    av n (fun x : List (Tile m t) => bit (¬(x.map lastTag).Nodup)) ≤ (n:ℝ)^2 / ((t:ℝ)+1) := by
  have : NeZero (sides m) := ⟨by have := many m; omega⟩
  induction n with
  | zero => simp [av_zero,bit]
  | succ n ih =>
    rw [show n+1 = 1+n by omega,av_append, av_comm 1 n]
    have h1 : av n (fun x : List (Tile m t) => av 1 (fun y =>
        bit (¬((y++x).map lastTag).Nodup))) ≤
        av n (fun x : List (Tile m t) => n / ((t:ℝ)+1) + bit (¬(x.map lastTag).Nodup)) := by
      apply av_le
      intro x hx
      rw [av_one]
      have h2 : (𝔼 a : Tile m t, bit (¬(([a]++x).map lastTag).Nodup)) ≤
          𝔼 a : Tile m t, (bit (lastTag a ∈ x.map lastTag) + bit (¬(x.map lastTag).Nodup)) := by
        apply Finset.expect_le_expect
        intro a _
        simp only [singleton_append,map_cons,nodup_cons,bit]
        split_ifs <;> (norm_num; all_goals tauto)
      rw [Finset.expect_add_distrib,Fintype.expect_const] at h2
      have h3 := tag_mem m t (x.map lastTag)
      rw [length_map,hx] at h3
      linarith
    rw [av_add,av_const] at h1
    refine h1.trans ?_
    apply le_trans (add_le_add (le_refl _) ih)
    rw [← add_div]
    push_cast
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith

lemma ranks (f : Fin n → B) (hf : Function.Injective f) :
    ∃ w : Equiv.Perm (Fin n), ∀ i j, f i < f j ↔ w i < w j := by
  let s := Finset.univ.image f
  have hs : s.card = n := by simp [s,Finset.card_image_of_injective _ hf]
  let g : Fin n → s := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  let w := (s.orderIsoOfFin hs).symm
  let u : Fin n → Fin n := fun i => w (g i)
  have hu : Function.Injective u := fun _ _ h => hf (congrArg Subtype.val (w.injective h))
  refine ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu), fun i j => ?_⟩
  exact (w.lt_iff_lt (x := g i) (y := g j)).symm

def permCF (n m : ℕ) (u c : ℝ) : ℂ :=
  𝔼 w : Equiv.Perm (Fin n), wave (u * ((longest w m:ℝ)-c))

lemma shuffled (hm : 0 < m) {t : ℕ} (f : Fin n → Tile m t)
    (hf : ((ofFn f).map lastTag).Nodup) (u c : ℝ) :
    (𝔼 w : Equiv.Perm (Fin n),
      wave (u * (statistic m t (ofFn (fun i => f (w i))) - c))) = permCF n m u c := by
  rw [map_ofFn,nodup_ofFn] at hf
  have he : Function.Injective (fun i => value (f i)) := by
    intro i j h
    apply hf
    exact congrArg (fun y => (ofLex y).2) h
  obtain ⟨p,hp⟩ := ranks _ he
  apply Fintype.expect_equiv (Equiv.mulLeft p)
  intro w
  have h := size_perm hm (p*w) (fun i => value (f (w i))) (fun i j => hp (w i) (w j))
  unfold statistic score
  rw [map_ofFn]
  change wave (u * ((size m (ofFn (fun i => value (f (w i)))) : ℝ)-c)) = _
  rw [h]
  rfl

omit [Nonempty A] in
lemma shuffle_avg (n : ℕ) (H : List A → ℂ) :
    av n H = 𝔼 f : Fin n → A, 𝔼 w : Equiv.Perm (Fin n),
      H (ofFn (fun i => f (w i))) := by
    rw [Finset.expect_comm]
    symm
    apply Eq.trans _ (Fintype.expect_const (ι := Equiv.Perm (Fin n)) (av n H))
    apply Finset.expect_congr rfl
    intro w _
    exact Fintype.expect_equiv (Equiv.arrowCongr w.symm (Equiv.refl _)) _ _ (fun _ => rfl)

lemma transfer (hm : 0 < m) (n t : ℕ) (u c : ℝ) :
    ‖permCF n m u c - cf n (statistic m t) u c‖ ≤ 2 * ((n:ℝ)^2 / (t+1)) := by
  have : NeZero (sides m) := ⟨by have := many m; omega⟩
  let H (x : List (Tile m t)) := wave (u * (statistic m t x - c))
  change ‖permCF n m u c - av n H‖ ≤ _
  rw [shuffle_avg,← Fintype.expect_const (ι := Fin n → Tile m t) (permCF n m u c),
    ← Finset.expect_sub_distrib]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (tag_collision m t n) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← mul_av]
  apply Finset.expect_le_expect
  intro f _
  dsimp only
  by_cases h : ((ofFn f).map lastTag).Nodup
  · rw [show (𝔼 w : Equiv.Perm (Fin n), H (ofFn (fun i => f (w i)))) = permCF n m u c from
          shuffled hm f h u c]
    simp [bit,h,-map_ofFn]
  · rw [show bit (¬((ofFn f).map lastTag).Nodup) = 1 by simp [bit,h,-map_ofFn],mul_one]
    have hl : ‖permCF n m u c‖ ≤ 1 := (RCLike.norm_expect_le (K := ℂ)).trans
        (Finset.expect_le Finset.univ_nonempty fun _ _ => (wave_unit _).le)
    refine (norm_sub_le ..).trans ?_
    have hr : ‖𝔼 w : Equiv.Perm (Fin n), H (ofFn (fun i => f (w i)))‖ ≤ 1 :=
      (RCLike.norm_expect_le (K := ℂ)).trans
        (Finset.expect_le Finset.univ_nonempty fun _ _ => (wave_unit _).le)
    linarith

open Polynomial

def logSize (n : ℕ) := max 1 ⌊Real.log (n:ℝ)⌋₊

lemma logSize_top : Tendsto logSize atTop atTop := by
  exact tendsto_atTop_mono (fun _ => le_max_right _ _)
    (tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

def polyR : Polynomial ℝ :=
  let trials' : Polynomial ℝ := 8 * (6*X+1) * (X+1)
  let g := (6*X+1) * trials'
  let w := g + 4
  let s := 16 * (g+1)
  4*w*s^4+w+8*X+2

lemma polyR_eval (m : ℕ) : polyR.eval (m:ℝ) = (poly m:ℝ) := by
  simp [polyR,poly,width,sides,gap,trials]

lemma logSize_small : ∀ᶠ n in atTop, 2*(poly (logSize n))^47 ≤ n := by
  let p : Polynomial ℝ := 2 * polyR^47
  have ht : Tendsto (fun n => (logSize n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp logSize_top
  have h := (p.tendsto_div_exp_atTop.comp ht).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [h,logSize_top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with n hn hn' hn''
  change p.eval (logSize n:ℝ) / Real.exp (logSize n) < 1 at hn
  rw [div_lt_iff₀ (Real.exp_pos _), one_mul] at hn
  have hu : Real.exp (logSize n) ≤ (n:ℝ) := by
    have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn''
    obtain h₁ : 1 ≤ ⌊Real.log (n:ℝ)⌋₊ := by unfold logSize at hn'; omega
    rw [logSize,max_eq_right h₁,← Real.le_log_iff_exp_le (by linarith : (0:ℝ) < n)]
    exact Nat.floor_le (Real.log_nonneg hnn)
  have hv := hn.le.trans hu
  simp only [p,eval_mul,eval_pow,eval_ofNat,polyR_eval] at hv
  exact_mod_cast hv

lemma poly_top : Tendsto (fun n => poly (logSize n)) atTop atTop := by
  apply tendsto_atTop_mono _ logSize_top
  intro n
  have h := (poly_ge (logSize n)).2.1
  omega

def err (m n : ℕ) (u : ℝ) :=
  2*((n:ℝ)^2/((n:ℝ)^3+1)) + (3*|u|/(poly m:ℝ) + 16*|u|^3/(poly m:ℝ))

lemma err_zero (u : ℝ) : Tendsto (fun n => err (logSize n) n u) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (poly (logSize n):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp poly_top
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^2/((n:ℝ)^3+1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) by
        simpa only [one_div] using! (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := by positivity
    field_simp
    linarith
  simpa [err] using (ha.const_mul 2).add
    ((tendsto_const_nhds (x := 3*|u|) |>.div_atTop hp).add
      (tendsto_const_nhds (x := 16*|u|^3) |>.div_atTop hp))

lemma approx (m n : ℕ) : ∃ c s : ℝ, 0 < s ∧ (2 ≤ m → 2*(poly m)^47 ≤ n →
    ∀ u : ℝ, u^2 ≤ ((poly m)^20:ℕ) →
      ‖permCF n m (u/s) c - basic u ((poly m)^20) ^ ((poly m)^20)‖ ≤ err m n u) := by
  by_cases h : 2 ≤ m ∧ 2*(poly m)^47 ≤ n
  · obtain ⟨c,s,hs,h₁⟩ := score_normal h.1 (n^3) h.2
    refine ⟨c,s,hs,fun _ _ u hu => chain_norm ?_ (h₁ u hu)⟩
    have hh := transfer (by omega : 0 < m) n (n^3) (u/s) c
    have hcast : ((n^3:ℕ):ℝ) = (n:ℝ)^3 := Nat.cast_pow n 3
    rw [hcast] at hh
    exact hh
  · exact ⟨0,1,by norm_num,fun hm hn => (h ⟨hm,hn⟩).elim⟩

lemma basic_lim {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {f : ℕ → ℂ} (u : ℝ)
    (h : ∀ᶠ n in atTop, u^2 ≤ (r n:ℝ) → ‖f n - basic u (r n) ^ r n‖ ≤ err (logSize n) n u) :
    Tendsto f atTop (𝓝 (Complex.exp (-(u:ℂ)^2/2))) := by
  have ht : Tendsto (fun n => (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  refine ((Complex.tendsto_one_add_div_pow_exp (-(u:ℂ)^2/2)).comp hr).congr_dist ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (err_zero u)
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h,ht.eventually (eventually_ge_atTop (u^2))] with n hn hu
  rw [dist_comm,dist_eq_norm]
  exact hn hu

set_option maxHeartbeats 600000 in
theorem logCF :
    ∃ c s : ℕ → ℝ, (∀ n, 0 < s n) ∧ ∀ u : ℝ,
    Tendsto (fun n => permCF n (logSize n) (u/s n) (c n))
      atTop (𝓝 (Complex.exp (-(u:ℂ)^2/2))) := by
  choose c s hs h using fun n => approx (logSize n) n
  refine ⟨c,s,hs,fun u => ?_⟩
  have hr : Tendsto (fun n => (poly (logSize n))^20) atTop atTop := by
    apply tendsto_atTop_mono _ poly_top
    intro n
    exact Nat.le_self_pow (by decide) _
  apply basic_lim hr u
  filter_upwards [logSize_top.eventually (eventually_ge_atTop 2),logSize_small] with n hn hn'
  exact h n hn hn' u

/- Pass from characteristic functions to the specified distribution
functions via weak convergence and the continuity of the Gaussian law. -/

open ProbabilityTheory MeasureTheory

def empirical (X : A → ℝ) : ProbabilityMeasure ℝ := by
  let : MeasurableSpace A := ⊤
  exact ⟨(PMF.uniformOfFintype A).toMeasure.map X,
    Measure.isProbabilityMeasure_map ((measurable_of_finite X).aemeasurable)⟩

lemma char_empirical (X : A → ℝ) (t : ℝ) :
    charFun (empirical X : Measure ℝ) t = 𝔼 a, wave (t * X a) := by
  let : MeasurableSpace A := ⊤
  rw [charFun_apply_real]
  change (∫ x, Complex.exp (t * (x:ℂ) * I) ∂((PMF.uniformOfFintype A).toMeasure.map X)) = _
  rw [integral_map ((measurable_of_finite X).aemeasurable) (by fun_prop), PMF.integral_eq_sum,
    Fintype.expect_eq_sum_div_card, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  simp [wave, PMF.uniformOfFintype_apply,Complex.real_smul, div_eq_mul_inv, mul_comm]

lemma empirical_cdf (X : A → ℝ) (t : ℝ) :
    cdf (empirical X : Measure ℝ) t =
      ((Finset.univ.filter fun a => X a ≤ t).card:ℝ) / Fintype.card A := by
  let : MeasurableSpace A := ⊤
  rw [cdf_eq_real, measureReal_def]
  change (((PMF.uniformOfFintype A).toMeasure.map X) (Set.Iic t)).toReal = _
  rw [Measure.map_apply (measurable_of_finite _) measurableSet_Iic,
    PMF.toMeasure_uniformOfFintype_apply _ ((measurable_of_finite X) measurableSet_Iic)]
  simp [Fintype.card_subtype,Set.preimage]

def normalLaw : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

lemma normal_cdf : IsNondegenerateCDF (cdf (normalLaw : Measure ℝ)) := by
  let μ := gaussianReal 0 1
  refine ⟨monotone_cdf _, (cdf μ).right_continuous,tendsto_cdf_atBot _,tendsto_cdf_atTop _,0,?_⟩
  have hac : volume ≪ μ := gaussianReal_absolutelyContinuous' _ one_ne_zero
  have hl : 0 < μ.real (Set.Iic 0) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h
    have := hac h
    simp at this
  have hu : 0 < μ.real (Set.Iic 0)ᶜ := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h
    have := hac h
    simp at this
  rw [measureReal_compl measurableSet_Iic,probReal_univ] at hu
  change 0 < cdf μ 0 ∧ cdf μ 0 < 1
  rw [cdf_eq_real]
  exact ⟨hl,by linarith⟩

theorem cf_to_cdf (blocks : ℕ → ℕ) (c s : ℕ → ℝ)
    (h : ∀ u : ℝ, Tendsto (fun n => permCF n (blocks n) (u/s n) (c n))
      atTop (𝓝 (Complex.exp (-(u:ℂ)^2/2)))) (t : ℝ) :
    Tendsto (fun n => normalizedCDF blocks c s n t) atTop (𝓝 (cdf (normalLaw : Measure ℝ) t)) := by
  let X (n : ℕ) (w : Equiv.Perm (Fin n)) := ((longest w (blocks n):ℝ) - c n) / s n
  let P (n : ℕ) := empirical (X n)
  have hp : Tendsto P atTop (𝓝 normalLaw) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    change Tendsto (fun n => charFun (empirical (X n) : Measure ℝ) u) atTop
      (𝓝 (charFun (gaussianReal 0 1) u))
    have he (n : ℕ) : charFun (empirical (X n) : Measure ℝ) u =
        permCF n (blocks n) (u/s n) (c n) := by
      rw [char_empirical]
      apply Finset.expect_congr rfl
      intro w _
      unfold X
      congr 1
      ring
    simp_rw [he,charFun_gaussianReal]
    simpa [neg_div] using h u
  have hn : (normalLaw : Measure ℝ) (frontier (Set.Iic t)) = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    change gaussianReal 0 1 _ = 0
    rw [frontier_Iic,measure_singleton]
  have hu := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hp hn
  have hv := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu
  have he (n : ℕ) : normalizedCDF blocks c s n t = cdf (P n : Measure ℝ) t := by
    unfold P
    rw [empirical_cdf,Fintype.card_perm,Fintype.card_fin]
    rfl
  simp_rw [he,cdf_eq_real]
  exact hv

theorem logarithmic :
    HasLimitingLaw (fun n => max 1 ⌊Real.log (n : ℝ)⌋₊) := by
  obtain ⟨c,s,hs,h⟩ := logCF
  exact ⟨c,s,_,hs,normal_cdf,fun t _ => cf_to_cdf logSize c s h t⟩

/- 10. A deterministic sandwich for the square root regime

For q full runs and r remaining letters, disjoint monotone pieces with
q lengths m and a final length r are necessary. Lengths m+1 instead
of m suffice by retaining the more extreme letter at each join. -/

end
end Waves

namespace Waves
noncomputable section
open scoped Classical
variable {α : Type} [LinearOrder α] {x y : List α} {m s k : ℕ} {a b : α}

lemma at_turn (hm : 0 < m) (hs : s % (2*m) = 0 ∨ s % (2*m) = m) :
    ((s+m)%(2*m) = 0 ∨ (s+m)%(2*m) = m) ∧
    ∀ j < m, ((s+j)%(2*m) < m ↔ ¬(s+m)%(2*m) < m) := by
  constructor
  · rw [← Nat.mod_add_mod]
    rcases hs with h | h
    · right; rw [h,zero_add,Nat.mod_eq_of_lt (by omega)]
    · left; rw [h,← two_mul,Nat.mod_self]
  · intro j hj
    rw [← Nat.mod_add_mod s (2*m) j,← Nat.mod_add_mod s (2*m) m]
    rcases hs with h|h
    · rw [h,zero_add,zero_add,Nat.mod_eq_of_lt (by omega : j < 2*m),
        Nat.mod_eq_of_lt (by omega : m < 2*m)]
      omega
    · rw [h,← two_mul m,Nat.mod_self,Nat.mod_eq_of_lt (by omega : m+j < 2*m)]
      omega

lemma turn_end (hm : 0 < m) (hs : s % (2*m) = 0 ∨ s % (2*m) = m)
    (hx : x.length = m) (h : Good m s (x ++ [a]))
    (hb : if (s+m)%(2*m) < m then b ≤ a else a ≤ b) : Good m s (x ++ [b]) := by
  intro j hj
  have hj' : j+1 ≤ x.length := by simpa using hj
  have ht := h j (by simpa using hj')
  rcases hj'.eq_or_lt with he | hl
  · have hjx : j < x.length := by omega
    simp only [getElem_append_left hjx,getElem_append_right he.ge,Nat.sub_eq_zero_of_le he.le,
      getElem_cons_zero,step,(at_turn hm hs).2 j (by omega)] at ht ⊢
    split at hb
    · rename_i h'
      simp [h'] at ht ⊢
      exact hb.trans_lt ht
    · rename_i h'
      simp [h'] at ht ⊢
      exact ht.trans_le hb
  · rw [getElem_append_left (by omega),getElem_append_left hl] at ht ⊢
    exact ht

lemma turn_start (h : Good m s (a::x))
    (hb : if s%(2*m) < m then b ≤ a else a ≤ b) : Good m s (b::x) := by
  cases x with
  | nil => apply gs
  | cons c x =>
    rw [gc] at h ⊢
    refine ⟨?_,h.2⟩
    have ht := h.1
    unfold step at ht ⊢
    split at hb
    · rename_i h'
      rw [if_pos h'] at ht ⊢
      exact hb.trans_lt ht
    · rename_i h'
      rw [if_neg h'] at ht ⊢
      exact ht.trans_le hb

lemma turn_join (hm : 0 < m) (hs : s % (2*m) = 0 ∨ s % (2*m) = m)
    (hx : x.length = m) (h : Good m s (x ++ [a])) (h' : Good m (s+m) (b::y)) :
    ∃ w, w <+ (x ++ [a]) ++ (b::y) ∧ Good m s w ∧ w.length = m + (b::y).length := by
  have he : (if (s+m)%(2*m) < m then a ≤ b else b ≤ a) ∨
      (if (s+m)%(2*m) < m then b ≤ a else a ≤ b) := by split_ifs <;> exact le_total _ _
  rcases he with ha | hb
  · refine ⟨x ++ (a::y), ?_, ga.mpr ⟨h, ?_⟩, by simp [hx]⟩
    · rw [append_assoc]
      exact (Sublist.refl _).append ((Sublist.refl y).cons b |>.cons_cons a)
    · rw [hx]
      exact turn_start h' ha
  · refine ⟨x ++ (b::y), (sublist_append_left _ _).append (Sublist.refl _),
      ga.mpr ⟨turn_end hm hs hx h hb, ?_⟩, by simp [hx]⟩
    rwa [hx]

omit [LinearOrder α] in
lemma sub_split {u v : List α} (h : u ++ v <+ x) :
    ∃ a b, x = a ++ b ∧ u <+ a ∧ v <+ b := by
  generalize he : u ++ v = w at h
  induction h generalizing u v with
  | slnil =>
    simp at he
    exact ⟨[],[],rfl,by simp [he.1],by simp [he.2]⟩
  | cons t _ ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := ih he
    exact ⟨t::a,b,rfl,ha.cons _,hb⟩
  | cons_cons t h ih =>
    cases u with
    | nil =>
      rw [nil_append] at he
      subst v
      exact ⟨[],_,rfl,Sublist.refl _,h.cons_cons _⟩
    | cons q qs =>
      simp only [cons_append,cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨a,b,rfl,ha,hb⟩ := ih he
      exact ⟨q::a,b,rfl,ha.cons_cons _,hb⟩

def admits (m s k : ℕ) (x : List α) :=
  ∃ w, w <+ x ∧ Good m s w ∧ w.length = k

def runs (m r b : ℕ) : ℕ → ℕ → List α → Prop
  | s, 0, x => admits m s r x
  | s, q+1, x => ∃ u v, x = u ++ v ∧ admits m s b u ∧ runs m r b (s+m) q v

lemma need_runs (q r : ℕ)
    (h : admits m s (q*m+r) x) : runs m r m s q x := by
  induction q generalizing x s with
  | zero => simpa [runs] using h
  | succ q ih =>
    obtain ⟨w,hw,hg,hl⟩ := h
    rw [Nat.succ_mul] at hl
    have ht : (w.take m).length = m := by rw [length_take,min_eq_left (by omega)]
    have hd : (w.drop m).length = q*m+r := by rw [length_drop]; omega
    have hs : w.take m ++ w.drop m <+ x := by rwa [take_append_drop]
    obtain ⟨u,v,he,hu,hv⟩ := sub_split hs
    exact ⟨u,v,he,⟨_,hu,gt hg _,ht⟩,ih ⟨_,hv,gd hg _,hd⟩⟩

lemma enough_runs (hm : 0 < m) (hs : s % (2*m) = 0 ∨ s % (2*m) = m)
    (q r : ℕ) (hr : 0 < r) (h : runs m r (m+1) s q x) : admits m s (q*m+r) x := by
  induction q generalizing s x with
  | zero => simpa [runs] using h
  | succ q ih =>
    rw [runs] at h
    obtain ⟨u,v,rfl,⟨p,hp,hg,hl⟩,hv⟩ := h
    obtain ⟨w,hw,hg',hl'⟩ := ih (at_turn hm hs).1 hv
    obtain ⟨l,a,rfl⟩ := nonempty_last (show p ≠ [] by intro he; simp [he] at hl)
    have hh : l.length = m := by simpa using hl
    cases w with
    | nil => simp at hl'; omega
    | cons b w =>
      obtain ⟨z,hz,hzg,hzl⟩ := turn_join hm hs hh hg hg'
      refine ⟨z,hz.trans (hp.append hw),hzg,?_⟩
      rw [Nat.succ_mul]
      omega

lemma reaches {k : ℕ} : k ≤ size m x ↔ admits m 0 k x := by
  constructor
  · intro h
    obtain ⟨w,hw,hg,he⟩ := best m x
    exact ⟨w.take k,(take_sublist ..).trans hw,gt hg _, by rw [length_take,min_eq_left (by omega)]⟩
  · rintro ⟨_,hw,hg,rfl⟩
    exact lower hw hg

theorem sandwich (hm : 0 < m) (q r : ℕ) (hr : 0 < r) (x : List α) :
    (runs m r (m+1) 0 q x → q*m+r ≤ size m x) ∧
    (q*m+r ≤ size m x → runs m r m 0 q x) :=
  ⟨fun h => reaches.mpr (enough_runs hm (Or.inl (Nat.zero_mod _)) q r hr h),
    fun h => need_runs q r (reaches.mp h)⟩

/- Cut at each earliest completion. The unused suffix gives the same
law as an independent word. All waiting times are truncated after the
sample horizon, which preserves the event of fitting within the horizon. -/

variable {A : Type} {P Q : List A → Prop} {n N : ℕ}

def waitFor (P : List A → Prop) : List A → ℕ
  | [] => if P [] then 0 else 1
  | a::x => if P [] then 0 else 1 + waitFor (fun z => P (a::z)) x

def followed (P Q : List A → Prop) (x : List A) :=
  ∃ l r, x = l ++ r ∧ P l ∧ Q r

def extendible (P : List A → Prop) := ∀ x y, P x → P (x++y)

lemma wait_le (h : extendible P) (x : List A) {j : ℕ} (hj : j ≤ x.length) :
    waitFor P x ≤ j ↔ P (x.take j) := by
  induction x generalizing P j with
  | nil => simp [waitFor, show j = 0 by simpa using hj]
  | cons a x ih =>
    by_cases hp : P []
    · have hh : P ((a::x).take j) := h [] _ hp
      simp [waitFor,hp,hh]
    cases j with
    | zero => simp [waitFor,hp]
    | succ j =>
      rw [waitFor,if_neg hp,add_comm,Nat.succ_le_succ_iff,take_succ_cons]
      exact ih (P := fun z => P (a::z)) (fun u v => h (a::u) v) (by simpa using hj)

lemma wait_pos (h : ¬P []) (x : List A) : 0 < waitFor P x := by
  cases x <;> simp [waitFor,h]

lemma followed_early (h : ∀ x y, Q y → Q (x++y)) (hp : P []) (x : List A) :
    followed P Q x ↔ Q x := by
  constructor
  · rintro ⟨l,r,rfl,_,hq⟩
    exact h _ _ hq
  · exact fun hx => ⟨[],x,rfl,hp,hx⟩

lemma followed_late (hp : ¬P []) (a : A) (x : List A) :
    followed P Q (a::x) ↔ followed (fun z => P (a::z)) Q x := by
  constructor
  · rintro ⟨(_|⟨b,l⟩),r,he,hp',hq⟩
    · contradiction
    · simp only [cons_append,cons.injEq] at he
      exact ⟨l,r,he.2,he.1.symm ▸ hp',hq⟩
  · rintro ⟨l,r,rfl,hp',hq⟩
    exact ⟨a::l,r,rfl,hp',hq⟩

variable [Fintype A] [Nonempty A]

lemma renewal (h : ∀ x y, Q y → Q (x++y)) (h0 : ¬Q []) (hn : n ≤ N) (P : List A → Prop) :
    av n (fun x => bit (followed P Q x)) =
    av N (fun w => av (n - waitFor P w) (fun x => bit (Q x))) := by
  induction n generalizing P N with
  | zero =>
    have hz : ¬followed P Q [] := by
      rintro ⟨l,r,he,_,hr⟩
      obtain ⟨_,rfl⟩ := append_eq_nil_iff.mp he.symm
      exact h0 hr
    simp [av_zero,hz,h0,av_const]
  | succ n ih =>
    by_cases hp : P []
    · have hw (w : List A) : waitFor P w = 0 := by cases w <;> simp [waitFor,hp]
      simp_rw [hw,followed_early h hp,Nat.sub_zero,av_const]
    cases N with
    | zero => omega
    | succ N =>
      rw [av_cons,av_cons]
      apply Finset.expect_congr rfl
      intro a _
      simp only [followed_late hp, waitFor, if_neg hp,add_comm 1,Nat.add_sub_add_right]
      exact ih (by omega) (fun z => P (a::z))

lemma wait_cdf (h : extendible P) (hn : n ≤ N) :
    av n (fun x => bit (P x)) = av N (fun w => bit (waitFor P w ≤ n)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [av_append]
  apply av_eq
  intro x hx
  symm
  refine Eq.trans (av_eq (g := fun _ => bit (P x)) ?_) (av_const _ _)
  intro y _
  rw [wait_le h _ (by simp [hx]),← hx,take_left]

def stage (v : A → α) (m s b : ℕ) (x : List A) := admits m s b (x.map v)

omit [Fintype A] [Nonempty A] in
lemma stage_ext (v : A → α) (m s b : ℕ) : extendible (stage v m s b) := by
  rintro x y ⟨w,hw,hg,hl⟩
  exact ⟨w,by rw [map_append]; exact hw.trans (sublist_append_left _ _),hg,hl⟩

omit [Fintype A] [Nonempty A] in
lemma stage_empty (v : A → α) (m s : ℕ) {b : ℕ} (hb : 0 < b) : ¬stage v m s b [] := by
  rintro ⟨w,hw,_,hl⟩
  have hh := hw.length_le
  simp at hh
  simp [hh] at hl
  omega

omit [Fintype A] [Nonempty A] [LinearOrder α] in
lemma split_map {u v : List α} {x : List A} (f : A → α) (h : x.map f = u ++ v) :
    ∃ l r, x = l ++ r ∧ l.map f = u ∧ r.map f = v := by
  exact ⟨x.take u.length,x.drop u.length,(take_append_drop ..).symm,by rw [map_take,h,take_left],
    by rw [map_drop,h,drop_left]⟩

omit [Fintype A] [Nonempty A] in
lemma runs_next (v : A → α) (m r b s q : ℕ) (x : List A) :
    runs m r b s (q+1) (x.map v) ↔
      followed (stage v m s b) (fun y => runs m r b (s+m) q (y.map v)) x := by
  rw [runs]
  constructor
  · rintro ⟨p,w,he,hp,hw⟩
    obtain ⟨l,r,rfl,rfl,rfl⟩ := split_map v he
    exact ⟨l,r,rfl,hp,hw⟩
  · rintro ⟨l,r,rfl,hp,hw⟩
    exact ⟨_,_,map_append,hp,hw⟩

lemma runs_prefix (m r b s q : ℕ) (x y : List α) (h : runs m r b s q y) :
    runs m r b s q (x++y) := by
  cases q with
  | zero =>
    obtain ⟨w,hw,hg,hl⟩ := h
    exact ⟨w,hw.trans (sublist_append_right _ _),hg,hl⟩
  | succ q =>
    obtain ⟨l,t,rfl,⟨w,hw,hg,hl⟩,ht⟩ := h
    exact ⟨x++l,t,(append_assoc ..).symm,⟨w,hw.trans (sublist_append_right ..),hg,hl⟩,ht⟩

lemma runs_empty {r b : ℕ} (hr : 0 < r) (hb : 0 < b) (m s q : ℕ) :
    ¬runs m r b s q ([] : List α) := by
  cases q with
  | zero =>
    rintro ⟨w,hw,_,hl⟩
    rw [sublist_nil.mp hw] at hl
    simp at hl
    omega
  | succ q =>
    rintro ⟨l,t,he,⟨w,hw,hg,hl⟩,_⟩
    obtain ⟨rfl,rfl⟩ := append_eq_nil_iff.mp he.symm
    rw [sublist_nil.mp hw] at hl
    simp at hl
    omega

def timer (N : ℕ) (v : A → α) (m s b : ℕ) (u : Fin N → A) :=
  waitFor (stage v m s b) (ofFn u)

def both {U V : Type} (X : U → ℕ) (Y : V → ℕ) (a : U × V) := X a.1 + Y a.2

def fits {U : Type} [Fintype U] (N : ℕ) (v : A → α) (m r b s q : ℕ) (Y : U → ℕ) :=
  ∀ n ≤ N, av n (fun x => bit (runs m r b s q (x.map v))) = 𝔼 u, bit (Y u ≤ n)

variable {r b q : ℕ} {v : A → α}

omit [Nonempty A] [Fintype A] in
lemma time_pos (N : ℕ) (v : A → α) (m s b : ℕ) (hb : 0 < b) (u : Fin N → A) :
    0 < timer N v m s b u := wait_pos (stage_empty _ _ _ hb) _

lemma fits_zero (N : ℕ) (v : A → α) (m s b r : ℕ) :
    fits N v m r b s 0 (timer N v m s r) := fun _ hn => wait_cdf (stage_ext v m s r) hn

lemma extend_fit {U : Type} [Fintype U] {Y : U → ℕ} (hr : 0 < r) (hb : 0 < b)
    (h : fits N v m r b (s+m) q Y) (hy : ∀ u, 0 < Y u) :
    fits N v m r b s (q+1) (both (timer N v m s b) Y) := by
  intro n hn
  simp_rw [runs_next]
  have he : ∀ x y : List A, runs m r b (s+m) q (y.map v) →
      runs m r b (s+m) q ((x++y).map v) := by
    intro x y hh
    rw [map_append]
    exact runs_prefix _ _ _ _ _ _ _ hh
  rw [renewal (Q := fun y => runs m r b (s+m) q (y.map v)) he (runs_empty hr hb _ _ _) hn]
  rw [prod_av]
  unfold av
  apply Finset.expect_congr rfl
  intro w _
  refine (h _ (by omega)).trans ?_
  apply Finset.expect_congr rfl
  intro u _
  simp only [both,timer]
  have := hy u
  congr 1
  exact propext (by omega)

lemma both_pos {U V : Type} {X : U → ℕ} {Y : V → ℕ} (h : ∀ u, 0 < X u) (p : U × V) :
    0 < both X Y p := Nat.add_pos_left (h _) _

def four (N : ℕ) (v : A → α) (m b : ℕ) :=
  both (timer N v m 0 b) (both (timer N v m m b)
    (both (timer N v m (m+m) b) (timer N v m (m+m+m) b)))

lemma five_fit (N : ℕ) (v : A → α) (m r b : ℕ) (hr : 0 < r) (hb : 0 < b) :
    av N (fun x => bit (runs m r b 0 4 (x.map v))) =
      𝔼 u, bit (both (four N v m b) (timer N v m (m+m+m+m) r) u ≤ N) := by
  have h₀ := fits_zero N v m (m+m+m+m) b r
  have h₁ := extend_fit (s := m+m+m) hr hb h₀ (time_pos _ _ _ _ _ hr)
  have h₂ := extend_fit (s := m+m) hr hb h₁ (both_pos (time_pos _ _ _ _ _ hb))
  have h₃ := extend_fit (s := m) hr hb h₂ (both_pos (time_pos _ _ _ _ _ hb))
  have h₄ := extend_fit (s := 0) hr hb (by simpa using h₃ :
      fits N v m r b (0+m) 3 (both (timer N v m m b) (both (timer N v m (m+m) b)
        (both (timer N v m (m+m+m) b) (timer N v m (m+m+m+m) r)))))
    (both_pos (time_pos _ _ _ _ _ hb))
  rw [h₄ N le_rfl]
  simp only [prod_av,both,four,add_assoc]

lemma bit_le {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit,hp,h hp]
  · simpa only [show bit p = 0 by simp [bit,hp]] using (bit01 q).1

omit [Nonempty A] in
lemma av_reverse (n : ℕ) (H : List A → ℝ) : av n (fun x => H x.reverse) = av n H := by
  induction n generalizing H with
  | zero => simp [av_zero]
  | succ n ih =>
    rw [av_cons,av_append n 1,av_comm]
    rw [av_one]
    apply Finset.expect_congr rfl
    intro a _
    simp only [reverse_cons]
    exact ih (fun z => H (z++[a]))

lemma stage_shape (hm : 0 < m) (hs : s%(2*m) = 0 ∨ s%(2*m) = m)
    (hl : x.length ≤ m+1) :
    Good m s x ↔ if (s+m)%(2*m) < m then x.reverse.IsChain (· < ·)
      else x.IsChain (· < ·) := by
  rw [isChain_reverse]
  simp only [isChain_iff_getElem,Good]
  split
  · rename_i h
    exact forall_congr' fun j => forall_congr' fun hj => by
      have hl' := (at_turn hm hs).2 j (by omega)
      simp [step,hl',h]
  · rename_i h
    exact forall_congr' fun j => forall_congr' fun hj => by
      have hl' := (at_turn hm hs).2 j (by omega)
      simp [step,hl',h]

lemma upward {b : ℕ} (hb : 0 < b) (x : List α) :
    b ≤ size b x ↔ ∃ w, w <+ x ∧ IsChain (· < ·) w ∧ w.length = b := by
  rw [reaches,admits]
  refine exists_congr fun w => and_congr_right fun _ => and_congr_left fun hw => ?_
  rw [stage_shape hb (Or.inl (Nat.zero_mod _)) (by omega),zero_add,
    Nat.mod_eq_of_lt (by omega : b < 2*b), if_neg (lt_irrefl _)]

lemma stage_equiv (hm : 0 < m) (hs : s%(2*m) = 0 ∨ s%(2*m) = m)
    (hb : 0 < b) (hl : b ≤ m+1) (x : List α) :
    admits m s b x ↔ if (s+m)%(2*m) < m then b ≤ size b x.reverse else b ≤ size b x := by
  split
  · rename_i h
    rw [upward hb]
    constructor
    · rintro ⟨w,hw,hg,hk⟩
      rw [stage_shape hm hs (by omega),if_pos h] at hg
      exact ⟨w.reverse,hw.reverse,hg,by simpa⟩
    · rintro ⟨w,hw,hg,hk⟩
      have hh := hw.reverse
      rw [reverse_reverse] at hh
      refine ⟨_,hh,?_,by simpa⟩
      rw [stage_shape hm hs (by simp; omega),if_pos h,reverse_reverse]
      exact hg
  · rename_i h
    rw [upward hb,admits]
    refine exists_congr fun w => and_congr_right fun _ => and_congr_left fun hw => ?_
    rw [stage_shape hm hs (by omega),if_neg h]

lemma time_dist (hm : 0 < m) (hs : s%(2*m) = 0 ∨ s%(2*m) = m)
    (hb : 0 < b) (hl : b ≤ m+1) (hn : n ≤ N) (v : A → α) :
    (𝔼 u, bit (timer N v m s b u ≤ n)) = av n (fun x => bit (b ≤ size b (x.map v))) := by
  refine (wait_cdf (stage_ext v m s b) hn).symm.trans ?_
  simp_rw [stage,stage_equiv hm hs hb hl]
  split_ifs
  · simpa only [map_reverse] using av_reverse n (fun x => bit (b ≤ size b (x.map v)))
  · rfl

def tail (n m k : ℕ) := 𝔼 w : Equiv.Perm (Fin n), bit (k ≤ longest w m)

abbrev Dice (t : ℕ) := Tile 0 t

def roll {t : ℕ} : Dice t → ℕ ×ₗ Fin (t+1) := @value 0 t

lemma roll_transfer (hm : 0 < m) (n t k : ℕ) :
    |tail n m k - av n (fun x : List (Dice t) => bit (k ≤ size m (x.map roll)))| ≤
      (n:ℝ)^2 / (t+1) := by
  have : NeZero (sides 0) := ⟨by have := many 0; omega⟩
  let H (x : List (Dice t)) := bit (k ≤ size m (x.map roll))
  have he : av n H = 𝔼 f : Fin n → Dice t, 𝔼 w : Equiv.Perm (Fin n),
      H (ofFn (fun i => f (w i))) := by
    rw [Finset.expect_comm]
    symm
    apply Eq.trans _ (Fintype.expect_const (ι := Equiv.Perm (Fin n)) (av n H))
    apply Finset.expect_congr rfl
    intro w _
    exact Fintype.expect_equiv (Equiv.arrowCongr w.symm (Equiv.refl _)) _ _ (fun _ => rfl)
  change |tail n m k - av n H| ≤ _
  rw [he,← Fintype.expect_const (ι := Fin n → Dice t) (tail n m k),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le ..).trans (le_trans ?_ (tag_collision 0 t n))
  apply Finset.expect_le_expect
  intro f _
  by_cases h : ((ofFn f).map (@lastTag 0 t)).Nodup
  · have hh : (𝔼 w : Equiv.Perm (Fin n), H (ofFn (fun i => f (w i)))) = tail n m k := by
      rw [map_ofFn,nodup_ofFn] at h
      have hi : Function.Injective (fun i => roll (f i)) := by
        intro i j hij
        apply h
        exact congrArg (fun y => (ofLex y).2) hij
      obtain ⟨p,hp⟩ := ranks _ hi
      apply Fintype.expect_equiv (Equiv.mulLeft p)
      intro w
      have hr := size_perm hm (p*w) (fun i => roll (f (w i))) (fun i j => hp (w i) (w j))
      unfold H
      rw [map_ofFn]
      change bit (k ≤ size m (ofFn (fun i => roll (f (w i))))) = _
      rw [hr]
      rfl
    rw [hh,sub_self,abs_zero]
    exact (bit01 _).1
  · have hx : ∀ (Z : Equiv.Perm (Fin n) → Prop), (𝔼 w, bit (Z w)) ∈ Set.Icc (0:ℝ) 1 :=
      fun Z => ⟨Finset.expect_nonneg (fun _ _ => (bit01 _).1),
        Finset.expect_le Finset.univ_nonempty fun _ _ => (bit01 _).2⟩
    have h₁ : tail n m k ∈ Set.Icc (0:ℝ) 1 := hx _
    have h₂ : (𝔼 w : Equiv.Perm (Fin n), H (ofFn (fun i => f (w i)))) ∈ Set.Icc (0:ℝ) 1 := hx _
    dsimp only
    rw [show bit (¬((ofFn f).map (@lastTag 0 t)).Nodup) = 1 by simp [bit,h,-map_ofFn]]
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

/- Continuous limiting distribution functions give uniform convergence.
Use this to pass to the law of independent sums on varying finite spaces. -/

end
end Waves

namespace Waves
noncomputable section
open scoped Classical
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  [Nonempty U] [Nonempty V] [Nonempty W]

def distFn (X : U → ℝ) (t : ℝ) := 𝔼 u, bit (X u ≤ t)

def sPlus (X : U → ℝ) (Y : V → ℝ) (p : U × V) := X p.1 + Y p.2

lemma dist01 (X : U → ℝ) (t : ℝ) : distFn X t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.expect_nonneg (fun _ _ => (bit01 _).1), Finset.expect_le Finset.univ_nonempty
    fun _ _ => (bit01 _).2⟩

omit [Nonempty U] in
lemma dist_mono (X : U → ℝ) : Monotone (distFn X) := by
  intro x y h
  exact Finset.expect_le_expect fun a _ => bit_le fun hx => hx.trans h

omit [Nonempty U] [Nonempty V] in
lemma dist_sum (X : U → ℝ) (Y : V → ℝ) (t : ℝ) :
    distFn (sPlus X Y) t = 𝔼 v, distFn X (t-Y v) := by
  rw [distFn,prod_av,Finset.expect_comm]
  simp only [sPlus,distFn,le_sub_iff_add_le]

omit [Nonempty U] [Nonempty V] in
lemma sum_swap (X : U → ℝ) (Y : V → ℝ) :
    distFn (sPlus X Y) = distFn (sPlus Y X) := by
  funext t
  rw [distFn,distFn,prod_av,prod_av,Finset.expect_comm]
  simp only [sPlus,add_comm]

lemma dist_pair (X : U → ℝ) (Y : V → ℝ) (a b : ℝ) :
    distFn X a * distFn Y b ≤ distFn (sPlus X Y) (a+b) ∧
    distFn (sPlus X Y) (a+b) ≤ distFn X a + distFn Y b := by
  rw [dist_sum]
  constructor
  · unfold distFn
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro v _
    change distFn X a * bit (Y v ≤ b) ≤ distFn X _
    by_cases h : Y v ≤ b
    · rw [show bit (Y v ≤ b) = 1 by simp [bit,h],mul_one]
      exact dist_mono X (by linarith)
    · rw [show bit (Y v ≤ b) = 0 by simp [bit,h],mul_zero]
      exact (dist01 ..).1
  · have he : distFn X a + distFn Y b = 𝔼 v, (distFn X a + bit (Y v ≤ b)) := by
      rw [Finset.expect_add_distrib,Fintype.expect_const]
      rfl
    rw [he]
    apply Finset.expect_le_expect
    intro v _
    by_cases h : Y v ≤ b
    · rw [show bit (Y v ≤ b) = 1 by simp [bit,h]]
      exact (dist01 ..).2.trans (le_add_of_nonneg_left (dist01 ..).1)
    · rw [show bit (Y v ≤ b) = 0 by simp [bit,h],add_zero]
      exact dist_mono X (by linarith)

omit [Nonempty U] [Nonempty W] in
lemma dist_contract (X : U → ℝ) (Z : W → ℝ) (Y : V → ℝ) {e : ℝ}
    (h : ∀ t, |distFn X t - distFn Z t| ≤ e) (t : ℝ) :
    |distFn (sPlus X Y) t - distFn (sPlus Z Y) t| ≤ e := by
  rw [dist_sum,dist_sum,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty fun _ _ => h _)

structure Regular (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  cont : Continuous F
  left : Tendsto F atBot (𝓝 0)
  right : Tendsto F atTop (𝓝 1)
  pos : ∀ t, 0 < F t

variable {F G : ℝ → ℝ} {D : ℕ → ℝ → ℝ}

def Conv (D : ℕ → ℝ → ℝ) (F : ℝ → ℝ) := ∀ t, Tendsto (fun n => D n t) atTop (𝓝 (F t))

lemma at_close (h : Conv D F) (x : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, |D n x - F x| < e := by
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h x) e he

lemma cdf_uniform (hf : Regular F) (h : Conv D F) (hd : ∀ n, Monotone (D n))
    (hb : ∀ n x, D n x ∈ Set.Icc (0:ℝ) 1) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ x, |D n x - F x| ≤ e := by
  have he' : 0 < e/4 := by positivity
  obtain ⟨a,ha⟩ := (hf.left.eventually (gt_mem_nhds he')).exists
  obtain ⟨b,hb'⟩ := (hf.right.eventually (lt_mem_nhds (show 1-e/4 < 1 by linarith))).exists
  have hw (x : ℝ) : ∃ u v : ℝ, x ∈ Set.Ioo u v ∧ F v - F u < e/2 := by
    obtain ⟨d,hd',hh⟩ := Metric.continuousAt_iff.mp (show ContinuousAt F x from hf.cont.continuousAt) (e/4) he'
    simp only [Real.dist_eq] at hh
    refine ⟨x-d/2,x+d/2,⟨by linarith,by linarith⟩,?_⟩
    have h1 := abs_lt.mp (hh (x := x-d/2) (abs_lt.mpr ⟨by linarith,by linarith⟩))
    have h2 := abs_lt.mp (hh (x := x+d/2) (abs_lt.mpr ⟨by linarith,by linarith⟩))
    linarith
  choose u v hx hv using hw
  obtain ⟨s,hs⟩ := (isCompact_Icc (a := a) (b := b)).elim_finite_subcover
    (fun x => Set.Ioo (u x) (v x)) (fun _ => isOpen_Ioo)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have hh : ∀ᶠ n in atTop, ∀ i ∈ s, |D n (u i) - F (u i)| < e/4 ∧
      |D n (v i) - F (v i)| < e/4 :=
    (eventually_all_finset s).mpr fun i _ => (at_close h _ he').and (at_close h _ he')
  filter_upwards [hh,at_close h a he',at_close h b he'] with n hn hl hr x
  obtain ⟨hd₀,hd₁⟩ := hb n x
  have h₁ : F x ≤ 1 := le_of_tendsto (h x) (Eventually.of_forall fun k => (hb k x).2)
  rw [abs_le]
  by_cases hxa : x ≤ a
  · constructor <;> linarith [abs_lt.mp hl,hf.mono hxa,hd n hxa,hf.pos x]
  by_cases hxb : b ≤ x
  · constructor <;> linarith [abs_lt.mp hr,hf.mono hxb,hd n hxb]
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (show x ∈ Set.Icc a b by constructor <;> linarith))
  obtain ⟨his,hix⟩ := Set.mem_iUnion.mp hi
  obtain ⟨hu',hv'⟩ := hix
  obtain ⟨h₃,h₄⟩ := hn i his
  constructor <;> linarith [abs_lt.mp h₃,abs_lt.mp h₄,hv i,hf.mono hu'.le,hf.mono hv'.le,
    hd n hu'.le,hd n hv'.le]

variable {A B C E : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
  [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
  [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
  [∀ n, Fintype (E n)] [∀ n, Nonempty (E n)]

def converges (X : ∀ n, A n → ℝ) (F : ℝ → ℝ) := Conv (fun n => distFn (X n)) F

variable {X : ∀ n, A n → ℝ} {Y : ∀ n, B n → ℝ} {Z : ∀ n, C n → ℝ} {T : ∀ n, E n → ℝ}

lemma uniform_dist (hf : Regular F) (hx : converges X F) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ t, |distFn (X n) t - F t| ≤ e :=
  cdf_uniform hf hx (fun _ => dist_mono _) (fun _ => dist01 _) he

lemma dist_common (hf : Regular F) (hx : converges X F) (hz : converges Z F) {e : ℝ}
    (he : 0 < e) : ∀ᶠ i in atTop, ∀ j ≥ i, ∀ n ≥ i, ∀ t,
      |distFn (X j) t - distFn (Z n) t| ≤ e := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((uniform_dist hf hx (half_pos he)).and
    (uniform_dist hf hz (half_pos he)))
  filter_upwards [eventually_ge_atTop k] with i hi j hj n hn t
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ((hk j (hi.trans hj)).1 t),abs_le.mp ((hk n (hi.trans hn)).2 t)]

lemma sum_common (hf : Regular F) (hg : Regular G) (hx : converges X F) (hy : converges Y G)
    (hz : converges Z F) (ht : converges T G) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in atTop, ∀ j ≥ i, ∀ n ≥ i, ∀ t,
      |distFn (sPlus (X j) (Y j)) t - distFn (sPlus (Z n) (T n)) t| ≤ e := by
  filter_upwards [dist_common hf hx hz (half_pos he),dist_common hg hy ht (half_pos he)]
    with i h₁ h₂ j hj n hn t
  have h₃ := dist_contract (X j) (Z n) (Y j) (h₁ j hj n hn) t
  have h₄ := dist_contract (Y j) (T n) (Z n) (h₂ j hj n hn) t
  rw [sum_swap (Y j),sum_swap (T n)] at h₄
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₃,abs_le.mp h₄]

lemma sum_uniform (hf : Regular F) (hg : Regular G) (hx : converges X F) (hy : converges Y G) :
    ∃ H, TendstoUniformly (fun n => distFn (sPlus (X n) (Y n))) H atTop := by
  let D := fun n => distFn (sPlus (X n) (Y n))
  have hc (t : ℝ) : CauchySeq (fun n => D n t) := by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨i,hi⟩ := (sum_common hf hg hx hy hx hy (half_pos he)).exists
    exact ⟨i,fun j hj n hn => by
      rw [Real.dist_eq]
      exact (hi j hj n hn t).trans_lt (half_lt_self he)⟩
  choose H hh using fun t => cauchySeq_tendsto_of_complete (hc t)
  refine ⟨H,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro e he
  filter_upwards [sum_common hf hg hx hy hx hy (half_pos he)] with i hi t
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact le_of_tendsto ((tendsto_const_nhds.sub (hh t)).abs)
    ((eventually_ge_atTop i).mono fun n hn => hi i le_rfl n hn t)

variable {H : ℝ → ℝ}

lemma dist_cont (hf : Regular F) (hx : converges X F)
    (h : TendstoUniformly (fun n => distFn (sPlus (X n) (Y n))) H atTop) : Continuous H := by
  let f (n : ℕ) (t : ℝ) := 𝔼 b, F (t-Y n b)
  have hu : TendstoUniformly f H atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun e he => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp h (e/2) (half_pos he),
      uniform_dist hf hx (half_pos he)] with n hn hn' t
    have h1 := hn t
    have h2 : |distFn (sPlus (X n) (Y n)) t - f n t| ≤ e/2 := by
      dsimp only [f]
      rw [dist_sum,← Finset.expect_sub_distrib]
      exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty fun _ _ => hn' _)
    rw [Real.dist_eq] at h1 ⊢
    rw [abs_lt]
    constructor <;> linarith [abs_lt.mp h1,abs_le.mp h2]
  apply hu.continuous
  apply Eventually.frequently
  apply Eventually.of_forall
  intro n
  dsimp only [f]
  simp only [Fintype.expect_eq_sum_div_card]
  have := hf.cont
  fun_prop

lemma dist_regular (hf : Regular F) (hg : Regular G) (hx : converges X F) (hy : converges Y G)
    (h : TendstoUniformly (fun n => distFn (sPlus (X n) (Y n))) H atTop) : Regular H := by
  have h0 (t : ℝ) : 0 ≤ H t := ge_of_tendsto (h.tendsto_at t)
    (Eventually.of_forall fun _ => (dist01 ..).1)
  have h1 (t : ℝ) : H t ≤ 1 := le_of_tendsto (h.tendsto_at t)
    (Eventually.of_forall fun _ => (dist01 ..).2)
  have h2 (t : ℝ) : F (t/2) * G (t/2) ≤ H t := by
    have hh := le_of_tendsto_of_tendsto' ((hx (t/2)).mul (hy (t/2))) (h.tendsto_at (t/2+t/2))
      (fun n => (dist_pair (X n) (Y n) (t/2) (t/2)).1)
    simpa using hh
  have h3 (t : ℝ) : H t ≤ F (t/2) + G (t/2) := by
    have hh := le_of_tendsto_of_tendsto' (h.tendsto_at (t/2+t/2)) ((hx (t/2)).add (hy (t/2)))
      (fun n => (dist_pair (X n) (Y n) (t/2) (t/2)).2)
    simpa using hh
  refine ⟨fun a b hab => le_of_tendsto_of_tendsto' (h.tendsto_at a) (h.tendsto_at b)
    (fun n => dist_mono _ hab), dist_cont hf hx h, ?_, ?_,
    fun t => (mul_pos (hf.pos _) (hg.pos _)).trans_le (h2 t)⟩
  · have ht : Tendsto (fun t : ℝ => t/2) atBot atBot := tendsto_id.atBot_div_const (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h0 h3
    simpa [Function.comp_def] using (hf.left.comp ht).add (hg.left.comp ht)
  · have ht : Tendsto (fun t : ℝ => t/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds h2 h1
    simpa [Function.comp_def] using (hf.right.comp ht).mul (hg.right.comp ht)

def SumsTo (F G H : ℝ → ℝ) : Prop :=
  ∀ {A B : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
    {X : ∀ n, A n → ℝ} {Y : ∀ n, B n → ℝ}, converges X F → converges Y G →
      converges (fun n => sPlus (X n) (Y n)) H

lemma sum_law (hf : Regular F) (hg : Regular G) (hx : converges X F) (hy : converges Y G) :
    ∃ H, Regular H ∧ SumsTo F G H := by
  obtain ⟨H,h⟩ := sum_uniform hf hg hx hy
  refine ⟨H,dist_regular hf hg hx hy h,?_⟩
  intro C E _ _ _ _ Z T hz ht t
  refine (h.tendsto_at t).congr_dist (Metric.tendsto_nhds.mpr ?_)
  intro e he
  filter_upwards [sum_common hf hg hx hy hz ht (half_pos he)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Real.dist_eq]
  exact (hn n le_rfl n le_rfl t).trans_lt (half_lt_self he)

lemma dist_move (hf : Regular F) (hx : converges X F) {t : ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 t)) : Tendsto (fun n => distFn (X n) (u n)) atTop (𝓝 (F t)) := by
  apply ((hf.cont.tendsto t).comp hu).congr_dist
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  filter_upwards [uniform_dist hf hx (half_pos he)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
  exact (hn (u n)).trans_lt (half_lt_self he)

lemma dist_shrink (hf : Regular F) (hx : converges X F) (hg : Regular G) (hy : converges Y G)
    {u v : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < v n) :
    Tendsto (fun n => distFn (sPlus (X n) (fun y => v n * Y n y)) (u n))
      atTop (𝓝 (F a)) := by
  have ha (b : ℝ) : Tendsto (fun n => u n - v n * b) atTop (𝓝 a) := by
    simpa using hu.sub (hv.mul_const b)
  have hb (b : ℝ) : ∀ᶠ n in atTop,
      distFn (X n) (u n-v n*b) * distFn (Y n) b ≤
        distFn (sPlus (X n) (fun y => v n * Y n y)) (u n) ∧
      distFn (sPlus (X n) (fun y => v n * Y n y)) (u n) ≤
        distFn (X n) (u n-v n*b) + distFn (Y n) b := by
    filter_upwards [hp] with n hn
    have hh := dist_pair (X n) (fun y => v n * Y n y) (u n-v n*b) (v n*b)
    rw [sub_add_cancel] at hh
    simpa only [distFn,mul_le_mul_iff_right₀ hn] using hh
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨b,hb'⟩ := ((show Tendsto (fun b => F a * G b) atTop (𝓝 (F a)) by
      simpa using hg.right.const_mul (F a)).eventually (lt_mem_nhds hc)).exists
    filter_upwards [hb b, ((dist_move hf hx (ha b)).mul (hy b)).eventually
      (lt_mem_nhds hb')] with n h h'
    exact h'.trans_le h.1
  · intro c hc
    obtain ⟨b,hb'⟩ := ((show Tendsto (fun b => F a + G b) atBot (𝓝 (F a)) by
      simpa using hg.left.const_add (F a)).eventually (gt_mem_nhds hc)).exists
    filter_upwards [hb b, ((dist_move hf hx (ha b)).add (hy b)).eventually
      (gt_mem_nhds hb')] with n h h'
    exact h.2.trans_lt h'

/- Edge is the one-run input. Its argument is a sample-size offset on
scale b to the power four thirds for an increasing length target b. -/

def root (n : ℕ) := max 1 n.sqrt
def unit (b : ℕ) := (b:ℝ) ^ ((1:ℝ)/3)
def span (b : ℕ) := (unit b)^4
def lengthScale (b : ℕ) := (unit b)^2
def mid (b : ℕ) := (b:ℝ)^2 / 4
def cut (b : ℕ) (t : ℝ) := ⌊mid b + t * span b⌋₊

def Edge (F : ℝ → ℝ) : Prop :=
  Regular F ∧ ∀ t, Tendsto (fun b => tail (cut b t) b b) atTop (𝓝 (F t))

lemma unit_cube (b : ℕ) : (unit b)^3 = (b:ℝ) := by
  rw [unit,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ b)]
  norm_num

lemma unit_pos {b : ℕ} (hb : 0 < b) : 0 < unit b := by unfold unit; positivity
lemma span_pos {b : ℕ} (hb : 0 < b) : 0 < span b := pow_pos (unit_pos hb) _
lemma length_pos {b : ℕ} (hb : 0 < b) : 0 < lengthScale b := pow_pos (unit_pos hb) _

lemma root_pos (n : ℕ) : 0 < root n := by unfold root; omega

lemma root_top : Tendsto root atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b*b)] with n hn
  exact le_trans (Nat.le_sqrt.mpr hn) (le_max_right ..)

lemma unit_top : Tendsto unit atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

lemma root_sq (n : ℕ) (hn : 1 ≤ n) :
    (root n:ℝ)^2 ≤ n ∧ (n:ℝ) < (root n + 1:ℝ)^2 := by
  have hr : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa)
  unfold root
  rw [max_eq_right hr]
  constructor
  · exact_mod_cast (show n.sqrt^2 ≤ n by rw [sq]; exact Nat.sqrt_le _)
  · exact_mod_cast (show n < (n.sqrt+1)^2 by rw [sq]; exact Nat.lt_succ_sqrt _)

lemma cut_bounds (t : ℝ) :
    ∀ᶠ b : ℕ in atTop, 0 ≤ mid b + t * span b ∧ mid b + t * span b ≤ (b:ℝ)^2 / 2 := by
  filter_upwards [unit_top.eventually (eventually_ge_atTop (4*|t|+1))] with b hb
  have h : 4*|t| ≤ unit b ^ 2 := by nlinarith [abs_nonneg t]
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ unit b ^ 4)
  have e : (b:ℝ)^2 = unit b ^ 2 * unit b ^ 4 := by
    rw [← unit_cube b]; ring
  unfold mid span
  rw [e]
  constructor <;> nlinarith only [h',mul_le_mul_of_nonneg_right (le_abs_self t)
    (by positivity : 0 ≤ unit b ^ 4),mul_le_mul_of_nonneg_right (neg_le_abs t)
      (by positivity : 0 ≤ unit b ^ 4)]

abbrev Sample (n : ℕ) := Fin n → Dice (n^3)
def hand (n s b : ℕ) : Sample n → ℕ := timer n roll (root n) s b
def tick (n s b : ℕ) (x : Sample n) := ((hand n s b x:ℝ) - mid b) / span b

lemma no_ties_err : Tendsto (fun n : ℕ => (n:ℝ)^2 / ((n:ℝ)^3 + 1)) atTop (𝓝 0) := by
  have h := err_zero 0
  simpa [err] using h.div_const 2

lemma tick_limit {b s : ℕ → ℕ} (he : Edge F) (ht : Tendsto b atTop atTop)
    (hb : ∀ᶠ n in atTop, b n ≤ root n + 1)
    (hs : ∀ n, s n % (2*root n) = 0 ∨ s n % (2*root n) = root n) :
    converges (fun n => tick n (s n) (b n)) F := by
  have : NeZero (sides 0) := ⟨by have := many 0; omega⟩
  intro t
  apply ((he.2 t).comp ht).congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds no_ties_err
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hb,ht.eventually (cut_bounds t),ht.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1,root_top.eventually (eventually_ge_atTop 3)] with n hbn hcut hpos hn hm
  have hc : cut (b n) t ≤ n := by
    have h : (3:ℝ) ≤ root n := by exact_mod_cast hm
    have h' : (b n:ℝ) ≤ root n + (1:ℝ) := by exact_mod_cast hbn
    have h'' : (cut (b n) t : ℝ) ≤ n := by
      refine (Nat.floor_le hcut.1).trans (hcut.2.trans ?_)
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2,(root_sq n hn).1]
    exact_mod_cast h''
  have hv (x : Sample n) : tick n (s n) (b n) x ≤ t ↔ hand n (s n) (b n) x ≤ cut (b n) t := by
    rw [tick,div_le_iff₀ (span_pos hpos),sub_le_iff_le_add',cut,Nat.le_floor_iff hcut.1]
  rw [Real.dist_eq]
  simp only [Function.comp_apply,distFn,hv,hand]
  rw [time_dist (root_pos n) (hs n) hpos hbn hc]
  refine (roll_transfer hpos _ _ _).trans ?_
  rw [Nat.cast_pow n 3]
  gcongr

/- Four independent clocks with targets m or m+1 have a common sum
limit after centering. On the right a shorter fifth clock contributes
only its deterministic centering. On the left a shorter fourth clock
saves more time than the scale of the fluctuations. -/

def wide (b : ℕ → ℕ) := ∀ᶠ n in atTop, root n ≤ b n ∧ b n ≤ root n + 1

lemma wide_top {b : ℕ → ℕ} (h : wide b) : Tendsto b atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [h,root_top.eventually (eventually_ge_atTop a)] with n hn hn'
  exact hn'.trans hn.1

def twoH (n b : ℕ) := sPlus (tick n (root n+root n) b) (tick n (root n+root n+root n) b)
def threeH (n b : ℕ) := sPlus (tick n (root n) b) (twoH n b)
def fourH (n b : ℕ) := sPlus (tick n 0 b) (threeH n b)

lemma tick0 (he : Edge F) {b : ℕ → ℕ} (hb : wide b) :
    converges (fun n => tick n 0 (b n)) F :=
  tick_limit he (wide_top hb) (hb.mono fun _ h => h.2) (fun _ => Or.inl (Nat.zero_mod _))

lemma tick1 (he : Edge F) {b : ℕ → ℕ} (hb : wide b) :
    converges (fun n => tick n (root n) (b n)) F :=
  tick_limit he (wide_top hb) (hb.mono fun _ h => h.2)
    (fun n => Or.inr (Nat.mod_eq_of_lt (by have := root_pos n; omega)))

lemma tick2 (he : Edge F) {b : ℕ → ℕ} (hb : wide b) :
    converges (fun n => tick n (root n+root n) (b n)) F :=
  tick_limit he (wide_top hb) (hb.mono fun _ h => h.2)
    (fun n => Or.inl (by rw [← two_mul,Nat.mod_self]))

lemma tick3 (he : Edge F) {b : ℕ → ℕ} (ht : Tendsto b atTop atTop)
    (hb : ∀ᶠ n in atTop, b n ≤ root n + 1) :
    converges (fun n => tick n (root n+root n+root n) (b n)) F :=
  tick_limit he ht hb (fun n => Or.inr (by
    rw [← two_mul,Nat.add_mod_left,Nat.mod_eq_of_lt (by have := root_pos n; omega)]))

lemma tick4 (he : Edge F) {b : ℕ → ℕ} (ht : Tendsto b atTop atTop)
    (hb : ∀ᶠ n in atTop, b n ≤ root n + 1) :
    converges (fun n => tick n (root n+root n+root n+root n) (b n)) F :=
  tick_limit he ht hb (fun n => Or.inl (by
    rw [add_assoc (root n + root n), ← two_mul (root n), Nat.add_mod_left,Nat.mod_self]))

lemma four_limit (he : Edge F) :
    ∃ H, Regular H ∧ ∀ b : ℕ → ℕ, wide b → converges (fun n => fourH n (b n)) H := by
  have : NeZero (sides 0) := ⟨by have := many 0; omega⟩
  have hw : wide root := Eventually.of_forall fun _ => ⟨le_rfl,Nat.le_succ _⟩
  obtain ⟨G,hg,hg'⟩ := sum_law he.1 he.1 (tick0 he hw) (tick0 he hw)
  have h₂ (b : ℕ → ℕ) (hb : wide b) : converges (fun n => twoH n (b n)) G :=
    hg' (tick2 he hb) (tick3 he (wide_top hb) (hb.mono fun _ h => h.2))
  obtain ⟨J,hj,hj'⟩ := sum_law he.1 hg (tick0 he hw) (h₂ root hw)
  have h₃ (b : ℕ → ℕ) (hb : wide b) : converges (fun n => threeH n (b n)) J :=
    hj' (tick1 he hb) (h₂ b hb)
  obtain ⟨H,hh,hh'⟩ := sum_law he.1 hj (tick0 he hw) (h₃ root hw)
  exact ⟨H,hh,fun b hb => hh' (tick0 he hb) (h₃ b hb)⟩

lemma len_top : Tendsto (fun n => lengthScale (root n)) atTop atTop := by
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (unit_top.comp root_top)

lemma len_slow : Tendsto (fun n => lengthScale (root n)/(root n:ℝ)) atTop (𝓝 0) := by
  refine (unit_top.comp root_top).inv_tendsto_atTop.congr' (Eventually.of_forall ?_)
  intro n
  change (unit (root n))⁻¹ = lengthScale (root n) / (root n:ℝ)
  unfold lengthScale
  rw [← unit_cube (root n)]
  have := unit_pos (root_pos n)
  field_simp

lemma span_ratio {x y : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun n => (x n:ℝ) / y n) atTop (𝓝 a)) :
    Tendsto (fun n => span (x n) / span (y n)) atTop (𝓝 ((a ^ ((1:ℝ)/3))^4)) := by
  have h' := (h.rpow_const (p := (1:ℝ)/3) (Or.inr (by norm_num))).pow 4
  refine h'.congr' (Eventually.of_forall ?_)
  intro n
  simp only [span,unit,Real.div_rpow (by positivity : 0 ≤ (x n:ℝ))
    (by positivity : 0 ≤ (y n:ℝ)),div_pow]

lemma wide_ratio {b : ℕ → ℕ} (hb : wide b) :
    Tendsto (fun n => (b n:ℝ) / root n) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp root_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => 1 + (root n:ℝ)⁻¹) atTop (𝓝 1) by
      simpa using! h.inv_tendsto_atTop.const_add 1) ?_ ?_
  · filter_upwards [hb] with n hn
    rw [le_div_iff₀ (by exact_mod_cast root_pos n : (0:ℝ) < root n),one_mul]
    exact_mod_cast hn.1
  · filter_upwards [hb] with n hn
    have hp : (0:ℝ) < root n := by exact_mod_cast root_pos n
    have h' : (b n:ℝ) ≤ root n + (1:ℝ) := by exact_mod_cast hn.2
    field_simp
    linarith

lemma small_shift {b : ℕ → ℕ} (hb : wide b) :
    Tendsto (fun n : ℕ => ((n:ℝ) - (b n:ℝ)^2) / span (root n)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun n => 3 / unit (root n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (unit_top.comp root_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hb,eventually_ge_atTop 1] with n hn hn'
  obtain ⟨h₁,h₂⟩ := root_sq n hn'
  have h₃ : (root n:ℝ) ≤ b n := by exact_mod_cast hn.1
  have h₄ : (b n:ℝ) ≤ root n + (1:ℝ) := by exact_mod_cast hn.2
  have h₅ : (1:ℝ) ≤ root n := by exact_mod_cast root_pos n
  have hp := unit_pos (root_pos n)
  rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos (span_pos (root_pos _))]
  have h₆ : |(n:ℝ) - (b n:ℝ)^2| ≤ 3 * root n := by
    rw [abs_le]
    constructor <;> nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ 2,
      pow_le_pow_left₀ (Nat.cast_nonneg _) h₄ 2]
  refine (div_le_div_of_nonneg_right h₆ (span_pos (root_pos n)).le).trans ?_
  rw [← unit_cube (root n),span]
  exact le_of_eq (by field_simp)

def rem (t : ℝ) (n : ℕ) := ⌊t * lengthScale (root n)⌋₊ + 1

lemma rem_pos (t : ℝ) (n : ℕ) : 0 < rem t n := Nat.succ_pos _

lemma rem_top {t : ℝ} (ht : 0 < t) : Tendsto (rem t) atTop atTop := by
  exact tendsto_atTop_mono (fun _ => Nat.le_succ _)
    (tendsto_nat_floor_atTop.comp (len_top.const_mul_atTop ht))

lemma rem_ratio {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => (rem t n:ℝ) / lengthScale (root n)) atTop (𝓝 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => t + (lengthScale (root n))⁻¹) atTop (𝓝 t) by
      simpa using! len_top.inv_tendsto_atTop.const_add t) ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    rw [le_div_iff₀ (length_pos (root_pos n))]
    simpa [rem] using (Nat.lt_floor_add_one (t * lengthScale (root n))).le
  · refine Eventually.of_forall fun n => ?_
    have hp := length_pos (root_pos n)
    have h := Nat.floor_le (mul_pos ht hp).le
    unfold rem
    push_cast
    field_simp
    linarith

lemma rem_slow {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => (rem t n:ℝ) / root n) atTop (𝓝 0) := by
  have h := (rem_ratio ht).mul len_slow
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by
    dsimp only
    have hl := length_pos (root_pos n)
    have : (0:ℝ) < root n := by exact_mod_cast root_pos n
    field_simp)

lemma rem_small {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop, 2 * rem t n ≤ root n := by
  filter_upwards [(rem_slow ht).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn
  have hp : (0:ℝ) < root n := by exact_mod_cast root_pos n
  rw [div_lt_iff₀ hp] at hn
  exact_mod_cast (show (2:ℝ) * rem t n ≤ root n by linarith)

lemma rem_span {t : ℝ} (ht : 0 < t) {b : ℕ → ℕ} (hb : wide b) :
    Tendsto (fun n => span (rem t n) / span (b n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (rem t n:ℝ) / b n) atTop (𝓝 0) := by
    have hu := (rem_slow ht).div (wide_ratio hb) one_ne_zero
    rw [zero_div] at hu
    exact hu.congr' (Eventually.of_forall fun n => by
      simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ (by exact_mod_cast (root_pos n).ne' : (root n:ℝ) ≠ 0)])
  simpa [Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] using span_ratio h

def lastCut (n b r : ℕ) := ((n:ℝ) - (b:ℝ)^2 - mid r) / span b

lemma lastCut_lim {t : ℝ} (ht : 0 < t) {b : ℕ → ℕ} (hb : wide b) :
    Tendsto (fun n => lastCut n (b n) (rem t n)) atTop (𝓝 (-(t^2/4))) := by
  have hd : Tendsto (fun n => span (b n) / span (root n)) atTop (𝓝 1) := by
    simpa using span_ratio (wide_ratio hb)
  have h := ((small_shift hb).sub (((rem_ratio ht).pow 2).div_const 4)).div hd one_ne_zero
  rw [zero_sub,div_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have := unit_pos (root_pos n)
  simp only [Pi.div_apply]
  unfold lengthScale lastCut mid span
  rw [div_pow]
  field_simp

def runProb (n b q r : ℕ) :=
  av n (fun x : List (Dice (n^3)) => bit (runs (root n) r b 0 q (x.map roll)))

def slot (n : ℕ) := root n + root n + root n + root n

lemma right_event (n b r : ℕ) (hb : 0 < b) (hr : 0 < r) :
    runProb n b 4 r =
      distFn (sPlus (fourH n b) (fun y => (span r / span b) * tick n (slot n) r y))
        (lastCut n b r) := by
  have : NeZero (sides 0) := ⟨by have := many 0; omega⟩
  rw [runProb,five_fit n _ _ _ _ hr hb]
  apply Finset.expect_congr rfl
  rintro ⟨⟨x,y,z,w⟩,v⟩ _
  let A := hand n 0 b x
  let B := hand n (root n) b y
  let C := hand n (root n+root n) b z
  let D := hand n (root n+root n+root n) b w
  let E := hand n (slot n) r v
  change bit (A+(B+(C+D))+E ≤ n) = bit (((A:ℝ)-mid b)/span b +
    (((B:ℝ)-mid b)/span b + (((C:ℝ)-mid b)/span b + ((D:ℝ)-mid b)/span b)) +
      span r / span b * (((E:ℝ)-mid r)/span r) ≤ lastCut n b r)
  have h₁ := span_pos hb
  have h₂ := span_pos hr
  rw [show span r / span b * (((E:ℝ)-mid r)/span r) = ((E:ℝ)-mid r)/span b by field_simp]
  rw [← add_div,← add_div,← add_div,← add_div,lastCut,div_le_div_iff_of_pos_right h₁]
  congr 1
  apply propext
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  unfold mid
  constructor <;> intro h <;> linarith

lemma right_lim {b : ℕ → ℕ} (he : Edge F) (hh : Regular H)
    (hb : wide b) (h : converges (fun n => fourH n (b n)) H) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => runProb n (b n) 4 (rem t n)) atTop (𝓝 (H (-(t^2/4)))) := by
  have : NeZero (sides 0) := ⟨by have := many 0; omega⟩
  have hs : ∀ᶠ n in atTop, rem t n ≤ root n+1 := (rem_small ht).mono fun _ h => by omega
  have hr := tick4 he (rem_top ht) hs
  have hp : ∀ᶠ n in atTop, 0 < span (rem t n) / span (b n) := by
    filter_upwards [(wide_top hb).eventually (eventually_gt_atTop 0)] with n hn
    exact div_pos (span_pos (rem_pos ..)) (span_pos hn)
  apply (dist_shrink hh h he.1 hr (lastCut_lim ht hb) (rem_span ht hb) hp).congr'
  filter_upwards [(wide_top hb).eventually (eventually_gt_atTop 0)] with n hn
  exact (right_event n (b n) (rem t n) hn (rem_pos t n)).symm

def iidTail (n k : ℕ) :=
  av n (fun x : List (Dice (n^3)) => bit (k ≤ size (root n) (x.map roll)))

lemma run_cmp (n q r : ℕ) (hr : 0 < r) :
    runProb n (root n + 1) q r ≤ iidTail n (q*root n+r) ∧
    iidTail n (q*root n+r) ≤ runProb n (root n) q r :=
  ⟨av_le fun _ _ => bit_le (sandwich (root_pos n) q r hr _).1,
    av_le fun _ _ => bit_le (sandwich (root_pos n) q r hr _).2⟩

lemma iid_limit {k : ℕ → ℕ} {t : ℝ} (h : Tendsto (fun n => iidTail n (k n)) atTop (𝓝 t)) :
    Tendsto (fun n => tail n (root n) (k n)) atTop (𝓝 t) := by
  apply h.congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds no_ties_err
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  refine Eventually.of_forall fun n => ?_
  rw [dist_comm,Real.dist_eq]
  have h' := roll_transfer (root_pos n) n (n^3) (k n)
  rw [Nat.cast_pow n 3] at h'
  exact h'

lemma right_tail (he : Edge F) (hh : Regular H)
    (h : ∀ b, wide b → converges (fun n => fourH n (b n)) H)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => tail n (root n) (4*root n+rem t n)) atTop (𝓝 (H (-(t^2/4)))) := by
  have hw : wide root := Eventually.of_forall fun _ => ⟨le_rfl,Nat.le_succ _⟩
  have hw' : wide (fun n => root n + 1) := Eventually.of_forall fun _ => ⟨Nat.le_succ _,le_rfl⟩
  exact iid_limit (k := fun n => 4*root n+rem t n)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le
      (right_lim he hh hw' (h _ hw') ht) (right_lim he hh hw (h _ hw) ht)
      (fun n => (run_cmp n 4 _ (rem_pos t n)).1) (fun n => (run_cmp n 4 _ (rem_pos t n)).2))

def trim (t : ℝ) (n : ℕ) := root n + 2 - rem t n

lemma trim_top {t : ℝ} (ht : 0 < t) : Tendsto (trim t) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [rem_small ht,root_top.eventually (eventually_ge_atTop (2*a))] with n h₁ h₂
  unfold trim
  omega

lemma trim_le (t : ℝ) (n : ℕ) : trim t n ≤ root n + 1 := by
  unfold trim
  have := rem_pos t n
  omega

lemma trim_room {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, 3 * (mid (root n+1) + a * span (root n+1)) +
      (mid (trim t n) + a * span (trim t n)) ≤ n := by
  have hw : wide (fun n => root n + 1) := Eventually.of_forall fun _ => ⟨Nat.le_succ _,le_rfl⟩
  have hd : Tendsto (fun n => span (root n+1) / span (root n)) atTop (𝓝 1) := by
    simpa using span_ratio (wide_ratio hw)
  filter_upwards [hd.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),rem_small ht,
    len_top.eventually (eventually_ge_atTop (2/t)), (unit_top.comp root_top).eventually
      (eventually_ge_atTop ((8*a+3)*8/t)),eventually_ge_atTop 1] with n hn hts hl hu hn'
  let m := root n
  let d := unit m
  have hm : (1:ℝ) ≤ m := by exact_mod_cast root_pos n
  have h0 := (root_sq n hn').1
  have hs : span (m+1) ≤ 2*d^4 := (div_lt_iff₀ (span_pos (root_pos n))).mp hn |>.le
  have hs' : span (trim t n) ≤ span (m+1) := by
    unfold span unit
    exact pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (trim_le t n)) (by norm_num)) _
  have he : (m:ℝ)+1-(trim t n:ℝ) = (⌊t*lengthScale m⌋₊:ℝ) := by
    have hnat : m+1 = trim t n + ⌊t*lengthScale m⌋₊ := by
      unfold trim
      unfold rem at *
      unfold m
      omega
    have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) hnat
    push_cast at hc
    linarith
  have hl' : t/2*d^2 ≤ (m:ℝ)+1-trim t n := by
    rw [he]
    have h₁ := Nat.lt_floor_add_one (t * lengthScale m)
    have h₂ : 2 ≤ lengthScale m * t := (div_le_iff₀ ht).mp hl
    change t/2*lengthScale m ≤ _
    linarith
  have hg : (8*a+3)*8 ≤ d*t := (div_le_iff₀ ht).mp hu
  have hd1 : 1 ≤ d := by
    have h := unit_cube m
    have hp := unit_pos (root_pos n)
    by_contra! h'
    have hu' : d^3 < 1 := pow_lt_one₀ hp.le h' (by decide)
    exact hu'.not_ge (by unfold d; rw [h]; exact hm)
  have hlow : (8*a+3) * 4 * d^4 ≤ ((m:ℝ)+1)^2 - (trim t n:ℝ)^2 := calc
    _ ≤ (t/2*d^2)*d^3 := by linarith only [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ d^4)]
    _ = (t/2*d^2)*(m:ℝ) := by rw [show d^3=(m:ℝ) from unit_cube m]
    _ ≤ ((m:ℝ)+1-trim t n)*((m:ℝ)+1+trim t n) :=
      mul_le_mul hl' (by linarith [Nat.cast_nonneg (α := ℝ) (trim t n)]) (by positivity)
        ((by positivity : 0 ≤ t/2*d^2).trans hl')
    _ = _ := by ring
  have hbig : (m:ℝ) ≤ d^4 := (unit_cube m).symm.le.trans
    (by exact pow_le_pow_right₀ hd1 (by decide : 3 ≤ 4))
  change (m:ℝ)^2 ≤ n at h0
  change 3 * (mid (m+1) + a * span (m+1)) + _ ≤ _
  unfold mid
  push_cast
  linarith only [hm,hbig,h0,hlow,mul_le_mul_of_nonneg_left hs ha.le,
    mul_le_mul_of_nonneg_left (hs'.trans hs) ha.le]

lemma short_fit (n b r : ℕ) (hb : 0 < b) (hr : 0 < r) :
    runProb n b 3 r = 𝔼 p, bit (both (hand n 0 b) (both (hand n (root n) b)
        (both (hand n (root n+root n) b) (hand n (root n+root n+root n) r))) p ≤ n) := by
  have : NeZero (sides 0) := ⟨by have := many 0; omega⟩
  let m := root n
  have h₀ := fits_zero n (@roll (n^3)) m (m+m+m) b r
  have h₁ := extend_fit (s := m+m) hr hb h₀ (time_pos _ _ _ _ _ hr)
  have h₂ := extend_fit (s := m) hr hb h₁ (both_pos (time_pos _ _ _ _ _ hb))
  have h₃ := extend_fit (s := 0) hr hb (by simpa using! h₂ :
      fits n (@roll (n^3)) m r b (0+m) 2 (both (hand n m b)
        (both (hand n (m+m) b) (hand n (m+m+m) r)))) (both_pos (time_pos _ _ _ _ _ hb))
  exact h₃ n le_rfl

lemma short_good (n s b : ℕ) (hb : 0 < b) (a : ℝ) (x : Sample n) (h : tick n s b x ≤ a) :
    (hand n s b x:ℝ) ≤ mid b + a * span b := by
  rwa [tick,div_le_iff₀ (span_pos hb),sub_le_iff_le_add'] at h

lemma short_le (n b r : ℕ) (hb : 0 < b) (hr : 0 < r) (a : ℝ)
    (ha : 3 * (mid b + a * span b) + (mid r + a * span r) ≤ n) :
    distFn (tick n 0 b) a * (distFn (tick n (root n) b) a *
      (distFn (tick n (root n+root n) b) a * distFn (tick n (root n+root n+root n) r) a))
    ≤ runProb n b 3 r := by
  rw [short_fit n b r hb hr]
  simp only [distFn,prod_av]
  rw [Finset.expect_mul]
  apply Finset.expect_le_expect
  intro x _
  rw [Finset.expect_mul,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro y _
  rw [Finset.expect_mul,Finset.mul_expect,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro z _
  rw [Finset.mul_expect,Finset.mul_expect,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro w _
  rw [← bit_and,← bit_and,← bit_and]
  apply bit_le
  rintro ⟨hx,hy,hz,hw⟩
  simp only [both]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  linarith only [ha,short_good _ _ _ hb _ _ hx,short_good _ _ _ hb _ _ hy,
    short_good _ _ _ hb _ _ hz,short_good _ _ _ hr _ _ hw]

lemma left_tail (he : Edge F) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => tail n (root n) (3*root n+trim t n)) atTop (𝓝 1) := by
  have hw : wide (fun n => root n+1) := Eventually.of_forall fun _ => ⟨Nat.le_succ _,le_rfl⟩
  have h₀ := tick0 he hw
  have h₁ := tick1 he hw
  have h₂ := tick2 he hw
  have h₃ := tick3 he (trim_top ht) (Eventually.of_forall (trim_le t))
  apply iid_limit (k := fun n => 3*root n+trim t n)
  rw [tendsto_order]
  constructor
  · intro c hc
    have hlim : Tendsto (fun a => F a * (F a * (F a * F a))) atTop (𝓝 1) := by
      simpa using he.1.right.mul (he.1.right.mul (he.1.right.mul he.1.right))
    obtain ⟨a,hc',ha⟩ := ((hlim.eventually (lt_mem_nhds hc)).and (eventually_gt_atTop 0)).exists
    have h4 := (h₀ a).mul ((h₁ a).mul ((h₂ a).mul (h₃ a)))
    filter_upwards [h4.eventually (lt_mem_nhds hc'),trim_room ht ha,
      (trim_top ht).eventually (eventually_gt_atTop 0)] with n hn hn' hp
    exact hn.trans_le ((short_le n _ _ (Nat.succ_pos _) hp a hn').trans (run_cmp n 3 _ hp).1)
  · intro c hc
    have : NeZero (sides 0) := ⟨by have := many 0; omega⟩
    exact Eventually.of_forall fun n => lt_of_le_of_lt (av_upper fun _ _ => (bit01 _).2) hc

/- The limit is supported on the nonnegative half line. The value at
zero is determined by right continuity. -/

def mixture (H : ℝ → ℝ) (t : ℝ) := if t < 0 then 0 else 1-H (-(t^2/4))

lemma mix_top (hh : Regular H) : Tendsto (mixture H) atTop (𝓝 1) := by
  have hu : Tendsto (fun t : ℝ => -(t^2/4)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num : (0:ℝ)<4))
  have h := (hh.left.comp hu).const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [mixture,ht.not_gt]

lemma mix_valid (hh : Regular H) : IsNondegenerateCDF (mixture H) := by
  have h1 (t : ℝ) : H t ≤ 1 := ge_of_tendsto hh.right
    ((eventually_ge_atTop t).mono fun _ h => hh.mono h)
  refine ⟨?_,?_,?_,mix_top hh,?_⟩
  · intro x y hxy
    unfold mixture
    split_ifs with hx hy hy
    · exact le_rfl
    · exact sub_nonneg.mpr (h1 _)
    · linarith
    · apply sub_le_sub_left
      exact hh.mono (by nlinarith)
  · intro x
    by_cases hx : x < 0
    · have hc : ContinuousAt (mixture H) x := by
        rw [ContinuousAt,show mixture H x = 0 by simp [mixture,hx]]
        apply tendsto_const_nhds.congr'
        filter_upwards [gt_mem_nhds hx] with y hy
        simp [mixture,hy]
      exact hc.continuousWithinAt
    · have h : Continuous (fun t : ℝ => 1 - H (-(t^2/4))) := by have := hh.cont; fun_prop
      refine h.continuousWithinAt.congr ?_ (by simp [mixture,hx])
      intro t ht
      have : x ≤ t := ht
      simp [mixture,show ¬t < 0 by linarith]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with t ht
    simp [mixture,ht]
  · obtain ⟨t,ht,ht'⟩ := (((mix_top hh).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))).and
        (eventually_ge_atTop 0)).exists
    refine ⟨t,ht,?_⟩
    rw [mixture,if_neg ht'.not_gt]
    exact sub_lt_self _ (hh.pos _)

def center (n : ℕ) := 4*(root n:ℝ)
def scale (n : ℕ) := lengthScale (root n)
def prob (n : ℕ) (t : ℝ) :=
  𝔼 w : Equiv.Perm (Fin n), bit (((longest w (root n):ℝ) - center n)/scale n ≤ t)

lemma actual (n : ℕ) (t : ℝ) : normalizedCDF root center scale n t = prob n t := by
  unfold normalizedCDF prob
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_perm,Fintype.card_fin]
  congr 1
  simp [bit]

lemma complement (n : ℕ) (k : ℕ) :
    (𝔼 w : Equiv.Perm (Fin n), bit (longest w (root n) < k)) = 1 - tail n (root n) k := by
  have he (w : Equiv.Perm (Fin n)) : bit (longest w (root n) < k) =
      1 - bit (k ≤ longest w (root n)) := by unfold bit; split_ifs <;> first | omega | norm_num
  simp_rw [he,Finset.expect_sub_distrib,Fintype.expect_const,tail]

lemma prob_right {t : ℝ} (ht : 0 < t) (n : ℕ) :
    prob n t = 1-tail n (root n) (4*root n+rem t n) := by
  rw [← complement]
  apply Finset.expect_congr rfl
  intro w _
  congr 1
  apply propext
  rw [scale,div_le_iff₀ (length_pos (root_pos _)),sub_le_iff_le_add,
    show center n = ((4*root n:ℕ):ℝ) by simp [center],
    ← Nat.le_floor_iff (by have := length_pos (root_pos n); positivity),
    Nat.floor_add_natCast (mul_pos ht (length_pos (root_pos n))).le,rem]
  omega

lemma prob_left {t : ℝ} (ht : t < 0) (n : ℕ) :
    prob n t ≤ 1-tail n (root n) (3*root n+trim (-t) n) := by
  rw [← complement]
  apply Finset.expect_le_expect
  intro w _
  apply bit_le
  intro h
  rw [scale,div_le_iff₀ (length_pos (root_pos n)),center] at h
  have h₁ := Nat.floor_le (mul_pos (neg_pos.mpr ht) (length_pos (root_pos n))).le
  have h₂ : longest w (root n) + ⌊-t * lengthScale (root n)⌋₊ ≤ 4 * root n := by
    exact_mod_cast (show (longest w (root n):ℝ) + (⌊-t * lengthScale (root n)⌋₊:ℝ) ≤
      4 * root n by linarith)
  unfold trim rem
  omega

lemma at_zero {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hm : ∀ n, Monotone (f n)) (hg : ContinuousAt g 0)
    (hc : ∀ t, t ≠ 0 → Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => f n 0) atTop (𝓝 (g 0)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨t,ht,ht'⟩ := ((hg.continuousWithinAt (s := Set.Iio (0:ℝ)) |>.eventually
      (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have h : t < 0 := ht'
    filter_upwards [(hc t h.ne).eventually (lt_mem_nhds ht)] with n hn
    exact hn.trans_le (hm n h.le)
  · intro a ha
    obtain ⟨t,ht,ht'⟩ := ((hg.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.eventually
      (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have h : 0 < t := ht'
    filter_upwards [(hc t h.ne').eventually (gt_mem_nhds ht)] with n hn
    exact (hm n h.le).trans_lt hn

theorem sqrt_given_edge (he : Edge F) : HasLimitingLaw (fun n => max 1 n.sqrt) := by
  obtain ⟨H,hh,h⟩ := four_limit he
  refine ⟨center,scale,mixture H,fun n => length_pos (root_pos n),mix_valid hh,?_⟩
  change ∀ t, ContinuousAt (mixture H) t → Tendsto (fun n => normalizedCDF root center scale n t)
    atTop (𝓝 (mixture H t))
  have hc : ∀ t, t ≠ 0 → Tendsto (fun n => prob n t) atTop (𝓝 (mixture H t)) := by
    intro t ht
    rcases lt_or_gt_of_ne ht with ht|ht
    · rw [mixture,if_pos ht]
      have hu := (left_tail he (neg_pos.mpr ht)).const_sub 1
      rw [sub_self] at hu
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu _ (prob_left ht)
      intro n
      exact Finset.expect_nonneg (fun _ _ => (bit01 _).1)
    · rw [mixture,if_neg ht.not_gt]
      simp_rw [prob_right ht]
      exact (right_tail he hh h ht).const_sub 1
  intro t ht
  simp_rw [actual]
  by_cases hz : t = 0
  · subst t
    apply at_zero _ ht hc
    intro n x y hxy
    exact Finset.expect_le_expect fun _ _ => bit_le fun h' => h'.trans hxy
  · exact hc t hz

/- 11. The one-run limit at fixed sample size

Match the height in the growth diagram to the comparison definition.
Monotonicity follows by extending iid words and sending the tie
probability to zero. -/

end
end Waves

namespace EdgeLaw
noncomputable section
open scoped Classical
open Waves

lemma reaches_top {n b : ℕ} (hb : 0 < b) (σ : Equiv.Perm (Fin n)) :
    b ≤ longest σ b ↔ (b:ℤ)-1 ≤ rightmost (grid (seqOf σ) n n) := by
  have he : Waves.size b (row (seqOf σ) n) = longest σ b := by
    apply size_perm hb _ (fun i => seqOf σ i.val)
    intro i j
    simp [seqOf]
  rw [← he,upward hb]
  obtain ⟨hu,l,hl,ht⟩ := heights (seq_inj σ) n n
  constructor
  · rintro ⟨p,hp,hc,rfl⟩
    have hx (a : ℕ) (ha : a ∈ p) : a < n := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hp.subset ha)
      simp [seqOf]
    have := hu p ⟨hp,hc.pairwise,hx⟩
    omega
  · intro h
    exact ⟨l.take b,(List.take_sublist ..).trans hl.1,
      (hl.2.1.sublist (List.take_sublist ..)).isChain,by rw [List.length_take]; omega⟩

lemma poisson_tail (x : ℝ) {b : ℕ} (hb : 0 < b) :
    HasSum (fun n => mass x n * Waves.tail n b b) (1-gap x (b-1)) := by
  refine HasSum.congr_fun ((law_const x 1).sub (gap_law x (b-1))) fun n => ?_
  rw [Waves.tail,Fintype.expect_eq_sum_div_card,Fintype.card_perm,Fintype.card_fin,avg]
  congr 2
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [reaches_top hb,← hits,noneAt,bit]
  split_ifs <;> first | omega | norm_num

lemma increasing_tail {b : ℕ} (hb : 0 < b) : Monotone (fun n => Waves.tail n b b) := by
  let f (n t : ℕ) := av n (fun x : List (Dice t) => bit (b ≤ Waves.size b (x.map roll)))
  have ht (n : ℕ) : Tendsto (f n) atTop (𝓝 (Waves.tail n b b)) := by
    apply tendsto_const_nhds.congr_dist
    have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((n:ℝ)^2)
    rw [mul_zero] at he
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) he
    rw [Real.dist_eq,← mul_div_assoc,mul_one]
    exact roll_transfer hb n t b
  intro n m h
  refine le_of_tendsto_of_tendsto (ht n) (ht m) (Eventually.of_forall fun t => ?_)
  have : NeZero (sides 0) := ⟨by have := many 0; omega⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold f
  rw [av_append n r]
  apply av_le
  intro x _
  rw [← av_const (A := Dice t) r (bit _)]
  apply av_le
  intro y _
  rw [List.map_append]
  exact bit_le fun hh => hh.trans (size_mono _ (List.sublist_append_left ..))

lemma tail01 (n b : ℕ) : Waves.tail n b b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.expect_nonneg fun _ _ => (bit01 _).1,
    Finset.expect_le Finset.univ_nonempty fun _ _ => (bit01 _).2⟩

/- Choose the square root of the Poisson mean as b/2 + t times the
cube root of b. The time error is small compared with the offset scale,
and the corresponding site offset has a finite linear limit. -/

def base : ℝ := ((1:ℝ)/2)^((1:ℝ)/3)
def factor (b : ℕ) (t : ℝ) := ((1:ℝ)/2 + t / (unit b)^2)^((1:ℝ)/3)
def clock (b : ℕ) (t : ℝ) := (b:ℝ)/2 + t * unit b
def offset (t : ℝ) := -2*t/base
def F (t : ℝ) := 1 - gapLimit (offset t)
def mix (b : ℕ) (t : ℝ) := 1 - gap (clock b t) ((b:ℤ)-1)

lemma base_pos : 0 < base := by unfold base; positivity

lemma drift (t : ℝ) :
    Tendsto (fun b => (1:ℝ)/2 + t/(unit b)^2) atTop (𝓝 (1/2)) := by
  have h := ((tendsto_const_nhds (x := t)).div_atTop
    ((tendsto_pow_atTop two_ne_zero).comp unit_top)).const_add (1/2)
  simpa [Function.comp_def] using h

lemma factor_lim (t : ℝ) : Tendsto (fun b => factor b t) atTop (𝓝 base) :=
  (drift t).rpow_const (Or.inl (by norm_num))

lemma clock_cube (t : ℝ) : ∀ᶠ b in atTop, (unit b * factor b t)^3 = clock b t := by
  filter_upwards [(drift t).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop 0] with b ht hb
  have hu := unit_pos hb
  rw [mul_pow,factor,← Real.rpow_mul_natCast ht.le]
  norm_num
  rw [clock,← unit_cube b]
  field_simp

lemma mix_limit (t : ℝ) : Tendsto (fun b => mix b t) atTop (𝓝 (F t)) := by
  have hd : Tendsto (fun b => unit b * factor b t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (unit_top.atTop_mul_const (half_pos base_pos))
    filter_upwards [(factor_lim t).eventually (lt_mem_nhds (half_lt_self base_pos)),
      eventually_gt_atTop 0] with b h hb
    exact mul_le_mul_of_nonneg_left h.le (unit_pos hb).le
  have hi : Tendsto (fun b : ℕ => edgePos (unit b * factor b t) ((b:ℤ)-1))
      atTop (𝓝 (offset t)) := by
    have hh := ((tendsto_const_nhds (x := -2*t)).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop unit_top)).div (factor_lim t) base_pos.ne'
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [clock_cube t,eventually_gt_atTop 0,
      (factor_lim t).eventually (lt_mem_nhds base_pos)] with b he hb hf
    rw [Pi.div_apply,edgePos,he,clock]
    push_cast
    have hu := unit_pos hb
    field_simp
    ring
  refine ((gap_limit hd hi).const_sub 1).congr' ?_
  filter_upwards [clock_cube t] with b he
  rw [he]; rfl

lemma clock_offset (t : ℝ) :
    Tendsto (fun b => ((clock b t)^2-mid b)/Waves.span b) atTop (𝓝 t) := by
  have h := ((tendsto_const_nhds (x := t^2)).div_atTop
    ((tendsto_pow_atTop two_ne_zero).comp unit_top)).const_add t
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hu := unit_pos hb
  rw [Function.comp_apply,clock,mid,Waves.span,← unit_cube b]
  field_simp
  ring

lemma cut_offset (t : ℝ) :
    Tendsto (fun b => ((cut b t:ℝ)-mid b)/Waves.span b) atTop (𝓝 t) := by
  have h := (tendsto_const_nhds (x := t)).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (show Tendsto Waves.span atTop atTop from (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp unit_top))
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    rw [cut,le_div_iff₀ (Waves.span_pos hb),sub_mul,div_mul_cancel₀ _ (Waves.span_pos hb).ne']
    linarith [Nat.lt_floor_add_one (mid b + t*Waves.span b)]
  · filter_upwards [cut_bounds t,eventually_gt_atTop 0] with b ht hb
    rw [cut,div_le_iff₀ (Waves.span_pos hb)]
    linarith [Nat.floor_le ht.1]

lemma clock_tight (t : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun b => (clock b t)^2 / (c * Waves.span b)^2) atTop (𝓝 0) := by
  have h := (((drift t).div_atTop unit_top).div_const c).pow 2
  rw [zero_div,zero_pow two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hu := unit_pos hb
  rw [clock,Waves.span,← unit_cube b,← div_pow]
  congr 1
  field_simp

/- Use neighboring time offsets on either side, then continuity. -/

lemma regular_F : Regular F := by
  have hoff : offset = fun t => -(2/base*t) := by
    ext t; unfold offset; ring
  have h : 0 < 2/base := div_pos zero_lt_two base_pos
  have hh : Tendsto offset atTop atBot := by
    rw [hoff]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h)
  have hl : Tendsto offset atBot atTop := by
    rw [hoff]
    simpa [mul_neg] using (tendsto_neg_atBot_atTop (G := ℝ)).const_mul_atTop h
  refine ⟨?_,?_,?_,?_,fun t => sub_pos.mpr (gap_lt _)⟩
  · intro s t hst
    apply sub_le_sub_left
    apply gap_mono
    rw [hoff]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hst h.le)
  · exact continuous_const.sub (gap_cont.comp (show Continuous offset by unfold offset; fun_prop))
  · have ht := (gap_right.comp hl).const_sub 1
    rw [sub_self] at ht
    exact ht
  · have ht := (gap_left.comp hh).const_sub 1
    rw [sub_zero] at ht
    exact ht

lemma fixed_lower {s t : ℝ} (hst : s < t) {a : ℝ} (ha : a < F s) :
    ∀ᶠ b in atTop, a < Waves.tail (cut b t) b b := by
  let c := (t-s)/2
  have hc : 0 < c := by unfold c; linarith
  have he := (mix_limit s).sub (clock_tight s hc)
  rw [sub_zero] at he
  have hg := ((cut_offset t).sub (clock_offset s)).eventually
    (lt_mem_nhds (show c < t-s by unfold c; linarith))
  filter_upwards [he.eventually (lt_mem_nhds ha),hg,eventually_gt_atTop 0] with b hh h hb
  have hr := mul_pos hc (span_pos hb)
  have ht : clock b s ^ 2 + c*Waves.span b ≤ cut b t := by
    rw [← sub_div,lt_div_iff₀ (span_pos hb)] at h
    linarith
  have hp := (poisson_error (increasing_tail hb) (fun n => tail01 n b)
    (poisson_tail (clock b s) hb) (cut b t) hr).1 ht
  exact hh.trans_le (sub_le_iff_le_add.mpr hp)

lemma fixed_upper {s t : ℝ} (hst : t < s) {a : ℝ} (ha : F s < a) :
    ∀ᶠ b in atTop, Waves.tail (cut b t) b b < a := by
  let c := (s-t)/2
  have hc : 0 < c := by unfold c; linarith
  have he := (mix_limit s).add (clock_tight s hc)
  rw [add_zero] at he
  have hg := ((clock_offset s).sub (cut_offset t)).eventually
    (lt_mem_nhds (show c < s-t by unfold c; linarith))
  filter_upwards [he.eventually (gt_mem_nhds ha),hg,eventually_gt_atTop 0] with b hh h hb
  have hr := mul_pos hc (span_pos hb)
  have ht : (cut b t:ℝ) + c*Waves.span b ≤ clock b s ^ 2 := by
    rw [← sub_div,lt_div_iff₀ (span_pos hb)] at h
    linarith
  exact lt_of_le_of_lt ((poisson_error (increasing_tail hb) (fun n => tail01 n b)
    (poisson_tail (clock b s) hb) (cut b t) hr).2 ht) hh

theorem inverseLIS : Edge F := by
  refine ⟨regular_F,fun t => tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩⟩
  · obtain ⟨s,hs,he⟩ := ((regular_F.cont.tendsto t).eventually (lt_mem_nhds ha)).exists_lt
    exact fixed_lower hs he
  obtain ⟨s,hs,he⟩ := ((regular_F.cont.tendsto t).eventually (gt_mem_nhds ha)).exists_gt
  exact fixed_upper hs he

end
end EdgeLaw

theorem OMA.solution : type_of% @OMA.S_mo_210098.main :=
  ⟨Waves.logarithmic, Waves.sqrt_given_edge EdgeLaw.inverseLIS⟩
