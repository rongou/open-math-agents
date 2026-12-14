import OMAStatements.S_oeis_a260970
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Antichains of hereditarily transitive games

Credit: @My-Nlll (Masiyuan Niu).
For every n, the number of antichains on day n+1 is 2^(|T_n|+2)-2.
The proof derives the two preference orders from the Conway recursion,
then identifies antichains with subsets of the previous day augmented by
two markers, excluding the two singleton marker sets.
The final specialization refutes the Dedekind-number prediction at day four.

References: A. N. Siegel, Combinatorial Game Theory (2013), p. 167;
N. A. McKay, Forms and Values of Number-like and Nimber-like Games (2016), ch. 3.
-/

namespace HT
open OMA.S_oeis_a260970
abbrev Form := GameForm
abbrev cmp := GameForm.le
abbrev L := GameForm.leftOptions
abbrev R := GameForm.rightOptions
abbrev Good (n : ℕ) (x : Form) := x.bornBy n ∧ x.IsHereditarilyTransitive
abbrev Day (n : ℕ) := ↥(HTGamesBornBy n)

theorem cmp_iff (x y : Form) : cmp x y ↔
    (∀ a ∈ L x, ¬cmp y a) ∧ (∀ b ∈ R y, ¬cmp b x) := by
  cases x; cases y; unfold cmp; rw [GameForm.le]; rfl

theorem lt_size_L {x a : Form} (h : a ∈ L x) : sizeOf a < sizeOf x := by
  cases x with | mk l r =>
    have := List.sizeOf_lt_of_mem (show a ∈ l from h)
    simp only [GameForm.mk.sizeOf_spec]; omega

theorem lt_size_R {x a : Form} (h : a ∈ R x) : sizeOf a < sizeOf x := by
  cases x with | mk l r =>
    have := List.sizeOf_lt_of_mem (show a ∈ r from h)
    simp only [GameForm.mk.sizeOf_spec]; omega

theorem refl (x : Form) : cmp x x := by
  apply (cmp_iff ..).2
  exact ⟨fun a ha h => ((cmp_iff ..).1 h).1 a ha (refl a),
    fun a ha h => ((cmp_iff ..).1 h).2 a ha (refl a)⟩
termination_by sizeOf x
decreasing_by all_goals first | exact lt_size_L (by assumption) | exact lt_size_R (by assumption)

theorem trans {x y z : Form} (h : cmp x y) (k : cmp y z) : cmp x z := by
  apply (cmp_iff ..).2
  exact ⟨fun a ha hza => ((cmp_iff ..).1 h).1 a ha (trans k hza),
    fun b hb hbx => ((cmp_iff ..).1 k).2 b hb (trans hbx h)⟩
termination_by sizeOf x + sizeOf y + sizeOf z
decreasing_by all_goals first | have := lt_size_L (by assumption); omega | have := lt_size_R (by assumption); omega

theorem noL {x a : Form} (h : a ∈ L x) : ¬cmp x a := ((cmp_iff ..).1 (refl x)).1 _ h
theorem noR {x a : Form} (h : a ∈ R x) : ¬cmp a x := ((cmp_iff ..).1 (refl x)).2 _ h

theorem value_eq {x y : Form} : GameValue x = GameValue y ↔ cmp x y ∧ cmp y x := by
  constructor
  · intro e
    have h : x ∈ GameValue y := e ▸ (show x ∈ GameValue x from ⟨refl x,refl x⟩)
    exact ⟨h.2,h.1⟩
  · rintro ⟨h,k⟩
    ext z
    exact ⟨fun ⟨a,b⟩ => ⟨trans k a,trans b h⟩, fun ⟨a,b⟩ => ⟨trans h a,trans b k⟩⟩

theorem value_le {x y : Form} : GameValue.le (GameValue x) (GameValue y) ↔ cmp x y := by
  constructor
  · rintro ⟨a, ha,b,hb,hab⟩
    exact trans ha.1 (trans hab hb.2)
  · intro h
    exact ⟨x,⟨refl _,refl _⟩,y,⟨refl _,refl _⟩,h⟩

theorem good_succ {n : ℕ} {x : Form} : Good (n+1) x ↔
    (∀ a ∈ L x, Good n a ∧ ∀ t ∈ L a, t ∈ L x) ∧
    (∀ b ∈ R x, Good n b ∧ ∀ t ∈ R b, t ∈ R x) := by
  cases x with | mk l r =>
    simp only [Good, GameForm.bornBy, GameForm.IsHereditarilyTransitive, L, R,
      GameForm.leftOptions, GameForm.rightOptions]
    constructor
    · rintro ⟨⟨bl,br⟩,cl,cr,hl,hr⟩
      exact ⟨fun a h => ⟨⟨bl a h,hl a h⟩,cl a h⟩,fun a h => ⟨⟨br a h,hr a h⟩,cr a h⟩⟩
    · rintro ⟨l,r⟩
      exact ⟨⟨fun a h => (l a h).1.1,fun a h => (r a h).1.1⟩,fun a h => (l a h).2,
        fun a h => (r a h).2,fun a h => (l a h).1.2,fun a h => (r a h).1.2⟩

theorem good_mono {n : ℕ} {x : Form} (h : Good n x) : Good (n+1) x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨b,ht⟩ := h
    cases x with | mk l r =>
      obtain ⟨rfl,rfl⟩ := b
      exact ⟨by simp [GameForm.bornBy],ht⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := good_succ.mp h
    exact good_succ.mpr ⟨fun t ht => ⟨ih (a t ht).1,(a t ht).2⟩,
      fun t ht => ⟨ih (b t ht).1,(b t ht).2⟩⟩

def point {n : ℕ} (x : Form) (h : Good n x) : Day n := ⟨GameValue x,x,h.1,h.2,rfl⟩

noncomputable def rep {n : ℕ} (s : Day n) : Form := s.property.choose
theorem rep_good {n : ℕ} (s : Day n) : Good n (rep s) :=
  ⟨s.property.choose_spec.1,s.property.choose_spec.2.1⟩
theorem rep_value {n : ℕ} (s : Day n) : GameValue (rep s) = s.val :=
  s.property.choose_spec.2.2.symm
@[simp] theorem point_rep {n : ℕ} (s : Day n) : point (rep s) (rep_good s) = s :=
  Subtype.ext (rep_value s)

end HT

namespace HT
open OMA.S_oeis_a260970
open scoped Classical
noncomputable section

inductive Side | left | right deriving DecidableEq
namespace Side
def flip : Side → Side | left => right | right => left
@[simp] theorem flip_flip (s : Side) : s.flip.flip = s := by cases s <;> rfl
def opts : Side → Form → List Form | left => L | right => R
def rel : Side → Form → Form → Prop | left => cmp | right => fun x y => cmp y x
theorem rev (s : Side) (x y : Form) : s.flip.rel x y ↔ s.rel y x := by cases s <;> rfl
theorem self (s : Side) (x : Form) : s.rel x x := by cases s <;> exact refl x
theorem chain {s : Side} {x y z : Form} (h : s.rel x y) (k : s.rel y z) : s.rel x z := by
  cases s with | left => exact trans h k | right => exact trans k h
theorem rule (s : Side) (x y : Form) : s.rel x y ↔
    (∀ a ∈ s.opts x, ¬s.rel y a) ∧ (∀ b ∈ s.flip.opts y, ¬s.rel b x) := by
  cases s with | left => exact cmp_iff x y | right => exact (cmp_iff y x).trans and_comm
theorem noMove {s : Side} {x a : Form} (h : a ∈ s.opts x) : ¬s.rel x a :=
  ((s.rule x x).1 (s.self x)).1 _ h
theorem child {n : ℕ} {x a : Form} (s : Side) (hx : Good (n+1) x) (ha : a ∈ s.opts x) :
    Good n a ∧ ∀ t ∈ s.opts a, t ∈ s.opts x := by
  cases s with | left => exact (good_succ.mp hx).1 _ ha | right => exact (good_succ.mp hx).2 _ ha
end Side

theorem eq_rel {x y : Form} (h : GameValue x = GameValue y) (s : Side) : s.rel x y := by
  cases s with | left => exact (value_eq.mp h).1 | right => exact (value_eq.mp h).2

structure Ranking (n : ℕ) where
  finite : Finite (Day n)
  rank : Side → Day n → ℕ
  inj : ∀ s, Function.Injective (rank s)
  pos : ∀ s t, 0 < rank s t
  order : ∀ s (a b : Form) (ha : Good n a) (hb : Good n b),
    s.rel a b ↔ rank s (point a ha) ≤ rank s (point b hb) ∧
      rank s.flip (point b hb) ≤ rank s.flip (point a ha)
  witness : ∀ s (a b : Form) (ha : Good n a) (hb : Good n b),
    rank s (point a ha) ≤ rank s (point b hb) →
    s.rel a b ∨ ∃ z ∈ s.opts b, s.rel a z

namespace Ranking
variable {n : ℕ} (P : Ranking n)
def bound : ℕ :=
  letI := @Fintype.ofFinite _ P.finite
  (Finset.univ : Finset (Day n)).sup (fun p => max (P.rank .left p) (P.rank .right p)) + 1
theorem lt_bound (s : Side) (p : Day n) : P.rank s p < P.bound := by
  classical
  letI := @Fintype.ofFinite _ P.finite
  have h := Finset.le_sup (s := Finset.univ) (f := fun p => max (P.rank .left p) (P.rank .right p))
    (Finset.mem_univ p)
  cases s with
  | left => exact Nat.lt_succ_of_le ((Nat.le_max_left ..).trans h)
  | right => exact Nat.lt_succ_of_le ((Nat.le_max_right ..).trans h)

def upper (s : Side) (x : Form) (i : ℕ) : Prop :=
  i = P.bound ∨ ∃ t : Day n, P.rank s t = i ∧ s.rel x (rep t)
theorem hasUpper (s : Side) (x : Form) : ∃ i, P.upper s x i := ⟨_, Or.inl rfl⟩
def cut (s : Side) (x : Form) := Nat.find (P.hasUpper s x)
theorem cut_spec (s : Side) (x : Form) : P.upper s x (P.cut s x) := Nat.find_spec _
theorem cut_le {s : Side} {x : Form} {i : ℕ} (h : P.upper s x i) : P.cut s x ≤ i :=
  Nat.find_min' _ h
theorem cut_bound (s : Side) (x : Form) : P.cut s x ≤ P.bound := P.cut_le (Or.inl rfl)
theorem attained {s : Side} {x : Form} (h : P.cut s x < P.bound) :
    ∃ t : Day n, P.rank s t = P.cut s x ∧ s.rel x (rep t) :=
  (P.cut_spec s x).resolve_left (Nat.ne_of_lt h)
theorem cut_old {s : Side} {x a : Form} (ha : Good n a) (h : s.rel x a) :
    P.cut s x ≤ P.rank s (point a ha) :=
  P.cut_le (.inr ⟨_,rfl,Side.chain h (eq_rel (rep_value (point a ha)).symm s)⟩)
theorem move_lt {s : Side} {x a : Form} (hx : Good (n+1) x) (ha : a ∈ s.opts x) :
    P.rank s (point a (s.child hx ha).1) < P.cut s x := by
  by_contra! hn
  have lt := lt_of_le_of_lt hn (P.lt_bound s _)
  obtain ⟨p,hp,hxp⟩ := P.attained lt
  have hle : P.rank s (point (rep p) (rep_good p)) ≤ P.rank s (point a (s.child hx ha).1) := by
    rw [point_rep, hp]; exact hn
  rcases P.witness s _ _ (rep_good p) (s.child hx ha).1 hle with h | ⟨t,ht,h⟩
  · exact Side.noMove ha (Side.chain hxp h)
  · exact Side.noMove ((s.child hx ha).2 t ht) (Side.chain hxp h)

theorem sameCut {x y : Form} (h : GameValue x = GameValue y) (s : Side) :
    P.cut s x = P.cut s y := by
  have step (a b : Form) (eq : GameValue a = GameValue b) : P.cut s a ≤ P.cut s b := by
    apply P.cut_le
    rcases P.cut_spec s b with e | ⟨t,ht,hr⟩
    · exact .inl e
    · exact .inr ⟨t,ht,Side.chain (eq_rel eq s) hr⟩
  exact le_antisymm (step x y h) (step y x h.symm)

end Ranking
end
end HT

namespace HT.Ranking
open OMA.S_oeis_a260970
open scoped Classical
noncomputable section
variable {n : ℕ} (P : Ranking n)
abbrev Coord := Side → ℕ

theorem cut_order {x y : Form} (hx : Good (n+1) x) (hy : Good (n+1) y) (s : Side) :
    s.rel x y ↔ P.cut s x ≤ P.cut s y ∧ P.cut s.flip y ≤ P.cut s.flip x := by
  have mono (k : Side) (a b : Form) (h : k.rel a b) : P.cut k a ≤ P.cut k b := by
    apply P.cut_le
    rcases P.cut_spec k b with he | ⟨t,ht,hr⟩
    · exact .inl he
    · exact .inr ⟨t,ht,Side.chain h hr⟩
  constructor
  · intro h
    exact ⟨mono _ _ _ h,mono _ _ _ ((s.rev ..).2 h)⟩
  · rintro ⟨h,k⟩
    apply (s.rule x y).2
    constructor
    · intro a ha bad
      exact (not_lt_of_ge (P.cut_old (s.child hx ha).1 bad))
        (lt_of_lt_of_le (P.move_lt hx ha) h)
    · intro a ha bad
      exact (not_lt_of_ge (P.cut_old (s.flip.child hy ha).1 ((s.rev ..).2 bad)))
        (lt_of_lt_of_le (P.move_lt hy ha) k)

theorem old_move_lt {s : Side} {z a : Form} (hz : Good n z) (h : a ∈ s.opts z) :
    P.rank s (point a (s.child (good_mono hz) h).1) < P.rank s (point z hz) := by
  by_contra! hn
  rcases P.witness s z a hz (s.child (good_mono hz) h).1 hn with k | ⟨t,ht,k⟩
  · exact Side.noMove h k
  · exact Side.noMove ((s.child (good_mono hz) h).2 t ht) k

theorem other_bound {s : Side} {x : Form} {u : Day n} (hu : s.rel x (rep u)) :
    P.rank s.flip u ≤ P.cut s.flip x := by
  rcases P.cut_spec s.flip x with h | ⟨w,hw,hr⟩
  · rw [h]; exact (P.lt_bound ..).le
  · rw [← hw]
    have hwu := ((P.order s (rep w) (rep u) (rep_good _) (rep_good _)).mp
      (Side.chain ((s.rev ..).mp hr) hu)).2
    simpa only [point_rep] using hwu

def entries (k : Coord) (s : Side) : List Form :=
  letI := @Fintype.ofFinite _ P.finite
  ((Finset.univ : Finset (Day n)).toList.filter (fun t => decide (P.rank s t < k s))).flatMap
    (fun t => rep t :: s.opts (rep t))

theorem mem_entries {k : Coord} {s : Side} {z : Form} : z ∈ P.entries k s ↔
    ∃ t : Day n, P.rank s t < k s ∧ (z = rep t ∨ z ∈ s.opts (rep t)) := by
  classical
  simp [entries]
def game (k : Coord) : Form := .mk (P.entries k .left) (P.entries k .right)
theorem options (k : Coord) (s : Side) : s.opts (P.game k) = P.entries k s := by cases s <;> rfl

theorem entries_good {k : Coord} {s : Side} {z : Form} (h : z ∈ P.entries k s) :
    Good n z ∧ ∀ a ∈ s.opts z, a ∈ P.entries k s := by
  obtain ⟨t,ht,rfl | hopt⟩ := P.mem_entries.mp h
  · exact ⟨rep_good t,fun a ha => P.mem_entries.mpr ⟨t,ht,.inr ha⟩⟩
  · obtain ⟨good,closed⟩ := s.child (good_mono (rep_good t)) hopt
    exact ⟨good,fun a ha => P.mem_entries.mpr ⟨t,ht,.inr (closed a ha)⟩⟩
theorem game_good (k : Coord) : Good (n+1) (P.game k) :=
  good_succ.mpr ⟨fun _ h => P.entries_good (s:=.left) h,fun _ h => P.entries_good (s:=.right) h⟩

theorem entries_lt {k : Coord} {s : Side} {z : Form} (h : z ∈ P.entries k s) :
    P.rank s (point z (P.entries_good h).1) < k s := by
  obtain ⟨t,ht,rfl | hopt⟩ := P.mem_entries.mp h
  · simpa only [point_rep] using ht
  · exact lt_trans (P.old_move_lt (rep_good t) hopt) (by simpa only [point_rep] using ht)

-- A finite boundary is named by an old game; its opposite rank must fit.
def Admissible (c : Coord) : Prop := ∀ s, c s = P.bound ∨
  ∃ u : Day n, P.rank s u = c s ∧ P.rank s.flip u ≤ c s.flip

theorem cut_admissible (x : Form) : P.Admissible (fun s => P.cut s x) := by
  intro s
  rcases P.cut_spec s x with h | ⟨t,h,ht⟩
  · exact .inl h
  · exact .inr ⟨t,h,P.other_bound ht⟩

theorem realize {c : Coord} (hc : P.Admissible c) (s : Side) : P.cut s (P.game c) = c s := by
  have bounded : c s ≤ P.bound := by
    rcases hc s with h | ⟨u,h,_⟩
    · exact h.le
    · rw [← h]; exact (P.lt_bound ..).le
  apply le_antisymm
  · rcases hc s with h | ⟨u,hu,other⟩
    · rw [h]; exact P.cut_bound ..
    · apply P.cut_le
      refine .inr ⟨u,hu,(s.rule ..).2 ⟨?_,?_⟩⟩
      · intro a ha bad
        rw [P.options] at ha
        have h := ((P.order s _ _ (rep_good u) (P.entries_good ha).1).mp bad).1
        rw [point_rep,hu] at h
        exact (not_lt_of_ge h) (P.entries_lt ha)
      · intro a ha bad
        have ag := (s.flip.child (good_mono (rep_good u)) ha).1
        have alt := P.old_move_lt (rep_good u) ha
        rw [point_rep] at alt
        let t := point a ag
        have hm : rep t ∈ s.flip.opts (P.game c) := by
          rw [P.options]
          exact P.mem_entries.mpr ⟨t,lt_of_lt_of_le alt other,.inl rfl⟩
        exact Side.noMove hm ((s.rev ..).2 (Side.chain (eq_rel (rep_value t) s) bad))
  · rcases P.cut_spec s (P.game c) with h | ⟨u,hu,hr⟩
    · rw [h]; exact bounded
    · by_contra! hn
      have mem : rep u ∈ s.opts (P.game c) := by
        rw [P.options]
        exact P.mem_entries.mpr ⟨u,hu ▸ hn,.inl rfl⟩
      exact Side.noMove mem hr

-- The two cut coordinates determine the two preferences on the next day.
theorem next_witness {x y : Form} (hx : Good (n+1) x) (hy : Good (n+1) y) (s : Side)
    (h : P.cut s x < P.cut s y ∨ (P.cut s x = P.cut s y ∧ P.cut s.flip y ≤ P.cut s.flip x)) :
    s.rel x y ∨ ∃ t ∈ s.opts y, s.rel x t := by
  by_cases cmp : s.rel x y
  · exact .inl cmp
  right
  have a : P.cut s x < P.cut s y := h.resolve_right (fun ⟨e,k⟩ =>
    cmp ((P.cut_order hx hy s).2 ⟨e.le,k⟩))
  have b : P.cut s.flip x < P.cut s.flip y := lt_of_not_ge (fun k =>
    cmp ((P.cut_order hx hy s).2 ⟨a.le,k⟩))
  obtain ⟨u,hu,hxu⟩ := P.attained (lt_of_lt_of_le a (P.cut_bound ..))
  have notYU : ¬s.rel y (rep u) := fun h =>
    (not_le_of_gt a) (P.cut_le (.inr ⟨u,hu,h⟩))
  by_contra! bad
  apply notYU
  apply (s.rule ..).2
  constructor
  · intro t ht hut
    exact bad t ht (Side.chain hxu hut)
  · intro t ht hty
    have h1 := P.old_move_lt (rep_good u) ht
    rw [point_rep] at h1
    have h2 := P.cut_old (s.flip.child (good_mono (rep_good u)) ht).1 ((s.rev ..).2 hty)
    exact (not_le_of_gt b) (le_trans h2 (le_trans h1.le (P.other_bound hxu)))

end
end HT.Ranking

namespace HT.Ranking
open OMA.S_oeis_a260970
open scoped Classical
noncomputable section

variable {n : ℕ} (P : Ranking n)
def coords (v : Day (n+1)) : Coord := fun s => P.cut s (rep v)
@[simp] theorem coords_point {x : Form} (hx : Good (n+1) x) (s : Side) :
    P.coords (point x hx) s = P.cut s x := P.sameCut (rep_value (point x hx)) s

theorem coords_inj : Function.Injective P.coords := by
  intro a b he
  have h (s : Side) : P.cut s (rep a) = P.cut s (rep b) := congrFun he s
  apply Subtype.ext
  rw [← rep_value a,← rep_value b,value_eq]
  exact ⟨(P.cut_order (rep_good a) (rep_good b) .left).2 ⟨(h _).le,(h _).ge⟩,
    (P.cut_order (rep_good b) (rep_good a) .left).2 ⟨(h _).ge,(h _).le⟩⟩

def cellEquiv : Day (n+1) ≃ {c : Coord // P.Admissible c} where
  toFun v := ⟨P.coords v,P.cut_admissible _⟩
  invFun c := point (P.game c.val) (P.game_good _)
  left_inv v := P.coords_inj (funext fun s =>
    (P.coords_point (P.game_good (P.coords v)) s).trans
      (P.realize (c := P.coords v) (P.cut_admissible (rep v)) s))
  right_inv c := Subtype.ext (funext fun s =>
    (P.coords_point (P.game_good c.val) s).trans (P.realize c.property s))

include P in
theorem nextFinite : Finite (Day (n+1)) := by
  let f (v : Day (n+1)) : Fin (P.bound+1) × Fin (P.bound+1) :=
    (⟨P.coords v .left,Nat.lt_succ_of_le (P.cut_bound ..)⟩,
     ⟨P.coords v .right,Nat.lt_succ_of_le (P.cut_bound ..)⟩)
  apply Finite.of_injective f
  intro a b h
  apply P.coords_inj
  funext s
  cases s
  · exact congrArg (fun p => p.1.val) h
  · exact congrArg (fun p => p.2.val) h

def code (e i j : ℕ) := i * (e+1) + (e-j) + 1

theorem code_le {e i j k l : ℕ} (hj : j ≤ e) (hl : l ≤ e) :
    code e i j ≤ code e k l ↔ i < k ∨ (i = k ∧ l ≤ j) := by
  have sep {a b c d : ℕ} (h : a < b) : code e a c < code e b d := by
    have w := Nat.mul_le_mul_right (e+1) (show a+1 ≤ b from h)
    rw [Nat.add_mul, Nat.one_mul] at w
    unfold code
    omega
  by_cases h : i < k
  · exact iff_of_true (sep h).le (.inl h)
  by_cases klt : k < i
  · exact iff_of_false (not_le_of_gt (sep klt)) (by omega)
  have eq : i = k := by omega
  subst k
  unfold code
  omega

def succ : Ranking (n+1) where
  finite := P.nextFinite
  rank s v := code P.bound (P.coords v s) (P.coords v s.flip)
  pos _ _ := Nat.zero_lt_succ _
  inj s := by
    intro a b eq
    have h := (code_le (P.cut_bound ..) (P.cut_bound ..)).mp eq.le
    have k := (code_le (P.cut_bound ..) (P.cut_bound ..)).mp eq.ge
    change P.coords a s < P.coords b s ∨
      (P.coords a s = P.coords b s ∧ P.coords b s.flip ≤ P.coords a s.flip) at h
    change P.coords b s < P.coords a s ∨
      (P.coords b s = P.coords a s ∧ P.coords a s.flip ≤ P.coords b s.flip) at k
    have one : P.coords a s = P.coords b s := by omega
    have two : P.coords a s.flip = P.coords b s.flip := by omega
    apply P.coords_inj
    funext t
    cases s <;> cases t <;> first | exact one | exact two
  order s a b ha hb := by
    simp only [coords_point, Side.flip_flip, code_le (P.cut_bound ..) (P.cut_bound ..)]
    rw [P.cut_order ha hb s]
    omega
  witness s a b ha hb h := by
    apply P.next_witness ha hb s
    simp only [coords_point] at h
    exact (code_le (P.cut_bound ..) (P.cut_bound ..)).mp h

private theorem zero_unique {x : Form} (h : Good 0 x) : x = .mk [] [] := by
  cases x with | mk l r =>
    obtain ⟨rfl,rfl⟩ := h.1
    rfl

def zero : Ranking 0 where
  finite := by
    haveI : Subsingleton (Day 0) := ⟨fun a b => Subtype.ext (by
      rw [← rep_value a, ← rep_value b,zero_unique (rep_good a),zero_unique (rep_good b)])⟩
    infer_instance
  rank _ _ := 1
  inj _ := fun a b _ => Subtype.ext (by
    rw [← rep_value a, ← rep_value b,zero_unique (rep_good a),zero_unique (rep_good b)])
  pos _ _ := Nat.zero_lt_succ _
  order s a b ha hb := by
    rw [zero_unique ha,zero_unique hb]
    exact iff_of_true (s.self _) ⟨le_rfl,le_rfl⟩
  witness s a b ha hb _ := by
    rw [zero_unique ha,zero_unique hb]
    exact .inl (s.self _)

def atDay : (n : ℕ) → Ranking n | 0 => zero | n+1 => (atDay n).succ

end
end HT.Ranking

namespace HT.Peel
open scoped Classical
noncomputable section
variable {K : Type*}
abbrev Pair (K : Type*) := K × K
def valid (x y : K → ℕ) (p : Pair K) : Prop := x p.2 ≤ x p.1 ∧ y p.1 ≤ y p.2
def below (x y : K → ℕ) (p q : Pair K) : Prop := x p.1 < x q.1 ∧ y p.2 < y q.2
def chain (x y : K → ℕ) (A : Finset (Pair K)) : Prop :=
  (∀ p ∈ A, valid x y p) ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → below x y p q ∨ below x y q p
def support (A : Finset (Pair K)) : Finset K := A.image Prod.fst ∪ A.image Prod.snd
@[simp] theorem mem_support {A : Finset (Pair K)} {a : K} : a ∈ support A ↔
    ∃ p ∈ A, p.1 = a ∨ p.2 = a := by
  simp only [support,Finset.mem_union,Finset.mem_image]
  aesop
theorem mem_fst {A : Finset (Pair K)} {p : Pair K} (h : p ∈ A) : p.1 ∈ support A :=
  mem_support.mpr ⟨p,h,.inl rfl⟩
theorem mem_snd {A : Finset (Pair K)} {p : Pair K} (h : p ∈ A) : p.2 ∈ support A :=
  mem_support.mpr ⟨p,h,.inr rfl⟩
theorem support_insert (A : Finset (Pair K)) (p : Pair K) :
    support (insert p A) = insert p.1 (insert p.2 (support A)) := by
  ext t
  simp only [mem_support,Finset.mem_insert]
  aesop
theorem chain_sub {x y : K → ℕ} {A B : Finset (Pair K)} (h : chain x y A) (sub : B ⊆ A) :
    chain x y B := ⟨fun p hp => h.1 p (sub hp),
      fun p hp q hq => h.2 p (sub hp) q (sub hq)⟩

theorem insert_peak {x y : K → ℕ} {A : Finset (Pair K)} {p : Pair K}
    (h : chain x y A) (v : valid x y p) (top : ∀ q ∈ A, below x y q p) :
    chain x y (insert p A) := by
  classical
  constructor
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact v
    · exact h.1 _ hq
  · intro u hu w hw ne
    rcases Finset.mem_insert.mp hu with up | hu
    · subst u; exact .inr (top w ((Finset.mem_insert.mp hw).resolve_left (Ne.symm ne)))
    · rcases Finset.mem_insert.mp hw with wp | hw
      · subst w; exact .inl (top u hu)
      · exact h.2 _ hu _ hw ne

-- The (unique) two extrema of a subset are the endpoints of its top corner.
theorem peel_unique (x y : K → ℕ) (xi : Function.Injective x) (yi : Function.Injective y)
    (S : Finset K) : ∃! A : Finset (Pair K), chain x y A ∧ support A = S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | nonempty
    · refine ⟨∅,⟨⟨by simp,by simp⟩,by simp [support]⟩,?_⟩
      intro A h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      simpa only [h.2,Finset.notMem_empty] using mem_fst hp
    obtain ⟨a,ha,ax⟩ := Finset.exists_max_image S x nonempty
    obtain ⟨b,hb,bymax⟩ := Finset.exists_max_image S y nonempty
    let p : Pair K := (a,b)
    let T := (S.erase a).erase b
    have sm : T ⊂ S :=
      lt_of_le_of_lt (Finset.erase_subset ..) (Finset.erase_ssubset ha)
    obtain ⟨A,⟨chA,suppA⟩,uniqueA⟩ := ih T sm
    have peakOK : valid x y p := ⟨ax b hb,bymax a ha⟩
    have smallx {z : K} (hz : z ∈ T) : x z < x a := by
      obtain ⟨_,hn,hs⟩ := (show z ≠ b ∧ z ≠ a ∧ z ∈ S by simpa [T] using hz)
      exact lt_of_le_of_ne (ax z hs) (fun e => hn (xi e))
    have smally {z : K} (hz : z ∈ T) : y z < y b := by
      obtain ⟨hn,_,hs⟩ := (show z ≠ b ∧ z ≠ a ∧ z ∈ S by simpa [T] using hz)
      exact lt_of_le_of_ne (bymax z hs) (fun e => hn (yi e))
    have top : ∀ q ∈ A, below x y q p := fun q hq =>
      ⟨smallx (suppA ▸ mem_fst hq),smally (suppA ▸ mem_snd hq)⟩
    refine ⟨insert p A,⟨insert_peak chA peakOK top,?_⟩,?_⟩
    · rw [support_insert,suppA]
      ext z
      simp only [p,T,Finset.mem_insert,Finset.mem_erase]
      by_cases h : z = a <;> by_cases k : z = b <;> aesop
    · rintro B ⟨chB,suppB⟩
      have allx {q : Pair K} (hq : q ∈ B) : x q.1 ≤ x a := ax _ (suppB ▸ mem_fst hq)
      have ally {q : Pair K} (hq : q ∈ B) : y q.2 ≤ y b := bymax _ (suppB ▸ mem_snd hq)
      obtain ⟨u,hu,ua⟩ := mem_support.mp (suppB.symm ▸ ha)
      obtain ⟨v,hv,vb⟩ := mem_support.mp (suppB.symm ▸ hb)
      have ua' : u.1 = a := by
        rcases ua with h | h
        · exact h
        · exact xi (le_antisymm (allx hu) (h ▸ (chB.1 u hu).1))
      have vb' : v.2 = b := by
        rcases vb with h | h
        · exact yi (le_antisymm (ally hv) (h ▸ (chB.1 v hv).2))
        · exact h
      have uv : u = v := by
        by_contra ne
        rcases chB.2 u hu v hv ne with h | h
        · exact (not_lt_of_ge (allx hv)) (ua' ▸ h.1)
        · exact (not_lt_of_ge (ally hu)) (vb' ▸ h.2)
      have hp : p ∈ B := (show u = p from Prod.ext ua' (uv ▸ vb')) ▸ hu
      have rest (q : Pair K) (hq : q ∈ B.erase p) : below x y q p := by
        obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hq
        exact (chB.2 _ hB _ hp hne).resolve_right (fun h => (not_lt_of_ge (allx hB)) h.1)
      have supports : support (B.erase p) = T := by
        ext z
        constructor
        · intro h
          obtain ⟨q,hq,hz⟩ := mem_support.mp h
          have ht := rest q hq
          have hB := Finset.mem_of_mem_erase hq
          have vq := chB.1 _ hB
          have hS : z ∈ S := suppB ▸ mem_support.mpr ⟨_,hB,hz⟩
          have hx : x z < x a := by
            rcases hz with rfl | rfl
            · exact ht.1
            · exact lt_of_le_of_lt vq.1 ht.1
          have hy : y z < y b := by
            rcases hz with rfl | rfl
            · exact lt_of_le_of_lt vq.2 ht.2
            · exact ht.2
          exact Finset.mem_erase.mpr ⟨fun e => (e ▸ hy).false,Finset.mem_erase.mpr ⟨fun e => (e ▸ hx).false,hS⟩⟩
        · intro hz
          obtain ⟨nb,na,hS⟩ := (show z ≠ b ∧ z ≠ a ∧ z ∈ S by simpa [T] using hz)
          obtain ⟨q,hq,h⟩ := mem_support.mp (suppB.symm ▸ hS)
          refine mem_support.mpr ⟨q,Finset.mem_erase.mpr ⟨?_,hq⟩,h⟩
          rintro rfl
          exact h.elim (fun e => na e.symm) (fun e => nb e.symm)
      have eq := uniqueA (B.erase p) ⟨chain_sub chB (Finset.erase_subset ..),supports⟩
      rw [← eq,Finset.insert_erase hp]

def equiv (x y : K → ℕ) (xi : Function.Injective x) (yi : Function.Injective y) :
    {A : Finset (Pair K) // chain x y A} ≃ Finset K :=
  Equiv.ofBijective (fun A => support A.val) (by
    constructor
    · rintro ⟨A,hA⟩ ⟨B,hB⟩ h
      obtain ⟨C,_,u⟩ := peel_unique x y xi yi (support B)
      exact Subtype.ext ((u A ⟨hA,h⟩).trans (u B ⟨hB,rfl⟩).symm)
    · intro S
      obtain ⟨A,⟨ch,h⟩,_⟩ := peel_unique x y xi yi S
      exact ⟨⟨A,ch⟩,h⟩)

end
end HT.Peel

namespace HT.Ranking
open OMA.S_oeis_a260970
open scoped Classical
noncomputable section
variable {n : ℕ} (P : Ranking n)
abbrev Label (n : ℕ) := Option (Option (Day n))
def marker (n : ℕ) : Side → Label n | .left => none | .right => some none
def axis : Side → Label n → ℕ
  | .left, none => P.bound
  | .right, none => 0
  | .left, some none => 0
  | .right, some none => P.bound
  | s, some (some t) => P.rank s t
theorem bound_pos : 0 < P.bound := Nat.zero_lt_succ _
@[simp] theorem axis_marker (s : Side) : P.axis s (marker n s) = P.bound := by cases s <;> rfl
@[simp] theorem axis_other (s : Side) : P.axis s (marker n s.flip) = 0 := by cases s <;> rfl
theorem all_le (s : Side) (a : Label n) : P.axis s a ≤ P.bound := by
  rcases a with _ | (_ | t) <;> cases s <;> simp [axis, (P.lt_bound _ _).le]
theorem axis_inj (s : Side) : Function.Injective (P.axis s) := by
  intro a b h
  rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b) <;> cases s <;>
    simp only [axis] at h
  all_goals first
    | rfl
    | exact congrArg some (congrArg some (P.inj _ h))
    | exact False.elim ((Nat.ne_of_gt P.bound_pos) h)
    | exact False.elim ((Nat.ne_of_lt P.bound_pos) h)
    | exact False.elim ((Nat.ne_of_lt (P.lt_bound _ _)) h)
    | exact False.elim ((Nat.ne_of_gt (P.lt_bound _ _)) h)
    | exact False.elim ((Nat.ne_of_lt (P.pos _ _)) h)
    | exact False.elim ((Nat.ne_of_gt (P.pos _ _)) h)

abbrev VPair (n : ℕ) := Peel.Pair (Label n)
def axes (p : VPair n) : Coord | .left => P.axis .left p.1 | .right => P.axis .right p.2
def Vertex (p : VPair n) : Prop :=
  Peel.valid (P.axis .left) (P.axis .right) p ∧
    0 < P.axis .left p.1 ∧ 0 < P.axis .right p.2

theorem admissible_vertex {p : VPair n} (h : P.Vertex p) : P.Admissible (P.axes p) := by
  rcases h with ⟨⟨h1,h2⟩,hx,hy⟩
  intro s
  cases s with
  | left =>
    rcases p with ⟨a,b⟩
    rcases a with _ | (_ | a)
    · exact .inl rfl
    · exact (Nat.lt_irrefl _ hx).elim
    · exact .inr ⟨a,rfl,h2⟩
  | right =>
    rcases p with ⟨a,b⟩
    rcases b with _ | (_ | b)
    · exact (Nat.lt_irrefl _ hy).elim
    · exact .inl rfl
    · exact .inr ⟨b,rfl,h1⟩

theorem name_exists {c : Coord} (h : P.Admissible c) (s : Side) :
    ∃ z : Label n, P.axis s z = c s ∧ P.axis s.flip z ≤ c s.flip ∧ 0 < c s := by
  rcases h s with e | ⟨u,hu,hk⟩
  · refine ⟨marker n s, (P.axis_marker s).trans e.symm,?_,e ▸ P.bound_pos⟩
    cases s <;> exact Nat.zero_le _
  · exact ⟨some (some u),by cases s <;> exact hu,by cases s <;> exact hk,hu ▸ P.pos s u⟩

def coordEquiv : {c : Coord // P.Admissible c} ≃ {p : VPair n // P.Vertex p} :=
  (Equiv.ofBijective (fun p : {p : VPair n // P.Vertex p} => (⟨P.axes p.val,P.admissible_vertex p.property⟩ :
    {c : Coord // P.Admissible c})) (by
      constructor
      · intro a b h
        have he := congrArg Subtype.val h
        exact Subtype.ext (Prod.ext (P.axis_inj .left (congrFun he .left))
          (P.axis_inj .right (congrFun he .right)))
      · intro c
        obtain ⟨a,ha,ha',h1⟩ := P.name_exists c.property .left
        obtain ⟨b,hb,hb',h2⟩ := P.name_exists c.property .right
        refine ⟨⟨(a,b),⟨⟨ha.symm ▸ hb',hb.symm ▸ ha'⟩,ha.symm ▸ h1,hb.symm ▸ h2⟩⟩,?_⟩
        apply Subtype.ext
        funext s
        cases s <;> first | exact ha | exact hb)).symm

def vertexEquiv := P.cellEquiv.trans P.coordEquiv
theorem invCoords (p : {p : VPair n // P.Vertex p}) (s : Side) :
    P.coords (P.vertexEquiv.symm p) s = P.axes p.val s := by
  change P.coords (point (P.game (P.axes p.val)) (P.game_good _)) s = _
  exact (P.coords_point _ s).trans (P.realize (P.admissible_vertex p.property) s)

theorem vertex_order (a b : {p : VPair n // P.Vertex p}) :
    GameValue.le (P.vertexEquiv.symm a).val (P.vertexEquiv.symm b).val ↔
    P.axis .left a.val.1 ≤ P.axis .left b.val.1 ∧ P.axis .right b.val.2 ≤ P.axis .right a.val.2 := by
  rw [← rep_value (P.vertexEquiv.symm a), ← rep_value (P.vertexEquiv.symm b),value_le]
  change Side.rel .left _ _ ↔ _
  rw [P.cut_order (rep_good _) (rep_good _) .left]
  change P.coords _ .left ≤ P.coords _ .left ∧ P.coords _ .right ≤ P.coords _ .right ↔ _
  rw [P.invCoords, P.invCoords, P.invCoords, P.invCoords]
  rfl

end
end HT.Ranking

namespace HT.Ranking
open OMA.S_oeis_a260970
open scoped Classical
noncomputable section
variable {n : ℕ} (P : Ranking n)
abbrev Chains := {A : Finset (VPair n) // Peel.chain (P.axis .left) (P.axis .right) A}
def Inside (A : P.Chains) := ∀ p ∈ A.val, P.Vertex p
def Allowed (S : Finset (Label n)) := S ≠ {marker n .left} ∧ S ≠ {marker n .right}

theorem inside_iff (A : P.Chains) : P.Inside A ↔ Allowed (Peel.support A.val) := by
  classical
  let a := marker n .left
  let b := marker n .right
  have isolated (p : VPair n) (hp : p ∈ A.val)
      (bad : p = (a,a) ∨ p = (b,b)) : A.val = {p} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hp,?_⟩
    intro q hq
    by_contra ne
    rcases A.property.2 q hq p hp ne with h | h <;> rcases bad with rfl | rfl
    · exact (Nat.not_lt_zero _) h.2
    · exact (Nat.not_lt_zero _) h.1
    · exact (not_lt_of_ge (P.all_le .left _)) h.1
    · exact (not_lt_of_ge (P.all_le .right _)) h.2
  constructor
  · intro inside
    have exclude (c : Label n) (bad : ¬ P.Vertex (c,c)) :
        Peel.support A.val ≠ {c} := by
      intro eq
      obtain ⟨p,hp,_⟩ := Peel.mem_support.mp (eq.symm ▸ Finset.mem_singleton_self c)
      have u := Peel.mem_fst hp
      have v := Peel.mem_snd hp
      rw [eq,Finset.mem_singleton] at u v
      exact bad ((show p = (c,c) from Prod.ext u v) ▸ inside p hp)
    exact ⟨exclude a (fun h => (Nat.lt_irrefl 0) h.2.2),exclude b (fun h => (Nat.lt_irrefl 0) h.2.1)⟩
  · rintro ⟨na,nb⟩ p hp
    have ok := A.property.1 p hp
    refine ⟨ok,?_,?_⟩
    · by_contra! h
      have u : p.1 = b := P.axis_inj .left (Nat.eq_zero_of_le_zero h)
      have v : p.2 = b := P.axis_inj .left (Nat.eq_zero_of_le_zero (ok.1.trans h))
      have he := isolated p hp (.inr (Prod.ext u v))
      apply nb
      simp [he,Peel.support,u,v,b]
    · by_contra! h
      have v : p.2 = a := P.axis_inj .right (Nat.eq_zero_of_le_zero h)
      have u : p.1 = a := P.axis_inj .right (Nat.eq_zero_of_le_zero (ok.2.trans h))
      have he := isolated p hp (.inl (Prod.ext u v))
      apply na
      simp [he,Peel.support,u,v,a]

def allowedEquiv : {A : P.Chains // P.Inside A} ≃ {S : Finset (Label n) // Allowed S} :=
  (Peel.equiv _ _ (P.axis_inj .left) (P.axis_inj .right)).subtypeEquiv (P.inside_iff)

abbrev AC (k : ℕ) := {A : Set (Set GameForm) // A ⊆ HTGamesBornBy k ∧ IsAntichain GameValue.le A}

def unpack (A : {A : P.Chains // P.Inside A}) : AC (n+1) := by
  let S : Set (Set GameForm) := {z | ∃ v : {p : VPair n // P.Vertex p},
    v.val ∈ A.val.val ∧ (P.vertexEquiv.symm v).val = z}
  refine ⟨S,?_,?_⟩
  · rintro z ⟨v,_,rfl⟩; exact (P.vertexEquiv.symm v).property
  · intro z hz w hw ne le
    obtain ⟨v,hv,rfl⟩ := hz
    obtain ⟨t,ht,rfl⟩ := hw
    have vt : v.val ≠ t.val := fun e => ne (congrArg (fun p => (P.vertexEquiv.symm p).val) (Subtype.ext e))
    have bounds := (P.vertex_order ..).1 le
    rcases A.val.property.2 _ hv _ ht vt with h | h
    · exact (not_lt_of_ge bounds.2) h.2
    · exact (not_lt_of_ge bounds.1) h.1

theorem mem_unpack (A : {A : P.Chains // P.Inside A}) (v : {p : VPair n // P.Vertex p}) :
    (P.vertexEquiv.symm v).val ∈ (P.unpack A).val ↔ v.val ∈ A.val.val := by
  constructor
  · rintro ⟨w,hw,eq⟩
    exact (P.vertexEquiv.symm.injective (Subtype.ext eq)) ▸ hw
  · exact fun h => ⟨v,h,rfl⟩

def pack (B : AC (n+1)) : {A : P.Chains // P.Inside A} := by
  classical
  letI := @Fintype.ofFinite _ P.finite
  let V := {p : VPair n // P.Vertex p}
  let A : Finset (VPair n) := Finset.univ.filter
    (fun p => ∃ h : P.Vertex p, (P.vertexEquiv.symm ⟨p,h⟩).val ∈ B.val)
  have mem (p) : p ∈ A ↔ ∃ h : P.Vertex p, (P.vertexEquiv.symm ⟨p,h⟩).val ∈ B.val := by simp [A]
  refine ⟨⟨A,⟨fun p hp => ((mem p).mp hp).choose.1,?_⟩⟩,fun p hp => ((mem p).mp hp).choose⟩
  intro p hp q hq ne
  obtain ⟨pv,hpv⟩ := (mem p).mp hp
  obtain ⟨qv,hqv⟩ := (mem q).mp hq
  let v : V := ⟨p,pv⟩
  let w : V := ⟨q,qv⟩
  have neq : (P.vertexEquiv.symm v).val ≠ (P.vertexEquiv.symm w).val := fun h =>
    ne (congrArg Subtype.val (P.vertexEquiv.symm.injective (Subtype.ext h)))
  have h1 := mt (P.vertex_order v w).2 (B.property.2 hpv hqv neq)
  have h2 := mt (P.vertex_order w v).2 (B.property.2 hqv hpv neq.symm)
  change ¬(P.axis .left p.1 ≤ P.axis .left q.1 ∧ P.axis .right q.2 ≤ P.axis .right p.2) at h1
  change ¬(P.axis .left q.1 ≤ P.axis .left p.1 ∧ P.axis .right p.2 ≤ P.axis .right q.2) at h2
  unfold Peel.below
  omega

theorem mem_pack (B : AC (n+1)) (p : VPair n) : p ∈ (P.pack B).val.val ↔
    ∃ h : P.Vertex p, (P.vertexEquiv.symm ⟨p,h⟩).val ∈ B.val := by
  classical
  simp [pack]

def antichainEquiv : AC (n+1) ≃ {S : Finset (Label n) // Allowed S} :=
  Equiv.trans (Equiv.mk P.pack P.unpack (by
    intro B
    apply Subtype.ext; ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨_,h⟩ := (P.mem_pack B v.val).mp hv
      exact h
    · intro hz
      let t : Day (n+1) := ⟨z,B.property.1 hz⟩
      let v := P.vertexEquiv t
      have e : P.vertexEquiv.symm v = t := P.vertexEquiv.symm_apply_apply t
      have hz' : (P.vertexEquiv.symm v).val ∈ B.val := e.symm ▸ hz
      exact ⟨v,(P.mem_pack ..).mpr ⟨v.property,hz'⟩,congrArg Subtype.val e⟩) (by
    intro A
    apply Subtype.ext; apply Subtype.ext; ext p
    rw [P.mem_pack]
    constructor
    · rintro ⟨h,hp⟩; exact (P.mem_unpack A ⟨p,h⟩).mp hp
    · intro hp; exact ⟨A.property p hp,(P.mem_unpack A ⟨p,A.property p hp⟩).mpr hp⟩)) P.allowedEquiv

theorem formula (n : ℕ) :
    Nat.card {A : Set (Set GameForm) // A ⊆ HTGamesBornBy (n+1) ∧ IsAntichain GameValue.le A} =
      2 ^ (Nat.card ↥(HTGamesBornBy n) + 2) - 2 := by
  classical
  let P := atDay n
  letI := @Fintype.ofFinite _ P.finite
  let a : Finset (Label n) := {marker n .left}
  let b : Finset (Label n) := {marker n .right}
  have ne : b ≠ a := fun h => (show marker n .right ≠ marker n .left from by simp [marker])
    (Finset.singleton_injective h)
  let S : Finset (Finset (Label n)) := (Finset.univ.erase a).erase b
  let e : {T : Finset (Label n) // Allowed T} ≃ ↥S :=
    Equiv.subtypeEquivRight (fun t => by simp [S,Allowed,a,b,and_comm])
  rw [Nat.card_congr (P.antichainEquiv.trans e),Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Finset.card_erase_of_mem (by simp [ne] : b ∈ Finset.univ.erase a),
    Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,Fintype.card_finset]
  change 2 ^ Fintype.card (Option (Option (Day n))) - 1 - 1 = _
  rw [Fintype.card_option,Fintype.card_option,Nat.card_eq_fintype_card]
  rfl

end
end HT.Ranking

namespace HT.Diagram
open OMA.S_oeis_a260970
open HT.Ranking

abbrev Plot := Finset (ℕ × ℕ)
def extent (D : Plot) := D.sup (fun z => max z.1 z.2) + 1
def acceptable (D : Plot) (z : ℕ × ℕ) : Prop :=
  (z.1 = extent D ∨ ∃ u ∈ D, u.1 = z.1 ∧ u.2 ≤ z.2) ∧
  (z.2 = extent D ∨ ∃ w ∈ D, w.2 = z.2 ∧ w.1 ≤ z.1)
instance (D : Plot) (z : ℕ × ℕ) : Decidable (acceptable D z) := by unfold acceptable; infer_instance
def raw (D : Plot) : Plot :=
  ((insert (extent D) (D.image Prod.fst)) ×ˢ
    (insert (extent D) (D.image Prod.snd))).filter (acceptable D)
def step (D : Plot) : Plot := (raw D).image (fun z =>
  (code (extent D) z.1 z.2, code (extent D) z.2 z.1))
def enumerate : ℕ → Plot | 0 => {(1,1)} | n+1 => step (enumerate n)

theorem mem_raw (D : Plot) (z : ℕ × ℕ) : z ∈ raw D ↔ acceptable D z := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,h⟩
    · rcases h.1 with e | ⟨u,hu,e,_⟩
      · exact Finset.mem_insert.mpr (.inl e)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨u,hu,e⟩))
    · rcases h.2 with e | ⟨u,hu,e,_⟩
      · exact Finset.mem_insert.mpr (.inl e)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨u,hu,e⟩))

noncomputable section
variable {n : ℕ} (P : Ranking n)
def display : Plot :=
  letI := @Fintype.ofFinite _ P.finite
  Finset.univ.image (fun t => (P.rank .left t,P.rank .right t))
theorem mem_display (z : ℕ × ℕ) : z ∈ display P ↔
    ∃ t, (P.rank .left t,P.rank .right t) = z := by classical simp [display]
theorem extent_display : extent (display P) = P.bound := by
  classical
  unfold extent display Ranking.bound
  rw [Finset.sup_image]
  rfl
theorem card_display : (display P).card = Nat.card (Day n) := by
  classical
  letI := @Fintype.ofFinite _ P.finite
  unfold display
  rw [Finset.card_image_of_injective _ (fun a b h => P.inj .left (congrArg Prod.fst h)),
    Finset.card_univ,Nat.card_eq_fintype_card]

def xy (z : ℕ × ℕ) : Coord | .left => z.1 | .right => z.2
theorem accept_iff (z : ℕ × ℕ) : acceptable (display P) z ↔ P.Admissible (xy z) := by
  unfold acceptable Ranking.Admissible
  rw [extent_display]
  constructor
  · rintro ⟨h,k⟩ s
    cases s with
    | left =>
      rcases h with h | ⟨u,hu,hk⟩
      · exact .inl h
      · obtain ⟨t,rfl⟩ := (mem_display P _).mp hu
        exact .inr ⟨t,hk⟩
    | right =>
      rcases k with h | ⟨u,hu,hk⟩
      · exact .inl h
      · obtain ⟨t,rfl⟩ := (mem_display P _).mp hu
        exact .inr ⟨t,hk⟩
  · intro h
    constructor
    · rcases h .left with e | ⟨t,hk⟩
      · exact .inl e
      · exact .inr ⟨_,(mem_display P _).mpr ⟨t,rfl⟩,hk⟩
    · rcases h .right with e | ⟨t,hk⟩
      · exact .inl e
      · exact .inr ⟨_,(mem_display P _).mpr ⟨t,rfl⟩,hk⟩

theorem step_display : display P.succ = step (display P) := by
  ext z
  rw [mem_display,step,Finset.mem_image]
  constructor
  · rintro ⟨v,rfl⟩
    let k := P.coords v
    let u := (k .left,k .right)
    have eq : xy u = k := by funext s; cases s <;> rfl
    refine ⟨u,(mem_raw ..).2 ((accept_iff ..).2 (eq.symm ▸ P.cut_admissible (rep v))),?_⟩
    rw [extent_display]; rfl
  · rintro ⟨u,hu,rfl⟩
    let c := xy u
    have hc := (accept_iff P u).mp ((mem_raw ..).mp hu)
    let v := point (P.game c) (P.game_good c)
    have h (s) : P.coords v s = c s := (P.coords_point _ s).trans (P.realize hc s)
    refine ⟨v,?_⟩
    rw [extent_display]
    change (code _ (P.coords v .left) (P.coords v .right),code _ (P.coords v .right) (P.coords v .left)) = _
    rw [h,h]; rfl

theorem displays (n : ℕ) : display (atDay n) = enumerate n := by
  induction n with
  | zero =>
    ext z
    rw [mem_display,enumerate,Finset.mem_singleton]
    constructor
    · rintro ⟨_,rfl⟩; rfl
    · rintro rfl
      exact ⟨point (.mk [] []) ⟨by simp [GameForm.bornBy],by simp [GameForm.IsHereditarilyTransitive]⟩,rfl⟩
  | succ n ih =>
    change display (atDay n).succ = step (enumerate n)
    rw [step_display,ih]

theorem day_card (n : ℕ) : Nat.card (Day n) = (enumerate n).card :=
  (card_display (atDay n)).symm.trans (congrArg Finset.card (displays n))

end
end HT.Diagram

namespace HT.Diagram

theorem card_day_three : Nat.card (Day 3) = 176 := by
  rw [day_card]
  decide +kernel

end HT.Diagram

namespace HT.Dedekind
open OMA.S_oeis_a260970
variable {α : Type*} [PartialOrder α]
def Inc (a b : α) := ¬ a ≤ b ∧ ¬ b ≤ a
instance [DecidableLE α] (a b : α) : Decidable (Inc a b) := by unfold Inc; infer_instance

def prune [DecidableLE α] (a : α) (l : List α) := l.filter (fun b => decide (Inc a b))
theorem mem_prune [DecidableLE α] {a z : α} {l : List α} : z ∈ prune a l ↔ z ∈ l ∧ Inc a z := by
  simp [prune]
def enumerate [DecidableLE α] : ℕ → List α → ℕ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, a :: l => enumerate k l + enumerate k (prune a l)

abbrev Families (l : List α) := {S : Set α // (∀ z ∈ S, z ∈ l) ∧ IsAntichain (· ≤ ·) S}
open scoped Classical
noncomputable section

def split [inst : DecidableLE α] (a : α) (l : List α) (ha : a ∉ l) :
    Families (a::l) ≃ Families l ⊕ Families (prune a l) := by
  classical
  let tail := @prune α _ inst a l
  let add (T : Families tail) : Families (a::l) := by
    refine ⟨insert a T.val,?_,?_⟩
    · intro z hz
      rcases (Set.mem_insert_iff.mp hz) with rfl | hz
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp (T.property.1 _ hz)).1
    · intro z hz w hw ne hle
      rcases Set.mem_insert_iff.mp hz with h | hz
      · subst z
        have hw' := (Set.mem_insert_iff.mp hw).resolve_left ne.symm
        have hi : Inc a w := of_decide_eq_true (List.mem_filter.mp (T.property.1 _ hw')).2
        exact hi.1 hle
      · rcases Set.mem_insert_iff.mp hw with h | hw
        · subst w
          have hi : Inc a z := of_decide_eq_true (List.mem_filter.mp (T.property.1 _ hz)).2
          exact hi.2 hle
        · exact T.property.2 hz hw ne hle
  let skip (S : Families l) : Families (a::l) :=
    ⟨S.val,fun z hz => List.mem_cons_of_mem _ (S.property.1 z hz), S.property.2⟩
  let f : Families l ⊕ Families tail → Families (a::l) := Sum.elim skip add
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · have absent (T : Families tail) : a ∉ T.val := fun h =>
      ha (List.mem_filter.mp (T.property.1 a h)).1
    intro u v eq
    rcases u with u | u <;> rcases v with v | v
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : Families (a::l) => t.val) eq))
    · have ee : u.val = insert a v.val := congrArg Subtype.val eq
      exact (ha (u.property.1 a (ee.symm ▸ Set.mem_insert a _))).elim
    · have ee : insert a u.val = v.val := congrArg Subtype.val eq
      exact (ha (v.property.1 a (ee ▸ Set.mem_insert a _))).elim
    · apply congrArg Sum.inr; apply Subtype.ext
      have ee : insert a u.val = insert a v.val := congrArg Subtype.val eq
      ext z
      by_cases e : z = a
      · subst z; simp [absent]
      · have hh := Set.ext_iff.mp ee z
        simpa [e] using hh
  · intro S
    by_cases h : a ∈ S.val
    · let T : Families tail := by
        refine ⟨S.val \ {a},?_,S.property.2.subset Set.sdiff_subset⟩
        intro z hz
        obtain ⟨hz,ne⟩ := hz
        have ne' : z ≠ a := ne
        exact List.mem_filter.mpr ⟨(List.mem_cons.mp (S.property.1 _ hz)).resolve_left ne',
          decide_eq_true (show Inc a z from ⟨S.property.2 h hz ne'.symm,S.property.2 hz h ne'⟩)⟩
      refine ⟨Sum.inr T,Subtype.ext ?_⟩
      change insert a (S.val \ {a}) = S.val
      ext z; by_cases he : z = a <;> simp [he,h]
    · refine ⟨Sum.inl ⟨S.val,fun z hz => (List.mem_cons.mp (S.property.1 z hz)).resolve_left
          (fun e => h (e ▸ hz)), S.property.2⟩,Subtype.ext rfl⟩

theorem count [Finite α] [inst : DecidableLE α] (k : ℕ) (l : List α) (len : l.length ≤ k) (h : l.Nodup) :
    Nat.card (Families l) = @enumerate α _ inst k l := by
  induction k generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    haveI : Unique (Families ([] : List α)) :=
      ⟨⟨⟨∅,by simp,IsAntichain.empty⟩⟩,fun S => Subtype.ext (Set.eq_empty_iff_forall_notMem.mpr
        (fun z hz => List.not_mem_nil (S.property.1 z hz)))⟩
    exact Nat.card_unique
  | succ k ih =>
    cases l with
    | nil => exact ih [] (by simp) (by simp) |>.trans (by cases k <;> rfl)
    | cons a l =>
      have hh := List.nodup_cons.mp h
      have hl : l.length ≤ k := by simpa using len
      rw [Nat.card_congr (split a l hh.1),Nat.card_sum,enumerate,ih l hl hh.2]
      exact congrArg _ (ih (prune a l) ((List.length_filter_le ..).trans hl) (hh.2.filter _))

end

def subsets4 : List (Finset (Fin 4)) := [∅,{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},
  {2,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}]
theorem dedekind_four : dedekindNumber 4 = 168 := by
  have allmem : ∀ t : Finset (Fin 4), t ∈ subsets4 := by decide +kernel
  let e : {A : Set (Finset (Fin 4)) // IsAntichain (· ⊆ ·) A} ≃ Families subsets4 :=
    Equiv.subtypeEquivRight (fun S => ⟨fun h => ⟨fun t _ => allmem t,h⟩,fun h => h.2⟩)
  unfold dedekindNumber
  rw [Nat.card_congr e, count 16 subsets4 (by decide +kernel) (by decide +kernel)]
  decide +kernel

end HT.Dedekind

namespace HT
open OMA.S_oeis_a260970

/-- The corrected count for every birthday cutoff, including the empty antichain. -/
theorem antichains_next_day (n : ℕ) :
    Nat.card {A : Set (Set GameForm) // A ⊆ HTGamesBornBy (n + 1) ∧ IsAntichain GameValue.le A} =
      2 ^ (Nat.card ↥(HTGamesBornBy n) + 2) - 2 := Ranking.formula n

theorem fourth_day :
    Nat.card {A : Set (Set GameForm) // A ⊆ HTGamesBornBy 4 ∧ IsAntichain GameValue.le A} =
      2 ^ 178 - 2 := by
  have h := antichains_next_day 3
  rw [show Nat.card ↥(HTGamesBornBy 3) = 176 from Diagram.card_day_three] at h
  exact h

theorem refutes_siegel : ¬ (∀ n : ℕ,
    Nat.card {A : Set (Set GameForm) // A ⊆ HTGamesBornBy n ∧ IsAntichain GameValue.le A} =
      2 ^ dedekindNumber n - 2) := by
  intro h
  have eq := h 4
  rw [fourth_day,Dedekind.dedekind_four] at eq
  exact (by decide +kernel : (2:ℕ)^178-2 ≠ 2^168-2) eq
end HT

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a260970.main) := HT.refutes_siegel
