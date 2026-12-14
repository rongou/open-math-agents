import OMAStatements.S_mo_361899
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Problem: mo-361899 (statement written in this run, statements/mo-361899.lean)
-- Credit: @julianibarz


namespace OMA.HexagonalPaths

def BallGood {V : Type} (a b : V → V) (good : V → Prop) : ℕ → V → Prop
  | 0, x => good x
  | n + 1, x => good x ∧ BallGood a b good n (a x) ∧ BallGood a b good n (b x)

theorem ballGood_self {V : Type} {a b : V → V} {good : V → Prop}
    {k : ℕ} {x : V} (h : BallGood a b good k x) : good x := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

structure CleanSuccessors {V : Type} (a b : V → V) where
  good : V → Prop
  next : V → V
  rank : V → ℕ
  outgoing : ∀ x, good x → next x = a x ∨ next x = b x
  incoming : ∀ x, good x → good (a (a x)) → good (b x) →
    next (a (a x)) = x ∨ next (b x) = x
  injective : ∀ x y, good x → good y → good (next x) → next x = next y → x = y
  increasing : ∀ x, good x → good (next x) → rank x < rank (next x)

theorem cross_step {V : Type} {a b : V → V}
    (ha : ∀ x, a (a (a x)) = x) (hb : ∀ x, b (b x) = x)
    (hd : ∀ x, a (a x) ≠ b x) (S : CleanSuccessors a b) {m : ℕ} {x : V}
    (h : BallGood a b S.good (m + 4) x) (hx : S.next x = b x) :
    let y := a (a (b x))
    BallGood a b S.good (m + 1) y ∧ S.next y = b y ∧ S.rank x < S.rank y := by
  let z := b x
  let w := a z
  let y := a w
  change BallGood a b S.good (m + 1) y ∧ S.next y = b y ∧ S.rank x < S.rank y
  have hzball : BallGood a b S.good (m + 3) z := h.2.2
  have hwball : BallGood a b S.good (m + 2) w := hzball.2.1
  have hyball : BallGood a b S.good (m + 1) y := hwball.2.1
  have gx := ballGood_self h
  have gz := ballGood_self hzball
  have gw := ballGood_self hwball
  have gy := ballGood_self hyball
  have gby := ballGood_self hyball.2.2
  have hxy : S.rank x < S.rank z := by
    have htarget : S.good (S.next x) := hx.symm ▸ gz
    simpa only [hx] using S.increasing x gx htarget
  have hz : S.next z = w := by
    rcases S.outgoing z gz with he | he
    · exact he
    · have hzback : S.next z = x := he.trans (hb x)
      have htarget : S.good (S.next z) := hzback.symm ▸ gx
      have hr := S.increasing z gz htarget
      rw [hzback] at hr
      omega
  have hy : S.next y = b y := by
    rcases S.outgoing y gy with he | he
    · have hnext : S.next y = z := he.trans (ha z)
      have htarget : S.good (S.next y) := hnext.symm ▸ gz
      have heq := S.injective y x gy gx htarget (hnext.trans hx.symm)
      exact (hd z (heq.trans (hb x).symm)).elim
    · exact he
  have hw : S.next w = y := by
    rcases S.outgoing w gw with he | he
    · exact he
    · have hprev : a (a y) = w := ha (a z)
      have hprevgood : S.good (a (a y)) := hprev.symm ▸ gw
      rcases S.incoming y gy hprevgood gby with hp | hp
      · rw [hprev] at hp
        have hno : y ≠ b w := by
          intro heq
          have hb₁ : b y = w := by rw [heq, hb]
          have hs : S.next y = w := hy.trans hb₁
          have htarget : S.good (S.next y) := hs.symm ▸ gw
          have hwy : S.next w = y := hp
          have htarget' : S.good (S.next w) := hwy.symm ▸ gy
          have hr₁ := S.increasing y gy htarget
          have hr₂ := S.increasing w gw htarget'
          rw [hs] at hr₁
          rw [hwy] at hr₂
          omega
        exact (hno (hp.symm.trans he)).elim
      · have htarget : S.good (S.next y) := hy.symm ▸ gby
        have htarget' : S.good (S.next (b y)) := hp.symm ▸ gy
        have hr₁ := S.increasing y gy htarget
        have hr₂ := S.increasing (b y) gby htarget'
        rw [hy] at hr₁
        rw [hp] at hr₂
        omega
  have hr₁ : S.rank z < S.rank w := by
    have htarget : S.good (S.next z) := hz.symm ▸ gw
    simpa only [hz] using S.increasing z gz htarget
  have hr₂ : S.rank w < S.rank y := by
    have htarget : S.good (S.next w) := hw.symm ▸ gy
    simpa only [hw] using S.increasing w gw htarget
  exact ⟨hyball, hy, by omega⟩


theorem ballGood_down {V : Type} {a b : V → V} {good : V → Prop} :
    ∀ (k : ℕ) (x : V), BallGood a b good (k + 1) x → BallGood a b good k x
  | 0, _, h => h.1
  | k + 1, _, h =>
      ⟨h.1, ballGood_down k _ h.2.1, ballGood_down k _ h.2.2⟩

theorem no_clean_ball {V : Type} {a b : V → V}
    (ha : ∀ x, a (a (a x)) = x) (hb : ∀ x, b (b x) = x)
    (hd : ∀ x, a (a x) ≠ b x)
    (hcycle : ∀ x, (fun v => a (a (b v)))^[6] x = x)
    (S : CleanSuccessors a b) (x : V) : ¬ BallGood a b S.good 21 x := by
  intro h
  have ha₁ : BallGood a b S.good 20 (a x) := h.2.1
  have ha₂ : BallGood a b S.good 19 (a (a x)) := ha₁.2.1
  have gx := ballGood_self h
  have ga₁ := ballGood_self ha₁
  have ga₂ := ballGood_self ha₂
  have hs : ∃ y, BallGood a b S.good 19 y ∧ S.next y = b y := by
    rcases S.outgoing x gx with e₀ | e₀
    · rcases S.outgoing (a x) ga₁ with e₁ | e₁
      · rcases S.outgoing (a (a x)) ga₂ with e₂ | e₂
        · have e₂' : S.next (a (a x)) = x := e₂.trans (ha x)
          have hr₀ := S.increasing x gx (e₀.symm ▸ ga₁)
          have hr₁ := S.increasing (a x) ga₁ (e₁.symm ▸ ga₂)
          have hr₂ := S.increasing (a (a x)) ga₂ (e₂'.symm ▸ gx)
          rw [e₀] at hr₀
          rw [e₁] at hr₁
          rw [e₂'] at hr₂
          omega
        · exact ⟨_, ha₂, e₂⟩
      · exact ⟨_, ballGood_down 19 _ ha₁, e₁⟩
    · exact ⟨x, ballGood_down 19 _ (ballGood_down 20 _ h), e₀⟩
  obtain ⟨y, h₀, e₀⟩ := hs
  let c := fun v => a (a (b v))
  obtain ⟨h1, e1, r1⟩ := cross_step ha hb hd S (x := y) (m := 15) h₀ e₀
  obtain ⟨h2, e2, r2⟩ := cross_step ha hb hd S (x := c (y)) (m := 12) h1 e1
  obtain ⟨h3, e3, r3⟩ := cross_step ha hb hd S (x := c (c (y))) (m := 9) h2 e2
  obtain ⟨h4, e4, r4⟩ := cross_step ha hb hd S (x := c (c (c (y)))) (m := 6) h3 e3
  obtain ⟨h5, e5, r5⟩ := cross_step ha hb hd S (x := c (c (c (c (y))))) (m := 3) h4 e4
  obtain ⟨h6, e6, r6⟩ := cross_step ha hb hd S (x := c (c (c (c (c (y)))))) (m := 0) h5 e5

  change S.rank (y) < S.rank (c (y)) at r1
  change S.rank (c (y)) < S.rank (c (c (y))) at r2
  change S.rank (c (c (y))) < S.rank (c (c (c (y)))) at r3
  change S.rank (c (c (c (y)))) < S.rank (c (c (c (c (y))))) at r4
  change S.rank (c (c (c (c (y))))) < S.rank (c (c (c (c (c (y)))))) at r5
  have hlast : c (c (c (c (c (c y))))) = y := hcycle y
  change S.rank (c (c (c (c (c y))))) < S.rank (c (c (c (c (c (c y)))))) at r6
  rw [hlast] at r6
  omega

end OMA.HexagonalPaths

namespace OMA.HexagonalPaths

def badBall {V : Type} [DecidableEq V] (a b : Equiv.Perm V) (bad : Finset V) :
    ℕ → Finset V
  | 0 => bad
  | k + 1 => bad ∪ ((badBall a b bad k).map a.symm.toEmbedding ∪
      (badBall a b bad k).map b.symm.toEmbedding)

theorem notMem_badBall {V : Type} [DecidableEq V] (a b : Equiv.Perm V) (bad : Finset V) :
    ∀ k x, x ∉ badBall a b bad k ↔ BallGood a b (fun v => v ∉ bad) k x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    simp [badBall, BallGood, ih, not_or, Finset.mem_map_equiv]

theorem card_badBall {V : Type} [DecidableEq V] (a b : Equiv.Perm V) (bad : Finset V) :
    ∀ k, (badBall a b bad k).card ≤ 3 ^ k * bad.card := by
  intro k
  induction k with
  | zero => simp [badBall]
  | succ k ih =>
    rw [badBall, pow_succ]
    have h₁ := Finset.card_union_le bad
      ((badBall a b bad k).map a.symm.toEmbedding ∪
        (badBall a b bad k).map b.symm.toEmbedding)
    have h₂ := Finset.card_union_le (badBall a b bad k |>.map a.symm.toEmbedding)
      (badBall a b bad k |>.map b.symm.toEmbedding)
    simp only [Finset.card_map] at h₂
    have hk : 1 ≤ (3 : ℕ) ^ k := Nat.one_le_pow k 3 (by decide)
    have h₃ := Nat.mul_le_mul_right bad.card hk
    rw [show 3 ^ k * 3 * bad.card = 3 ^ k * bad.card * 3 by ac_rfl]
    omega

theorem obstruction_bound {V : Type} [DecidableEq V] [Fintype V] (a b : Equiv.Perm V)
    (ha : ∀ x, a (a (a x)) = x) (hb : ∀ x, b (b x) = x) (hd : ∀ x, a (a x) ≠ b x)
    (hcycle : ∀ x, (fun v => a (a (b v)))^[6] x = x)
    (S : CleanSuccessors (a : V → V) (b : V → V)) (bad : Finset V)
    (hbad : ∀ x, S.good x ↔ x ∉ bad) : Fintype.card V ≤ 3 ^ 21 * bad.card := by
  have hg : S.good = fun x => x ∉ bad := funext (fun x => propext (hbad x))
  have hu : badBall a b bad 21 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    by_contra hx
    have hc := (notMem_badBall a b bad 21 x).mp hx
    rw [← hg] at hc
    exact no_clean_ball ha hb hd hcycle S x hc
  have hc := card_badBall a b bad 21
  rwa [hu, Finset.card_univ] at hc

end OMA.HexagonalPaths


namespace OMA.HexagonalPaths

abbrev Dart (m : ℕ) := ZMod m × ZMod m × Fin 3 × Bool

def turn {m : ℕ} : Dart m → Dart m
  | (x, y, i, s) => (x, y, i + 1, s)

def dx {m : ℕ} (i : Fin 3) : ZMod m := if i = 1 then 1 else 0
def dy {m : ℕ} (i : Fin 3) : ZMod m := if i = 2 then 1 else 0

def cross {m : ℕ} : Dart m → Dart m
  | (x, y, i, false) => (x + dx i, y + dy i, i, true)
  | (x, y, i, true) => (x - dx i, y - dy i, i, false)

def face {m : ℕ} (v : Dart m) := turn (turn (cross v))

def shift {m : ℕ} (d e : ZMod m) : Dart m → Dart m
  | (x, y, i, s) => (d + x, e + y, i, s)

def rotate {m : ℕ} : Dart m → Dart m
  | (x, y, i, s) => (-x - y + (if s then 1 else 0), x, i + 1, s)

def reflect {m : ℕ} : Dart m → Dart m
  | (x, y, i, s) => (-x, -y, i, !s)

theorem turn_three {m : ℕ} (v : Dart m) : turn (turn (turn v)) = v := by
  obtain ⟨x, y, i, s⟩ := v
  fin_cases i <;> rfl

theorem cross_two {m : ℕ} (v : Dart m) : cross (cross v) = v := by
  obtain ⟨x, y, i, s⟩ := v
  cases s <;> simp [cross]

theorem turn_twice_ne_cross {m : ℕ} (v : Dart m) : turn (turn v) ≠ cross v := by
  obtain ⟨x, y, i, s⟩ := v
  cases s <;> simp [turn, cross]

theorem turn_ne_self {m : ℕ} (v : Dart m) : turn v ≠ v := by
  obtain ⟨x, y, i, s⟩ := v
  fin_cases i <;> simp [turn, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]

theorem cross_ne_self {m : ℕ} (v : Dart m) : cross v ≠ v := by
  obtain ⟨x, y, i, s⟩ := v
  cases s <;> simp [cross]

theorem face_six {m : ℕ} (v : Dart m) : (face^[6]) v = v := by
  obtain ⟨x, y, i, s⟩ := v
  fin_cases i <;> cases s <;>
    simp [Function.iterate_succ_apply', face, turn, cross, dx, dy,
      show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] <;> abel <;> trivial

theorem shift_turn {m : ℕ} (d e : ZMod m) (v : Dart m) :
    shift d e (turn v) = turn (shift d e v) := by
  obtain ⟨x, y, i, s⟩ := v
  rfl

theorem shift_cross {m : ℕ} (d e : ZMod m) (v : Dart m) :
    shift d e (cross v) = cross (shift d e v) := by
  obtain ⟨x, y, i, s⟩ := v
  cases s <;> simp [shift, cross, add_assoc, add_sub_assoc]

theorem rotate_three {m : ℕ} (v : Dart m) : rotate (rotate (rotate v)) = v := by
  obtain ⟨x, y, i, s⟩ := v
  fin_cases i <;> cases s <;>
    simp [rotate, show (0 : Fin 3) + 1 = 1 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] <;> abel <;> trivial

theorem rotate_turn {m : ℕ} (v : Dart m) : rotate (turn v) = turn (rotate v) := by
  obtain ⟨x, y, i, s⟩ := v
  rfl

theorem rotate_cross {m : ℕ} (v : Dart m) : rotate (cross v) = cross (rotate v) := by
  obtain ⟨x, y, i, s⟩ := v
  fin_cases i <;> cases s <;>
    simp [rotate, cross, dx, dy, show (0 : Fin 3) + 1 = 1 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] <;> abel <;> trivial

theorem reflect_two {m : ℕ} (v : Dart m) : reflect (reflect v) = v := by
  obtain ⟨x, y, i, s⟩ := v
  simp [reflect]

theorem reflect_turn {m : ℕ} (v : Dart m) : reflect (turn v) = turn (reflect v) := by
  obtain ⟨x, y, i, s⟩ := v
  rfl

theorem reflect_cross {m : ℕ} (v : Dart m) : reflect (cross v) = cross (reflect v) := by
  obtain ⟨x, y, i, s⟩ := v
  cases s <;> simp [reflect, cross] <;> abel <;> trivial

theorem closed_contains_every_dart {m : ℕ} [NeZero m] {T : Set (Dart m)}
    (ha : ∀ x ∈ T, turn x ∈ T) (hb : ∀ x ∈ T, cross x ∈ T)
    (hT : T.Nonempty) : T = Set.univ := by
  obtain ⟨⟨x, y, i, s⟩, hstart⟩ := hT
  have base : ∃ u v : ZMod m, (u, v, 0, false) ∈ T := by
    have aux : ∃ u v : ZMod m, (u, v, 0, s) ∈ T := by
      fin_cases i
      · exact ⟨_, _, hstart⟩
      · exact ⟨_, _, ha _ (ha _ hstart)⟩
      · exact ⟨_, _, ha _ hstart⟩
    obtain ⟨u, v, huv⟩ := aux
    cases s
    · exact ⟨u, v, huv⟩
    · refine ⟨u, v, ?_⟩
      simpa [cross, dx, dy] using hb _ huv
  have step_x (u v : ZMod m) (h : (u, v, 0, false) ∈ T) : (u + 1, v, 0, false) ∈ T := by
    have he := hb _ (ha _ (ha _ (hb _ (ha _ h))))
    simpa [turn, cross, dx, dy, show (0 : Fin 3) + 1 = 1 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] using he
  have step_y (u v : ZMod m) (h : (u, v, 0, false) ∈ T) : (u, v + 1, 0, false) ∈ T := by
    have he := hb _ (ha _ (hb _ (ha _ (ha _ h))))
    simpa [turn, cross, dx, dy, show (0 : Fin 3) + 1 = 1 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] using he
  obtain ⟨u, v, huv⟩ := base
  have hx (k : ℕ) : (u + (k : ZMod m), v, 0, false) ∈ T := by
    induction k with
    | zero => simpa using huv
    | succ k ih => simpa [Nat.cast_succ, add_assoc] using step_x _ _ ih
  have hxy (x' : ZMod m) (k : ℕ) : (x', v + (k : ZMod m), 0, false) ∈ T := by
    induction k with
    | zero =>
      simpa [ZMod.natCast_zmod_val, add_sub_cancel] using hx (x' - u).val
    | succ k ih => simpa [Nat.cast_succ, add_assoc] using step_y _ _ ih
  have hxy' (x' y' : ZMod m) : (x', y', 0, false) ∈ T := by
    simpa [ZMod.natCast_zmod_val, add_sub_cancel] using hxy x' (y' - v).val
  apply Set.eq_univ_of_forall
  rintro ⟨u', v', i', s'⟩
  have hs' : (u', v', 0, s') ∈ T := by
    cases s'
    · exact hxy' _ _
    · simpa [cross, dx, dy] using hb _ (hxy' u' v')
  fin_cases i'
  · exact hs'
  · exact ha _ hs'
  · exact ha _ (ha _ hs')

end OMA.HexagonalPaths


open OMA.S_mo_361899
open scoped BigOperators

private theorem sum_insert_length_le {α : Type} [DecidableEq α]
    (S : Finset (List α)) (p : List α) :
    (∑ q ∈ insert p S, q.length) ≤ p.length + ∑ q ∈ S, q.length := by
  by_cases hp : p ∈ S
  · rw [Finset.insert_eq_of_mem hp]
    omega
  · rw [Finset.sum_insert hp]

private theorem duplicate_of_excess {n : ℕ} (S : Finset (List (Fin n)))
    (hn : n < ∑ p ∈ S, p.length)
    (hp : ∀ p ∈ S, p.Nodup)
    (hc : ∀ v : Fin n, ∃ p ∈ S, v ∈ p) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ v, v ∈ p ∧ v ∈ q := by
  by_contra! h
  have hd : (S : Set (List (Fin n))).PairwiseDisjoint List.toFinset := by
    intro p hp' q hq' hpq
    change Disjoint p.toFinset q.toFinset
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact h p hp' q hq' hpq v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hv')
  have hu : S.biUnion List.toFinset = Finset.univ := by
    ext v
    simpa using hc v
  have he := Finset.card_biUnion hd
  rw [hu] at he
  simp only [Finset.card_univ, Fintype.card_fin] at he
  have he' : (∑ p ∈ S, p.toFinset.card) = ∑ p ∈ S, p.length := by
    apply Finset.sum_congr rfl
    intro p hp'
    exact List.toFinset_card_of_nodup (hp p hp')
  omega

-- The natural-number budget combines the path count and the total vertex count.
theorem split_duplicates {n : ℕ} {E : Arcs n}
    (S : Finset (List (Fin n))) (hp : ∀ p ∈ S, p.Nodup ∧ p.IsChain E)
    (hc : ∀ v : Fin n, ∃ p ∈ S, v ∈ p) :
    ∃ T : Finset (List (Fin n)), (∀ p ∈ T, DirectedPath E p) ∧
      (∀ v : Fin n, ∃ p ∈ T, v ∈ p) ∧ (∑ p ∈ T, p.length) ≤ n ∧
      T.card + (∑ p ∈ T, p.length) ≤ S.card + ∑ p ∈ S, p.length := by
  generalize hk : (∑ p ∈ S, p.length) = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hk' : k ≤ n
    · let T := S.erase []
      have hT : (∑ p ∈ T, p.length) = k := by
        by_cases hm : [] ∈ S
        · simpa [T, hk] using Finset.sum_erase_add S List.length hm
        · simpa [T, Finset.erase_eq_of_notMem hm] using hk
      refine ⟨T, ?_, ?_, hT.le.trans hk', ?_⟩
      · intro p hp'
        have hm := Finset.mem_erase.mp hp'
        exact ⟨hm.1, hp p hm.2⟩
      · intro v
        obtain ⟨p, hp', hv⟩ := hc v
        have hn : p ≠ [] := by
          rintro rfl
          simp at hv
        exact ⟨p, Finset.mem_erase.mpr ⟨hn, hp'⟩, hv⟩
      · rw [hT]
        exact Nat.add_le_add_right (Finset.card_erase_le) _
    · have hn : n < ∑ p ∈ S, p.length := by omega
      obtain ⟨p, hp', q, hq, hpq, v, hvp, hvq⟩ :=
        duplicate_of_excess S hn (fun p hp' => (hp p hp').1) hc
      obtain ⟨l, r, hpr⟩ := List.mem_iff_append.mp hvp
      let U := S.erase p
      let S' := insert l (insert r U)
      have hlr : l.length + r.length + 1 = p.length := by simp [hpr]; omega
      have hErase : (∑ a ∈ U, a.length) + p.length = k := by
        rw [← hk]
        exact Finset.sum_erase_add S List.length hp'
      have hEraseCard : U.card + 1 = S.card := Finset.card_erase_add_one hp'
      have hSum : (∑ a ∈ S', a.length) ≤ l.length + (r.length + ∑ a ∈ U, a.length) :=
        (sum_insert_length_le (insert r U) l).trans
          (Nat.add_le_add_left (sum_insert_length_le U r) _)
      have hCard : S'.card ≤ U.card + 2 := by
        have h₁ := Finset.card_insert_le l (insert r U)
        have h₂ := Finset.card_insert_le r U
        change (insert l (insert r U)).card ≤ U.card + 2
        omega
      have hPath : ∀ a ∈ S', a.Nodup ∧ a.IsChain E := by
        have hpNodup := (hp p hp').1
        have hpChain := (hp p hp').2
        rw [hpr] at hpNodup hpChain
        have hNd := List.nodup_append'.mp hpNodup
        intro a ha
        simp only [S', Finset.mem_insert] at ha
        rcases ha with rfl | rfl | ha
        · exact ⟨hNd.1, hpChain.left_of_append⟩
        · exact ⟨(List.nodup_cons.mp hNd.2.1).2, hpChain.right_of_append.tail⟩
        · exact hp a (Finset.mem_erase.mp ha).2
      have hCov : ∀ w : Fin n, ∃ a ∈ S', w ∈ a := by
        intro w
        obtain ⟨a, ha, hw⟩ := hc w
        by_cases hap : a = p
        · subst a
          rw [hpr, List.mem_append, List.mem_cons] at hw
          rcases hw with hw | rfl | hw
          · exact ⟨l, by simp [S'], hw⟩
          · exact ⟨q, by simp [S', U, hq, Ne.symm hpq], hvq⟩
          · exact ⟨r, by simp [S'], hw⟩
        · exact ⟨a, by simp [S', U, ha, hap], hw⟩
      obtain ⟨T, ht, hct, hnt, hcost⟩ :=
        ih (∑ a ∈ S', a.length) (by omega) S' hPath hCov rfl
      exact ⟨T, ht, hct, hnt, by omega⟩


namespace OMA.HexagonalPaths

open OMA.S_mo_361899

def advance {P : Type} {len : P → ℕ} (o : Σ p : P, Fin (len p)) :
    Σ p : P, Fin (len p) :=
  ⟨o.1, ⟨min (o.2.val + 1) (len o.1 - 1), by have := o.2.isLt; omega⟩⟩

def retreat {P : Type} {len : P → ℕ} (o : Σ p : P, Fin (len p)) :
    Σ p : P, Fin (len p) :=
  ⟨o.1, ⟨o.2.val - 1, by have := o.2.isLt; omega⟩⟩

theorem retreat_advance {P : Type} {len : P → ℕ} (o : Σ p : P, Fin (len p))
    (h : o.2.val + 1 < len o.1) : retreat (advance o) = o := by
  obtain ⟨p, i⟩ := o
  apply congrArg (Sigma.mk p)
  apply Fin.ext
  change min (i.val + 1) (len p - 1) - 1 = i.val
  change i.val + 1 < len p at h
  omega

theorem advance_retreat {P : Type} {len : P → ℕ} (o : Σ p : P, Fin (len p))
    (h : 0 < o.2.val) : advance (retreat o) = o := by
  obtain ⟨p, i⟩ := o
  apply congrArg (Sigma.mk p)
  apply Fin.ext
  have := i.isLt
  change min (i.val - 1 + 1) (len p - 1) = i.val
  change 0 < i.val at h
  omega

theorem partition_clean {n : ℕ} (a b : Equiv.Perm (Fin n))
    (ha : ∀ x, a (a (a x)) = x) (hb : ∀ x, b (b x) = x)
    (S : Finset (List (Fin n)))
    (hp : ∀ p ∈ S, DirectedPath (fun x y => y = a x ∨ y = b x) p)
    (hc : ∀ v : Fin n, ∃ p ∈ S, v ∈ p)
    (hlen : (∑ p ∈ S, p.length) ≤ n) :
    ∃ (C : CleanSuccessors (a : Fin n → Fin n) (b : Fin n → Fin n)) (bad : Finset (Fin n)),
      (∀ x, C.good x ↔ x ∉ bad) ∧ bad.card ≤ 2 * S.card := by
  classical
  let P := { p : List (Fin n) // p ∈ S }
  let len : P → ℕ := fun p => p.val.length
  let Occ := Σ p : P, Fin (len p)
  let value : Occ → Fin n := fun o => o.1.val.get o.2
  have hsurj : Function.Surjective value := by
    intro v
    obtain ⟨p, hps, hv⟩ := hc v
    obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp hv
    exact ⟨⟨⟨p, hps⟩, ⟨i, hi⟩⟩, hi'⟩
  have hcard : Fintype.card Occ = ∑ p ∈ S, p.length := by
    change Fintype.card (Σ p : P, Fin (len p)) = _
    simp [Fintype.card_sigma, P, len, Finset.sum_attach]
  let e : Occ ≃ Fin n := Equiv.ofBijective value (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨hsurj, ?_⟩
    have h := Fintype.card_le_of_surjective value hsurj
    rw [Fintype.card_fin] at h ⊢
    omega)
  let good (x : Fin n) : Prop := 0 < (e.symm x).2.val ∧ (e.symm x).2.val + 1 < len (e.symm x).1
  let next := fun x => e (advance (e.symm x))
  let prev := fun x => e (retreat (e.symm x))
  have adj (o : Occ) (h : o.2.val + 1 < len o.1) : e (advance o) = a (e o) ∨ e (advance o) = b (e o) := by
    obtain ⟨p, i⟩ := o
    change i.val + 1 < len p at h
    have hmin : min (i.val + 1) (len p - 1) = i.val + 1 := by omega
    have hchain := List.isChain_iff_getElem.mp (hp p.val p.property).2.2 i.val h
    simpa [e, value, advance, hmin, List.get_eq_getElem] using hchain
  have above (x : Fin n) (hx : good x) : (e.symm x).2.val < (e.symm (next x)).2.val := by
    change (e.symm x).2.val < (e.symm (e (advance (e.symm x)))).2.val
    rw [Equiv.symm_apply_apply]
    change (e.symm x).2.val <
      min ((e.symm x).2.val + 1) (len (e.symm x).1 - 1)
    have h := hx.2
    omega
  have hPred (x : Fin n) (hx : good x) : next (prev x) = x := by
    change e (advance (e.symm (e (retreat (e.symm x))))) = x
    rw [Equiv.symm_apply_apply, advance_retreat _ hx.1, Equiv.apply_symm_apply]
  let first (p : P) : Fin n := e ⟨p, ⟨0, List.length_pos_of_ne_nil (hp p.val p.property).1⟩⟩
  let last (p : P) : Fin n :=
    e ⟨p, ⟨len p - 1, by have := List.length_pos_of_ne_nil (hp p.val p.property).1; dsimp [len]; omega⟩⟩
  let bad : Finset (Fin n) := (Finset.univ.image first) ∪ (Finset.univ.image last)
  refine ⟨⟨good, next, fun x => (e.symm x).2.val, ?_, ?_, ?_, fun x hx _ => above x hx⟩, bad, ?_, ?_⟩
  · intro x hx
    simpa [next] using adj (e.symm x) hx.2
  · intro x hx _ _
    have h := (e.symm x).2.isLt
    have hh : (retreat (e.symm x)).2.val + 1 < len (retreat (e.symm x)).1 := by
      have hh' := hx.1
      change (e.symm x).2.val - 1 + 1 < len (e.symm x).1
      omega
    have h' := adj (retreat (e.symm x)) hh
    have hh'' : e (advance (retreat (e.symm x))) = x := by
      rw [advance_retreat _ hx.1, Equiv.apply_symm_apply]
    rw [hh''] at h'
    rcases h' with he | he
    · left
      change x = a (prev x) at he
      have hpre : a (a x) = prev x := (congrArg (fun y => a (a y)) he).trans (ha _)
      rw [hpre]
      exact hPred x hx
    · right
      change x = b (prev x) at he
      have hpre : b x = prev x := (congrArg b he).trans (hb _)
      rw [hpre]
      exact hPred x hx
  · intro x y hx hy _ hxy
    have h := congrArg (retreat ∘ e.symm) hxy
    simp [next, Function.comp_def, retreat_advance _ hx.2, retreat_advance _ hy.2] at h
    exact h
  · intro x
    simp only [bad, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    obtain ⟨p, i, hpi⟩ : ∃ p i, e.symm x = ⟨p, i⟩ := ⟨_, _, rfl⟩
    have hi := i.isLt
    constructor
    · intro hx hx'
      have hx₀ := hx.1
      have hx₁ := hx.2
      rw [hpi] at hx₀ hx₁
      change 0 < i.val at hx₀
      change i.val + 1 < len p at hx₁
      rcases hx' with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hEq := congrArg e.symm hq
        simp only [first, Equiv.symm_apply_apply, hpi] at hEq
        have hval := congrArg (fun o : Occ => o.2.val) hEq
        change 0 = i.val at hval
        omega
      · have hEq := congrArg e.symm hq
        simp only [last, Equiv.symm_apply_apply, hpi] at hEq
        have hval := congrArg (fun o : Occ => o.2.val) hEq
        have hf := congrArg (fun o : Occ => len o.1) hEq
        change len q - 1 = i.val at hval
        change len q = len p at hf
        omega
    · intro hbad
      change 0 < (e.symm x).2.val ∧ (e.symm x).2.val + 1 < len (e.symm x).1
      rw [hpi]
      push_neg at hbad
      constructor
      · change 0 < i.val
        by_contra! hzero
        apply hbad.1 p
        apply e.symm.injective
        simp only [first, Equiv.symm_apply_apply, hpi]
        apply congrArg (Sigma.mk p)
        apply Fin.ext
        change 0 = i.val
        omega
      · change i.val + 1 < len p
        by_contra! hfinal
        apply hbad.2 p
        apply e.symm.injective
        simp only [last, Equiv.symm_apply_apply, hpi]
        apply congrArg (Sigma.mk p)
        apply Fin.ext
        change len p - 1 = i.val
        omega
  · calc
      bad.card ≤ (Finset.univ.image first).card + (Finset.univ.image last).card :=
        Finset.card_union_le _ _
      _ ≤ Fintype.card P + Fintype.card P := by
        simpa using Nat.add_le_add (Finset.card_image_le (s := Finset.univ) (f := first))
          (Finset.card_image_le (s := Finset.univ) (f := last))
      _ = 2 * S.card := by simp [P, two_mul]

end OMA.HexagonalPaths


namespace OMA.HexagonalPaths

def turnPerm (m : ℕ) : Equiv.Perm (Dart m) where
  toFun := turn
  invFun := fun x => turn (turn x)
  left_inv := turn_three
  right_inv := turn_three

def crossPerm (m : ℕ) : Equiv.Perm (Dart m) where
  toFun := cross
  invFun := cross
  left_inv := cross_two
  right_inv := cross_two

def shiftPerm {m : ℕ} (d e : ZMod m) : Equiv.Perm (Dart m) where
  toFun := shift d e
  invFun := shift (-d) (-e)
  left_inv := by rintro ⟨x, y, i, s⟩; simp [shift] <;> abel <;> trivial
  right_inv := by rintro ⟨x, y, i, s⟩; simp [shift] <;> abel <;> trivial

def rotatePerm (m : ℕ) : Equiv.Perm (Dart m) where
  toFun := rotate
  invFun := fun x => rotate (rotate x)
  left_inv := rotate_three
  right_inv := rotate_three

def reflectPerm (m : ℕ) : Equiv.Perm (Dart m) where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_two
  right_inv := reflect_two

theorem dart_transitive {m : ℕ} (u v : Dart m) :
    ∃ g : Equiv.Perm (Dart m), g u = v ∧
      (∀ x, g (turn x) = turn (g x)) ∧ (∀ x, g (cross x) = cross (g x)) := by
  let root : Dart m := (0, 0, 0, false)
  have reaches (v : Dart m) : ∃ g : Equiv.Perm (Dart m), g root = v ∧
      (∀ x, g (turn x) = turn (g x)) ∧ (∀ x, g (cross x) = cross (g x)) := by
    obtain ⟨x, y, i, s⟩ := v
    let r := rotatePerm m
    let f := reflectPerm m
    have flag : ∃ h : Equiv.Perm (Dart m), h root = (0, 0, i, false) ∧
        (∀ x, h (turn x) = turn (h x)) ∧ (∀ x, h (cross x) = cross (h x)) := by
      fin_cases i
      · exact ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl⟩
      · exact ⟨r, by simp [r, rotatePerm, rotate, root] <;> rfl, rotate_turn, rotate_cross⟩
      · refine ⟨r.trans r, ?_, ?_, ?_⟩
        · simp [r, rotatePerm, rotate, root] <;> rfl
        · intro z; simp only [Equiv.trans_apply, r, rotatePerm, Equiv.coe_fn_mk, rotate_turn]
        · intro z; simp only [Equiv.trans_apply, r, rotatePerm, Equiv.coe_fn_mk, rotate_cross]
    obtain ⟨h, hh, ht, hc⟩ := flag
    let k := if s then h.trans f else h
    have hk : k root = (0, 0, i, s) := by
      cases s <;> simp [k, hh, f, reflectPerm, reflect]
    have hkt z : k (turn z) = turn (k z) := by
      cases s <;> simp [k, ht, f, reflectPerm, reflect_turn]
    have hkc z : k (cross z) = cross (k z) := by
      cases s <;> simp [k, hc, f, reflectPerm, reflect_cross]
    refine ⟨k.trans (shiftPerm x y), ?_, ?_, ?_⟩
    · simp [hk, shiftPerm, shift]
    · intro z; simp [shiftPerm, hkt, shift_turn]
    · intro z; simp [shiftPerm, hkc, shift_cross]
  obtain ⟨p, hp, hpa, hpb⟩ := reaches u
  obtain ⟨q, hq, hqa, hqb⟩ := reaches v
  refine ⟨p.symm.trans q, ?_, ?_, ?_⟩
  · simpa [← hp] using hq
  · intro x
    simp only [Equiv.trans_apply, ← hqa]
    congr 1
    apply p.injective
    simp [hpa]
  · intro x
    simp only [Equiv.trans_apply, ← hqb]
    congr 1
    apply p.injective
    simp [hpb]

open OMA.S_mo_361899

theorem hexagonal_cover_impossible {m : ℕ} [NeZero m] {n : ℕ} (e : Dart m ≃ Fin n)
    (hn : 0 < n) (hlog : 4 * (3 : ℝ) ^ 21 ≤ (Real.log n) ^ 4)
    (assumeCover : ∀ E : Arcs n, (∀ v, ¬ E v v) → WeaklyConnected E → VertexTransitive E →
      ∃ S : Finset (List (Fin n)), (∀ p ∈ S, DirectedPath E p) ∧
        (∀ v : Fin n, ∃ p ∈ S, v ∈ p) ∧ (S.card : ℝ) < n / (Real.log n) ^ 4 ∧
        ((∑ p ∈ S, p.length : ℕ) : ℝ) < (1 + 1 / (Real.log n) ^ 4) * n) : False := by
  classical
  let a : Equiv.Perm (Fin n) := (e.symm.trans (turnPerm m)).trans e
  let b : Equiv.Perm (Fin n) := (e.symm.trans (crossPerm m)).trans e
  let E : Arcs n := fun x y => y = a x ∨ y = b x
  have ha x : a (a (a x)) = x := by simp [a, turnPerm, turn_three]
  have hb x : b (b x) = x := by simp [b, crossPerm, cross_two]
  have hd x : a (a x) ≠ b x := by simpa [a, b, turnPerm, crossPerm] using turn_twice_ne_cross (e.symm x)
  have hf x : (fun v => a (a (b v)))^[6] x = x := by
    simpa [Function.iterate_succ_apply', a, b, face, turnPerm, crossPerm] using
      congrArg e (face_six (e.symm x))
  have hloop (x : Fin n) : ¬ E x x := by
    have ht := turn_ne_self (e.symm x)
    have hc := cross_ne_self (e.symm x)
    rintro (h | h)
    · apply ht
      apply e.injective
      simpa [a, turnPerm] using h.symm
    · apply hc
      apply e.injective
      simpa [b, crossPerm] using h.symm
  have hconn : WeaklyConnected E := by
    intro T hT hne
    by_contra hx
    let U : Set (Dart m) := fun x => e x ∈ T
    have hu : U = Set.univ := by
      apply closed_contains_every_dart
      · intro x hx'
        by_contra h
        exact hx ⟨e x, hx', e (turn x), h, Or.inl (Or.inl (by simp [a, turnPerm]))⟩
      · intro x hx'
        by_contra h
        exact hx ⟨e x, hx', e (cross x), h, Or.inl (Or.inr (by simp [b, crossPerm]))⟩
      · obtain ⟨x, hx'⟩ := hT
        refine ⟨e.symm x, ?_⟩
        change e (e.symm x) ∈ T
        rwa [Equiv.apply_symm_apply]
    apply hne
    apply Finset.eq_univ_of_forall
    intro x
    have hs : e.symm x ∈ U := hu.symm ▸ Set.mem_univ _
    change e (e.symm x) ∈ T at hs
    rwa [Equiv.apply_symm_apply] at hs
  have htrans : VertexTransitive E := by
    intro x y
    obtain ⟨g, hg, hga, hgb⟩ := dart_transitive (e.symm x) (e.symm y)
    refine ⟨(e.symm.trans g).trans e, by simp [hg], ?_⟩
    intro i j
    simp only [E, a, b, turnPerm, crossPerm, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.apply_eq_iff_eq, ← hga, ← hgb]
    constructor
    · rintro (h | h)
      · exact Or.inl (by simpa using congrArg e h)
      · exact Or.inr (by simpa using congrArg e h)
    · rintro (h | h)
      · exact Or.inl (by simpa using congrArg e.symm h)
      · exact Or.inr (by simpa using congrArg e.symm h)
  obtain ⟨S, hp, hc, hk, hl⟩ := assumeCover E hloop hconn htrans
  obtain ⟨T, htp, htc, htlen, hcost⟩ :=
    split_duplicates S (fun p hm => (hp p hm).2) hc
  obtain ⟨C, bad, hbad, hcard⟩ := partition_clean a b ha hb T htp htc htlen
  have hn₁ := obstruction_bound a b ha hb hd hf C bad hbad
  have hlower : n ≤ ∑ p ∈ T, p.length := by
    have hU : T.biUnion List.toFinset = Finset.univ := by
      ext v
      simpa using htc v
    have hN := Finset.card_biUnion_le (s := T) (t := List.toFinset)
    rw [hU, Finset.card_univ, Fintype.card_fin] at hN
    apply hN.trans
    apply Finset.sum_le_sum
    intro p hm
    exact (List.toFinset_card_of_nodup (htp p hm).2.1).le
  have hL : (∑ p ∈ T, p.length) = n := le_antisymm htlen hlower
  rw [hL] at hcost
  have hcostR : (T.card : ℝ) + n ≤ S.card + ((∑ p ∈ S, p.length : ℕ) : ℝ) := by
    exact_mod_cast hcost
  rw [Fintype.card_fin] at hn₁
  have hnR : (n : ℝ) ≤ 3 ^ 21 * (2 * (T.card : ℝ)) := by
    exact_mod_cast (hn₁.trans (Nat.mul_le_mul_left _ hcard))
  have hdiv : (T.card : ℝ) < 2 * n / (Real.log n) ^ 4 := by
    rw [mul_div_assoc]
    linarith [hl.trans_eq (by simp only [div_eq_mul_inv]; ring : (1 + 1 / (Real.log n) ^ 4) * n = n + n / (Real.log n) ^ 4)]
  have hpos : (0 : ℝ) < (Real.log n) ^ 4 := lt_of_lt_of_le (by positivity) hlog
  have hdiv' := (lt_div_iff₀ hpos).mp hdiv
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)
  norm_num at hnR hmul
  nlinarith

end OMA.HexagonalPaths

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361899.main) := by
  rintro ⟨N, hN⟩
  let A : ℝ := 4 * 3 ^ 21
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (Real.exp A))
  have hmN : N < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm)
  have hm0 : 0 < m := by omega
  letI : NeZero m := ⟨hm0.ne'⟩
  let n := Fintype.card (OMA.HexagonalPaths.Dart m)
  have hn : n = m * m * 3 * 2 := by simp [n, OMA.HexagonalPaths.Dart, Fintype.card_prod, ZMod.card] <;> ac_rfl
  have hmn : m ≤ n := by
    rw [hn]
    have h : m * 1 ≤ m * m := Nat.mul_le_mul_left m hm0
    omega
  have he : Real.exp A < (n : ℝ) :=
    (lt_of_le_of_lt (le_max_right _ _) hm).trans_le (by exact_mod_cast hmn)
  have hl := Real.log_lt_log (Real.exp_pos A) he
  rw [Real.log_exp] at hl
  have hA : 1 ≤ A := by norm_num [A]
  have hlog : 4 * (3 : ℝ) ^ 21 ≤ (Real.log n) ^ 4 := by
    have h₀ : (1 : ℝ) ≤ Real.log n := hA.trans hl.le
    have h₁ : Real.log n ≤ (Real.log n) ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ h₀ (show 1 ≤ (4 : ℕ) by decide)
    exact hl.le.trans h₁
  exact OMA.HexagonalPaths.hexagonal_cover_impossible (Fintype.equivFin _) (hm0.trans_le hmn)
    hlog (hN n (hmN.trans_le hmn))

