import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @longvvy
/-!
A least-used edge in a vertex-transitive cubic graph of girth twelve.
Count dodecagons with a specified incoming and outgoing edge. If two
single-edge detours touch, the antipode of each detour is accessible
through the central edge. This gives an injection between turns. Equality
forces a third path to each antipode, from which we build a 16-cycle.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Dodecagon
variable {V : Type} {G : SimpleGraph V}

abbrev Ring12 (V : Type) := Fin 12 → V

structure Good (G : SimpleGraph V) (c : Ring12 V) : Prop where
  inj : Injective c
  step : ∀ i, G.Adj (c i) (c (i+1))

def Girth (G : SimpleGraph V) := ∀ n : ℕ, 3 ≤ n → n < 12 → ¬cycleGraph n ⊑ G

lemma makeCycle {n : ℕ} [NeZero n] (c : Fin n → V) (hi : Injective c)
    (hs : ∀ i, G.Adj (c i) (c (i+1))) : cycleGraph n ⊑ G := by
  refine ⟨{ toHom := {toFun := c, map_rel' := ?_}, injective' := hi }⟩
  intro i j hij
  obtain _|_|n := n
  · exact (NeZero.ne 0 rfl).elim
  · exact (hij.ne (Fin.ext (by omega : i.val=j.val))).elim
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hs j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hs i

structure Path (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop where
  step : ∀ i, i < n → G.Adj (p i) (p (i+1))
  nb : ∀ i, i+1 < n → p i ≠ p (i+2)

lemma Path.ne (hg : Girth G) {n : ℕ} {p : ℕ → V} (hp : Path G p n)
    (hn : 0 < n) (h : n < 12) : p 0 ≠ p n := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro he
    have h3 : 3 ≤ n := by
      by_contra! hh
      interval_cases n
      · exact (hp.step 0 (by decide)).ne he
      · exact hp.nb 0 (by decide) he
    have : NeZero n := ⟨by omega⟩
    have hdiff (i j : Fin n) (hij : i.val < j.val) : p i.val ≠ p j.val := by
      have hq : Path G (fun k => p (i.val+k)) (j.val-i.val) := by
        constructor
        · intro k hk
          exact hp.step (i.val+k) (by omega)
        · intro k hk
          exact hp.nb (i.val+k) (by omega)
      simpa only [Nat.add_zero, Nat.add_sub_of_le hij.le] using
        ih _ (by omega) hq (by omega) (by omega)
    apply hg n h3 h
    apply makeCycle (fun i => p i.val)
    · intro i j hij
      rcases lt_trichotomy i.val j.val with hlt|heq|hgt
      · exact (hdiff i j hlt hij).elim
      · exact Fin.ext heq
      · exact (hdiff j i hgt hij.symm).elim
    · intro i
      have ht := hp.step i.val i.isLt
      rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)]
      by_cases hc : i.val + 1 < n
      · rwa [Nat.mod_eq_of_lt hc]
      · have hh : i.val+1=n := by omega
        rw [hh, Nat.mod_self, he]
        rwa [hh] at ht

lemma Path.fork (hg : Girth G) {p q : ℕ → V} {m n : ℕ}
    (hp : Path G p m) (hq : Path G q n) (h0 : p 0 = q 0)
    (hd : p 1 ≠ q 1) (hm : 0 < m) (hn : 0 < n) (hl : m+n < 12) : p m ≠ q n := by
  let f := fun i => if i < m then p (m-i) else q (i-m)
  have h1 (i) (hi : i ≤ m) : f i = p (m-i) := by
    rcases hi.eq_or_lt with rfl|hh
    · simp [f,h0]
    · simp [f,hh]
  have h2 (i) (hi : m ≤ i) : f i = q (i-m) := by simp [f, not_lt.mpr hi]
  have hf : Path G f (m+n) := by
    constructor
    · intro i hi
      by_cases h : i < m
      · rw [h1 i h.le, h1 (i+1) h, show m-i = m-(i+1)+1 by omega]
        exact (hp.step _ (by omega)).symm
      · rw [h2 i (by omega), h2 (i+1) (by omega), show i+1-m=i-m+1 by omega]
        exact hq.step _ (by omega)
    · intro i hi
      by_cases h : i+2 ≤ m
      · rw [h1 i (by omega), h1 (i+2) h, show m-i = m-(i+2)+2 by omega]
        exact (hp.nb _ (by omega)).symm
      by_cases h' : m ≤ i
      · rw [h2 i h', h2 (i+2) (by omega), show i+2-m=i-m+2 by omega]
        exact hq.nb _ (by omega)
      rw [h1 i (by omega), h2 (i+2) (by omega), show m-i=1 by omega, show i+2-m=1 by omega]
      exact hd
  simpa only [h1 0 (by omega), h2 (m+n) (by omega), Nat.sub_zero, Nat.add_sub_cancel_left]
    using hf.ne hg (by omega) hl

def flip (c : Ring12 V) : Ring12 V := fun i => c (-i)
def shift (c : Ring12 V) : Ring12 V := fun i => c (i+1)
def rev (c : Ring12 V) : Ring12 V := fun i => c (1-i)
lemma Good.flip {c : Ring12 V} (h : Good G c) : Good G (flip c) := by
  refine ⟨h.inj.comp neg_injective, fun i => ?_⟩
  simpa [Dodecagon.flip, neg_add, add_comm, add_left_comm, add_assoc] using (h.step (-(i+1))).symm
lemma Good.shift {c : Ring12 V} (h : Good G c) : Good G (shift c) :=
  ⟨h.inj.comp (add_left_injective 1), fun i => h.step (i+1)⟩
lemma Good.rev {c : Ring12 V} (h : Good G c) : Good G (rev c) := by
  unfold Dodecagon.rev
  simp_rw [sub_eq_neg_add]
  exact h.shift.flip
lemma Good.path {c : Ring12 V} (h : Good G c) (n : ℕ) :
    Path G (fun i => c (i : Fin 12)) n := by
  constructor
  · intro i _
    simpa using h.step (i : Fin 12)
  · intro i _ he
    have := h.inj he
    have hne : ∀ t : Fin 12, t ≠ t + 2 := by decide
    exact hne (i : Fin 12) (by simpa using this)

variable {a b c : Ring12 V}

lemma Good.apart (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 ≠ b 1) (i j : Fin 12)
    (hi : i ≠ 0) (hj : j ≠ 0) (hl : i.val+j.val < 12) : a i ≠ b j := by
  have h := Path.fork hg (ha.path i.val) (hb.path j.val) (by simpa) (by simpa)
    (by omega) (by omega) hl
  simpa using h

lemma Good.separate (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 ≠ b 2) (h11 : a 11 ≠ b 11)
    (i j : Fin 12) (he : a i = b j) : i = 0 ∨ i = 1 := by
  by_contra! hi
  have hj : j ≠ 0 ∧ j ≠ 1 := by
    constructor
    · rintro rfl
      exact hi.1 (ha.inj (he.trans h0.symm))
    · rintro rfl
      exact hi.2 (ha.inj (he.trans h1.symm))
  by_cases h : i.val + j.val < 14
  · have hh : ∀ i j : Fin 12, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → i.val+j.val < 14 →
        i-1 ≠ 0 ∧ j-1 ≠ 0 ∧ (i-1).val+(j-1).val < 12 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hi.2 hj.1 hj.2 h
    exact ha.shift.apart hb.shift hg h1 h2 (i-1) (j-1) h3 h4 h5 (by simpa [Dodecagon.shift] using he)
  · have hh : ∀ i j : Fin 12, i ≠ 0 → j ≠ 0 → 14 ≤ i.val+j.val →
        -i ≠ 0 ∧ -j ≠ 0 ∧ (-i).val+(-j).val < 12 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hj.1 (by omega)
    exact ha.flip.apart hb.flip hg h0 h11 (-i) (-j) h3 h4 h5 (by simpa [Dodecagon.flip] using he)

lemma shortRing {n : ℕ} [NeZero n] (hg : Girth G) (f : Fin n → V)
    (hs : ∀ i, G.Adj (f i) (f (i+1))) (ht : ∀ i, f i ≠ f (i+2))
    (hl : ∀ i j : Fin n, i ≠ j → (j-i).val < 12 ∨ (i-j).val < 12) : Injective f := by
  have aux (i j : Fin n) (hne : i ≠ j) (h : (j-i).val < 12) : f i ≠ f j := by
    have hp : Path G (fun k => f (i + (k : Fin n))) (j-i).val := by
      constructor
      · intro k _
        simpa [add_assoc] using hs (i+k)
      · intro k _
        simpa [add_assoc] using ht (i+k)
    have hpos : 0 < (j-i).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
    simpa [add_comm i] using hp.ne hg hpos h
  intro i j he
  by_contra hn
  rcases hl i j hn with h|h
  · exact aux i j hn h he
  · exact aux j i (Ne.symm hn) h he.symm

def join6 (a b : Ring12 V) : Ring12 V := fun i =>
  if i.val ≤ 6 then a i else b (11-i)

lemma splice (hg : Girth G) (ha : Good G a) (hb : Good G b)
    (he : G.Adj (a 0) (b 0)) (hn : a 1 ≠ b 0) (hm : b 1 ≠ a 0)
    (h6 : a 6 = b 5) (hd : a 5 ≠ b 4) : Good G (join6 a b) := by
  have hs : ∀ i, G.Adj (join6 a b i) (join6 a b (i+1)) := by
    intro i
    fin_cases i
    · exact ha.step 0
    · exact ha.step 1
    · exact ha.step 2
    · exact ha.step 3
    · exact ha.step 4
    · exact ha.step 5
    · change G.Adj (a 6) (b 4)
      rw [h6]
      exact (hb.step 4).symm
    · exact (hb.step 3).symm
    · exact (hb.step 2).symm
    · exact (hb.step 1).symm
    · exact (hb.step 0).symm
    · exact he.symm
  refine ⟨shortRing hg _ hs ?_ (by decide), hs⟩
  intro i
  fin_cases i
  · exact ha.inj.ne (by decide : (0 : Fin 12) ≠ 2)
  · exact ha.inj.ne (by decide : (1 : Fin 12) ≠ 3)
  · exact ha.inj.ne (by decide : (2 : Fin 12) ≠ 4)
  · exact ha.inj.ne (by decide : (3 : Fin 12) ≠ 5)
  · exact ha.inj.ne (by decide : (4 : Fin 12) ≠ 6)
  · exact hd
  · change a 6 ≠ b 3
    rw [h6]
    exact hb.inj.ne (by decide : (5 : Fin 12) ≠ 3)
  · exact hb.inj.ne (by decide : (4 : Fin 12) ≠ 2)
  · exact hb.inj.ne (by decide : (3 : Fin 12) ≠ 1)
  · exact hb.inj.ne (by decide : (2 : Fin 12) ≠ 0)
  · exact hm
  · exact hn.symm

lemma far (hg : Girth G) (ha : Good G a) (hb : Good G b)
    (he : G.Adj (a 0) (b 0)) (hn : a 1 ≠ b 0) (hm : b 1 ≠ a 0)
    (i j : Fin 12) (hi : i ≠ 0) (hl : i.val+j.val < 11) : a i ≠ b j := by
  let p : ℕ → V := fun k => if k = 0 then a 0 else b ((k-1 : ℕ) : Fin 12)
  have hs (k : ℕ) : p (k+1) = b (k : Fin 12) := by simp [p]
  have hp : Path G p (j.val+1) := by
    constructor
    · rintro (_|k) _
      · exact he
      rw [hs,hs]
      simpa using hb.step (k : Fin 12)
    · rintro (_|k) _
      · exact hm.symm
      rw [hs,hs]
      exact (hb.path (k+2)).nb k (by omega)
  have hh := Path.fork hg (ha.path i.val) hp (by simp [p]) (by simpa [p] using hn)
    (by omega) (by omega) (by omega)
  rw [hs] at hh
  simpa using hh

-- The cyclic order follows the clean-chain construction of the R2 reduction.
abbrev Tag := Fin 12 ⊕ (Fin 10 ⊕ Fin 10)
def order : Fin 32 → Tag :=
  ![.inl 0, .inr (.inl 9), .inr (.inl 8), .inr (.inl 7), .inr (.inl 6), .inr (.inl 5), .inr (.inl 4), .inr (.inl 3), .inr (.inl 2), .inr (.inl 1), .inr (.inl 0),
    .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10,
    .inr (.inr 0), .inr (.inr 1), .inr (.inr 2), .inr (.inr 3), .inr (.inr 4), .inr (.inr 5), .inr (.inr 6), .inr (.inr 7), .inr (.inr 8), .inr (.inr 9), .inl 11]

def inner (i : Fin 10) : Fin 12 := ⟨i.val+2, by omega⟩
def put (c a b : Ring12 V) : Tag → V
  | .inl i => c i
  | .inr (.inl i) => a (inner i)
  | .inr (.inr i) => b (inner i)

set_option maxRecDepth 20000 in
lemma order_inj : Injective order := by decide

lemma chain (hc : Good G c) (ha : Good G a) (hb : Good G b)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
    (hb0 : b 0 = c 11) (hb1 : b 1 = c 10)
    (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
    (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
    (hab : ∀ i j, a i ≠ b j) : cycleGraph 32 ⊑ G := by
  have hii : Injective inner := by decide
  have hi : ∀ i : Fin 10, ¬(inner i = 0 ∨ inner i = 1) := by decide
  have hin : Injective (put c a b) := by
    rintro (i|i|i) (j|j|j) h
    · exact congrArg Sum.inl (hc.inj h)
    · exact (hi j (hac _ _ h.symm)).elim
    · exact (hi j (hbc _ _ h.symm)).elim
    · exact (hi i (hac _ _ h)).elim
    · exact congrArg (fun k => Sum.inr (Sum.inl k)) (hii (ha.inj h))
    · exact (hab _ _ h).elim
    · exact (hi i (hbc _ _ h)).elim
    · exact (hab _ _ h.symm).elim
    · exact congrArg (fun k => Sum.inr (Sum.inr k)) (hii (hb.inj h))
  apply makeCycle _ (hin.comp order_inj)
  intro i
  fin_cases i
  · change G.Adj (c 0) (a 11)
    rw [← ha0]
    exact (ha.step 11).symm
  · exact (ha.step 10).symm
  · exact (ha.step 9).symm
  · exact (ha.step 8).symm
  · exact (ha.step 7).symm
  · exact (ha.step 6).symm
  · exact (ha.step 5).symm
  · exact (ha.step 4).symm
  · exact (ha.step 3).symm
  · exact (ha.step 2).symm
  · change G.Adj (a 2) (c 1)
    rw [← ha1]
    exact (ha.step 1).symm
  · exact hc.step 1
  · exact hc.step 2
  · exact hc.step 3
  · exact hc.step 4
  · exact hc.step 5
  · exact hc.step 6
  · exact hc.step 7
  · exact hc.step 8
  · exact hc.step 9
  · change G.Adj (c 10) (b 2)
    rw [← hb1]
    exact hb.step 1
  · exact hb.step 2
  · exact hb.step 3
  · exact hb.step 4
  · exact hb.step 5
  · exact hb.step 6
  · exact hb.step 7
  · exact hb.step 8
  · exact hb.step 9
  · exact hb.step 10
  · change G.Adj (b 11) (c 11)
    rw [← hb0]
    exact hb.step 11
  · exact hc.step 11

variable [Fintype V] [DecidableRel G.Adj]

lemma three (hd : ∀ v, G.degree v = 3) {x u v w z : V}
    (hu : G.Adj x u) (hv : G.Adj x v) (hw : G.Adj x w) (hz : G.Adj x z)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : z = u ∨ z = v ∨ z = w := by
  have h : ({u,v,w} : Finset V) = G.neighborFinset x := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hu, hv, hw]
    · rw [G.card_neighborFinset_eq_degree, hd]
      simp [huv, huw, hvw]
  have hh : z ∈ ({u,v,w} : Finset V) := h.symm ▸ (G.mem_neighborFinset x z).mpr hz
  simpa using hh

lemma fourth (hd : ∀ v, G.degree v = 3) {x u v : V}
    (hu : G.Adj x u) (hv : G.Adj x v) (hne : u ≠ v) :
    ∃ w, G.Adj x w ∧ u ≠ w ∧ v ≠ w := by
  by_contra! hn
  have h : G.neighborFinset x ⊆ ({u,v} : Finset V) := by
    intro z hz
    by_cases hh : u = z
    · simp [hh]
    · simp [hn z ((G.mem_neighborFinset x z).mp hz) hh]
  have := card_le_card h
  rw [G.card_neighborFinset_eq_degree, hd] at this
  simp [hne] at this

def Orient (G : SimpleGraph V) (a : Ring12 V) (y : V) :=
  Good G a ∧ a 1 ≠ y ∧ a 11 ≠ y

lemma near {y : V} (ha : Orient G a y) (i : Fin 12) :
    ∃ d : Ring12 V, ∃ j : Fin 12, Orient G d y ∧ d 0 = a 0 ∧
      d 6 = a 6 ∧ d j = a i ∧ j.val ≤ 6 := by
  by_cases h : i.val ≤ 6
  · exact ⟨a,i,ha,rfl,rfl,rfl,h⟩
  · exact ⟨flip a,-i,⟨ha.1.flip,ha.2.2,ha.2.1⟩,rfl,rfl,
      congrArg a (neg_neg i), (by decide : ∀ t : Fin 12, ¬t.val ≤ 6 → (-t).val ≤ 6) i h⟩

lemma far' (hg : Girth G) (ha : Orient G a (b 0)) (hb : Orient G b (a 0))
    (he : G.Adj (a 0) (b 0)) (i j : Fin 12) (hl : i.val+j.val < 11) : a i ≠ b j := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      exact he.ne
    · exact (far hg hb.1 ha.1 he.symm hb.2.1 ha.2.1 j 0 hj (by omega)).symm
  exact far hg ha.1 hb.1 he ha.2.1 hb.2.1 i j hi hl

lemma meet (hg : Girth G) (hd : ∀ v, G.degree v = 3)
    (ha : Orient G a (b 0)) (hb : Orient G b (a 0))
    (he : G.Adj (a 0) (b 0)) (i j : Fin 12) (h : a i = b j) :
    ∃ d : Ring12 V, Orient G d (a 0) ∧ d 0 = b 0 ∧ a 6 = d 5 := by
  obtain ⟨u,k,hu,hu0,hu6,hui,hk⟩ := near ha i
  obtain ⟨v,l,hv,hv0,hv6,hvj,hl⟩ := near hb j
  have hkl : u k = v l := hui.trans (h.trans hvj.symm)
  have hF : ∀ (m n : Fin 12), m.val+n.val < 11 → u m ≠ v n :=
    far' hg (by rw [hv0]; exact hu) (by rw [hu0]; exact hv) (by rw [hu0,hv0]; exact he)
  have hF' : ∀ (m n : Fin 12), m.val+n.val < 11 → u m ≠ flip v n :=
    far' hg (by change Orient G u (v 0); rw [hv0]; exact hu)
      (by rw [hu0]; exact ⟨hv.1.flip,hv.2.2,hv.2.1⟩)
      (by change G.Adj (u 0) (v 0); rw [hu0,hv0]; exact he)
  have hsum : 11 ≤ k.val+l.val := le_of_not_gt fun hh => hF _ _ hh hkl
  have cases' : k = 6 ∧ l = 5 ∨ (k = 5 ∨ k = 6) ∧ l = 6 := by omega
  rcases cases' with ⟨rfl,rfl⟩|⟨hk',rfl⟩
  · exact ⟨v,hv,hv0,hu6.symm.trans hkl⟩
  have hv5 : G.Adj (u k) (v 5) := hkl.symm ▸ (hv.1.step 5).symm
  have hv7 : G.Adj (u k) (v 7) := hkl.symm ▸ hv.1.step 6
  have hh (p q : Fin 12) (hp : G.Adj (u k) (u p)) (hq : G.Adj (u k) (u q))
      (hpq : p ≠ q) (hpl : p.val ≤ 5) : u q = v 5 ∨ u q = v 7 := by
    have hr := three hd hv5 hv7 hp hq (hv.1.inj.ne (by decide))
      (Ne.symm (hF p 5 (by omega))) (Ne.symm (hF' p 5 (by omega)))
    rcases hr with h5|h7|hpe
    · exact Or.inl h5
    · exact Or.inr h7
    · exact (hpq (hu.1.inj hpe.symm)).elim
  rcases hk' with rfl|rfl
  · rcases hh 4 6 (hu.1.step 4).symm (hu.1.step 5) (by decide) (by decide) with h5|h7
    · exact ⟨v,hv,hv0,hu6.symm.trans h5⟩
    · exact ⟨flip v,⟨hv.1.flip,hv.2.2,hv.2.1⟩,hv0,hu6.symm.trans h7⟩
  · rcases hh 5 7 (hu.1.step 5).symm (hu.1.step 6) (by decide) (by decide) with h5|h7
    · exact False.elim (far' hg (a := flip u) (b := v) (by rw [hv0]; exact ⟨hu.1.flip,hu.2.2,hu.2.1⟩)
        (by change Orient G v (u 0); rwa [hu0]) (by change G.Adj (u 0) (v 0); rwa [hu0,hv0]) 5 5 (by decide) h5)
    · exact False.elim (far' hg (a := flip u) (b := flip v)
        (by change Orient G (flip u) (v 0); rw [hv0]; exact ⟨hu.1.flip,hu.2.2,hu.2.1⟩)
        (by change Orient G (flip v) (u 0); rw [hu0]; exact ⟨hv.1.flip,hv.2.2,hv.2.1⟩)
        (by change G.Adj (u 0) (v 0); rwa [hu0,hv0]) 5 5 (by decide) h7)

-- Oriented dodecagons based at x, with successively one and two ports fixed.
variable (G) in
noncomputable def base (x : V) : Finset (Ring12 V) :=
  univ.filter fun c => Good G c ∧ c 0 = x
variable (G) in
noncomputable def side (x u : V) := (base G x).filter fun c => c 1 = u
variable (G) in
noncomputable def turn (x u v : V) := (side G x u).filter fun c => c 11 = v

variable {x y u v w : V}
lemma mb : c ∈ base G x ↔ Good G c ∧ c 0 = x := by simp [base]
lemma ms : c ∈ side G x u ↔ Good G c ∧ c 0 = x ∧ c 1 = u := by
  simp [side,mb,and_assoc]
lemma mt : c ∈ turn G x u v ↔ Good G c ∧ c 0 = x ∧ c 1 = u ∧ c 11 = v := by
  simp [turn,ms,and_assoc]

lemma symmetricTurn (x u v : V) : (turn G x u v).card = (turn G x v u).card := by
  have aux (r s : V) : (turn G x r s).card ≤ (turn G x s r).card := by
    apply card_le_card_of_injOn flip
    · intro c hc
      obtain ⟨h,h0,h1,h11⟩ := mt.mp hc
      exact mt.mpr ⟨h.flip,h0,h11,h1⟩
    · intro a _ b _ he
      funext i
      simpa [flip] using congrFun he (-i)
  exact le_antisymm (aux u v) (aux v u)

lemma symmetricSide (x u : V) : (side G x u).card = (side G u x).card := by
  have aux (r s : V) : (side G r s).card ≤ (side G s r).card := by
    apply card_le_card_of_injOn rev
    · intro c hc
      obtain ⟨h,h0,h1⟩ := ms.mp hc
      exact ms.mpr ⟨h.rev,h1,h0⟩
    · intro a _ b _ he
      funext i
      simpa [rev] using congrFun he (1-i)
  exact le_antisymm (aux x u) (aux u x)

lemma uniform (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (x y : V) :
    (base G x).card = (base G y).card := by
  have aux (x y : V) : (base G x).card ≤ (base G y).card := by
    obtain ⟨g,rfl⟩ := ht x y
    apply card_le_card_of_injOn (fun c => g ∘ c)
    · intro c hc
      obtain ⟨h,he⟩ := mb.mp hc
      exact mb.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
        congrArg g he⟩
    · intro a _ b _ he
      exact funext fun i => g.injective (congrFun he i)
  exact le_antisymm (aux x y) (aux y x)

structure Star (G : SimpleGraph V) (x y u v : V) : Prop where
  e : G.Adj x y
  f : G.Adj x u
  g : G.Adj x v
  ne1 : y ≠ u
  ne2 : y ≠ v
  ne3 : u ≠ v

lemma Star.sw (h : Star G x y u v) : Star G x y v u :=
  ⟨h.e,h.g,h.f,h.ne2,h.ne1,h.ne3.symm⟩
lemma Star.tr (h : Star G x y u v) : Star G x u y v :=
  ⟨h.f,h.e,h.g,h.ne1.symm,h.ne3,h.ne2⟩

lemma Star.split (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (side G x y).card = (turn G x y u).card + (turn G x y v).card := by
  have he : side G x y = turn G x y u ∪ turn G x y v := by
    ext c
    rw [ms, mem_union, mt, mt]
    constructor
    · rintro ⟨hc,h0,h1⟩
      have adj : G.Adj x (c 11) := by rw [← h0]; exact (hc.step 11).symm
      rcases three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3 with hy|hu|hv
      · exact (hc.inj.ne (by decide : (11 : Fin 12) ≠ 1) (hy.trans h1.symm)).elim
      · exact Or.inl ⟨hc,h0,h1,hu⟩
      · exact Or.inr ⟨hc,h0,h1,hv⟩
    · tauto
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb =>
    h.ne3 ((mt.mp ha).2.2.2.symm.trans (mt.mp hb).2.2.2)

lemma Star.total (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (base G x).card = 2 * ((side G x y).card + (turn G x u v).card) := by
  have he : base G x = side G x y ∪ (side G x u ∪ side G x v) := by
    ext c
    simp only [mb, mem_union, ms]
    constructor
    · rintro ⟨hc,h0⟩
      have adj : G.Adj x (c 1) := by rw [← h0]; exact hc.step 0
      have := three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3
      tauto
    · tauto
  have dd (r s : V) (hne : r ≠ s) : Disjoint (side G x r) (side G x s) :=
    disjoint_left.mpr fun _ ha hb => hne ((ms.mp ha).2.2.symm.trans (ms.mp hb).2.2)
  rw [he,card_union_of_disjoint (disjoint_union_right.mpr ⟨dd y u h.ne1,dd y v h.ne2⟩),
    card_union_of_disjoint (dd u v h.ne3),h.tr.split hd,h.sw.tr.split hd,h.split hd,
    symmetricTurn x u y, symmetricTurn x v y, symmetricTurn x v u]
  omega

def Least (G : SimpleGraph V) [Fintype V] (x y : V) :=
  ∀ i j, G.Adj i j → (side G x y).card ≤ (side G i j).card

lemma Least.symm (h : Least G x y) : Least G y x := by
  intro i j hij
  rw [symmetricSide]
  exact h i j hij

lemma biggest (hd : ∀ v, G.degree v = 3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (h : Star G x y u v) (hl : Least G x y) {t r s p : V} (h' : Star G t r s p) :
    (turn G t s p).card ≤ (turn G x u v).card := by
  have := uniform ht x t
  rw [h.total hd,h'.total hd] at this
  have := hl t r h'.e
  omega

-- At a port u next to the least-used edge, both continuations must occur
-- among the cycles omitting y, with the possible exception of an empty turn.
lemma detour (hd : ∀ v, G.degree v = 3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (h : Star G x y u v) (hl : Least G x y) (hc : c ∈ turn G x u y) :
    ∃ a ∈ turn G x u v, a 2 ≠ c 2 := by
  by_contra! hall
  obtain ⟨hc',h0,h1,hlast⟩ := mt.mp hc
  have hu : G.Adj u (c 2) := by rw [← h1]; exact hc'.step 1
  have hn : x ≠ c 2 := by rw [← h0]; exact hc'.inj.ne (by decide)
  obtain ⟨t,hat,htx,ht2⟩ := fourth hd h.f.symm hu hn
  have hstar : Star G u t x (c 2) := ⟨hat,h.f.symm,hu,htx.symm,ht2.symm,hn⟩
  have bound := biggest hd ht h hl hstar
  have le : (insert c (turn G x u v)).card ≤ (turn G u x (c 2)).card := by
    apply card_le_card_of_injOn rev
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact mt.mpr ⟨hc'.rev,h1,h0,rfl⟩
      · obtain ⟨ha',ha0,ha1,_⟩ := mt.mp ha
        exact mt.mpr ⟨ha'.rev,ha1,ha0,hall a ha⟩
    · intro a _ b _ he
      funext i
      simpa [rev] using congrFun he (1-i)
  have hn : c ∉ turn G x u v := fun hh => h.ne2 (hlast.symm.trans (mt.mp hh).2.2.2)
  rw [card_insert_of_notMem hn] at le
  omega

structure Setup (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  cubic : ∀ v, G.degree v = 3
  vt : ∀ x y, ∃ g : G ≃g G, g x = y
  girth : Girth G
  no32 : ¬ cycleGraph 32 ⊑ G

lemma orientOf (h : Star G x y u v) (ha : a ∈ turn G x u v) : Orient G a y := by
  obtain ⟨ha',_,h1,h11⟩ := mt.mp ha
  exact ⟨ha',h1 ▸ h.ne1.symm, h11 ▸ h.ne2.symm⟩

lemma bridge (S : Setup G) (h : Star G x y u v) (hl : Least G x y)
    (hc : c ∈ turn G x u y) (ha : a ∈ turn G x u v) (hne : a 2 ≠ c 2) :
    ∃ d : Ring12 V, Orient G d x ∧ d 0 = y ∧ a 6 = d 5 := by
  obtain ⟨hc',h0,h1,h11⟩ := mt.mp hc
  obtain ⟨ha',ha0,ha1,ha11⟩ := mt.mp ha
  have hf : G.Adj y (c 10) := by rw [← h11]; exact (hc'.step 10).symm
  have hf' : x ≠ c 10 := by rw [← h0]; exact hc'.inj.ne (by decide)
  obtain ⟨z,hz,hzx,hz10⟩ := fourth S.cubic h.e.symm hf hf'
  have h' : Star G y x (c 10) z := ⟨h.e.symm,hf,hz,hf',hzx,hz10⟩
  let r := shift (flip c)
  have hr : r ∈ turn G y (c 10) x := mt.mpr ⟨hc'.flip.shift,h11,rfl,h0⟩
  obtain ⟨b,hb,hb2⟩ := detour S.cubic S.vt h' hl.symm hr
  obtain ⟨hb',hb0,hb1,hb11⟩ := mt.mp hb
  have hac := ha'.separate hc' S.girth (ha0.trans h0.symm) (ha1.trans h1.symm) hne
    (by rw [ha11,h11]; exact h.ne2.symm)
  have hbr := hb'.separate hc'.flip.shift S.girth (hb0.trans h11.symm) hb1 hb2
    (show b 11 ≠ c 0 by rw [hb11,h0]; exact hzx.symm)
  have hbc (i j : Fin 12) (he : b i = c j) : i = 0 ∨ i = 1 := by
    apply hbr i (-j-1)
    simpa [shift,flip] using he
  have hinter : ∃ i j, a i = b j := by
    by_contra! hn
    exact S.no32 (chain hc' ha' hb' (ha0.trans h0.symm) (ha1.trans h1.symm)
      (hb0.trans h11.symm) hb1 hac hbc hn)
  obtain ⟨i,j,hij⟩ := hinter
  obtain ⟨d,hd,hd0,h6⟩ := meet S.girth S.cubic
    (a := a) (b := b) (hb0.symm ▸ orientOf h ha) (ha0.symm ▸ orientOf h' hb)
    (by rw [ha0,hb0]; exact h.e) i j hij
  exact ⟨d,ha0 ▸ hd,hd0.trans hb0,h6⟩

lemma fromBridge (S : Setup G) (h : Star G x y u v)
    (ha : a ∈ turn G x u v) (hd : Orient G b x) (hb : b 0 = y) (he : a 6 = b 5) :
    ∃ c ∈ turn G x u y, c 2 = a 2 ∧ c 6 = a 6 := by
  obtain ⟨ha',ha0,ha1,ha11⟩ := mt.mp ha
  have hxy : G.Adj (a 0) (b 0) := by rw [ha0,hb]; exact h.e
  have hn : a 1 ≠ b 0 := by rw [ha1,hb]; exact h.ne1.symm
  have hm : b 1 ≠ a 0 := by rw [ha0]; exact hd.2.1
  have h54 := far S.girth ha' hd.1 hxy hn hm 5 4 (by decide) (by decide)
  have hj := splice S.girth ha' hd.1 hxy hn hm he h54
  exact ⟨join6 a b,mt.mpr ⟨hj,ha0,ha1,hb⟩,rfl,rfl⟩

lemma across (S : Setup G) (h : Star G x y u v) (hl : Least G x y)
    (hc : (turn G x u y).Nonempty) (ha : a ∈ turn G x u v) :
    ∃ d : Ring12 V, Orient G d x ∧ d 0 = y ∧ a 6 = d 5 := by
  obtain ⟨c,hc⟩ := hc
  by_cases hne : a 2 = c 2
  · obtain ⟨b,hb,hb2⟩ := detour S.cubic S.vt h hl hc
    obtain ⟨d,hd,h0,h6⟩ := bridge S h hl hc hb hb2
    obtain ⟨e,he,he2,_⟩ := fromBridge S h hb hd h0 h6
    exact bridge S h hl he ha (by rw [hne,he2]; exact hb2.symm)
  exact bridge S h hl hc ha hne

lemma both (S : Setup G) (h : Star G x y u v) (hl : Least G x y)
    (hc : (turn G x u y).Nonempty) : (turn G x v y).Nonempty := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨b,hb,hb2⟩ := detour S.cubic S.vt h hl hc
  obtain ⟨d,hd,h0,h6⟩ := bridge S h hl hc hb hb2
  obtain ⟨hb',hb0,hb1,hb11⟩ := mt.mp hb
  have ht : flip b ∈ turn G x v u := mt.mpr ⟨hb'.flip,hb0,hb11,hb1⟩
  obtain ⟨e,he,_⟩ := fromBridge S h.sw ht hd h0 h6
  exact ⟨e,he⟩

-- A geodesic of length at most five is uniquely determined by its ends.
lemma sameArm (hg : Girth G) (ha : Good G a) (hb : Good G b)
    (h1 : a 1 = b 1) (h6 : a 6 = b 6) :
    a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 ∧ a 5 = b 5 := by
  have h2 : a 2 = b 2 := by
    by_contra hn
    exact ha.shift.apart hb.shift hg h1 hn 5 5 (by decide) (by decide) (by decide) h6
  have h3 : a 3 = b 3 := by
    by_contra hn
    exact ha.shift.shift.apart hb.shift.shift hg h2 hn 4 4 (by decide) (by decide) (by decide) h6
  have h4 : a 4 = b 4 := by
    by_contra hn
    exact ha.shift.shift.shift.apart hb.shift.shift.shift hg h3 hn 3 3 (by decide) (by decide) (by decide) h6
  have h5 : a 5 = b 5 := by
    by_contra hn
    exact ha.shift.shift.shift.shift.apart hb.shift.shift.shift.shift hg h4 hn 2 2 (by decide) (by decide) (by decide) h6
  exact ⟨h2,h3,h4,h5⟩

noncomputable def ends (G : SimpleGraph V) [Fintype V] (x u v : V) :=
  (turn G x u v).image (fun c => c 6)

lemma sizeEnds (hg : Girth G) (x u v : V) :
    (ends G x u v).card = (turn G x u v).card := by
  apply card_image_of_injOn
  intro a ha b hb h6
  obtain ⟨ha',ha0,ha1,ha11⟩ := mt.mp ha
  obtain ⟨hb',hb0,hb1,hb11⟩ := mt.mp hb
  have h0 := ha0.trans hb0.symm
  have h1 := ha1.trans hb1.symm
  have h11 := ha11.trans hb11.symm
  obtain ⟨h2,h3,h4,h5⟩ := sameArm hg ha' hb' h1 h6
  obtain ⟨h10,h9,h8,h7⟩ := sameArm hg ha'.flip hb'.flip h11 h6
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11

lemma balance (S : Setup G) (h : Star G x y u v) (hl : Least G x y)
    (hc : (turn G x u y).Nonempty) : ends G x u v = ends G x u y := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨d,hd,h0,h6⟩ := across S h hl hc ha
    obtain ⟨e,he,_,he6⟩ := fromBridge S h ha hd h0 h6
    exact mem_image.mpr ⟨e,he,he6⟩
  · rw [sizeEnds S.girth, sizeEnds S.girth]
    exact biggest S.cubic S.vt h hl h.sw.tr.sw

lemma side_le_of_map {x y : V} (g : G ≃g G) :
    (side G x y).card ≤ (side G (g x) (g y)).card := by
  apply card_le_card_of_injOn (fun c => g ∘ c)
  · intro c hc
    obtain ⟨h,h0,h1⟩ := ms.mp hc
    exact ms.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
      congrArg g h0,congrArg g h1⟩
  · intro a _ b _ he
    exact funext fun i => g.injective (congrFun he i)

lemma minAt (S : Setup G) (x : V) : ∃ y, G.Adj x y ∧ Least G x y := by
  have hpos : (G.neighborFinset x).Nonempty := by
    rw [← card_pos, G.card_neighborFinset_eq_degree, S.cubic]
    decide
  obtain ⟨y,hy,hmin⟩ := exists_min_image (G.neighborFinset x)
    (fun z => (side G x z).card) hpos
  refine ⟨y,(G.mem_neighborFinset x y).mp hy,?_⟩
  intro i j hij
  obtain ⟨g,hg⟩ := S.vt i x
  have h2 := side_le_of_map (x := g i) (y := g j) g.symm
  have h3 : G.Adj (g i) (g j) := g.map_rel_iff.mpr hij
  rw [hg] at h3
  refine (hmin (g j) ((G.mem_neighborFinset x (g j)).mpr h3)).trans ?_
  rw [← hg]
  simpa using h2

lemma everyLeast (S : Setup G) (used : ∀ x y, G.Adj x y → (side G x y).Nonempty)
    (had : G.Adj x y) : Least G x y := by
  obtain ⟨t,ht,hl⟩ := minAt S x
  by_cases hty : t = y
  · exact hty ▸ hl
  obtain ⟨z,hz,htz,hyz⟩ := fourth S.cubic ht had hty
  have h : Star G x t y z := ⟨ht,had,hz,hty,htz,hyz⟩
  have hu : (turn G x z t).Nonempty := by
    have hp := card_pos.mpr (used x t ht)
    rw [h.split S.cubic,symmetricTurn x t y,symmetricTurn x t z] at hp
    by_cases hh : 0 < (turn G x z t).card
    · exact card_pos.mp hh
    exact both S h hl (card_pos.mp (by omega))
  have he := congrArg Finset.card (balance S h.sw hl hu)
  rw [sizeEnds S.girth,sizeEnds S.girth,symmetricTurn x z y,symmetricTurn x z t] at he
  intro i j hij
  have hh := hl i j hij
  rw [h.split S.cubic,symmetricTurn x t y] at hh
  rw [h.tr.split S.cubic,he]
  exact hh

lemma extra (S : Setup G) (used : ∀ x y, G.Adj x y → (side G x y).Nonempty)
    (hc : Good G c) :
    ∃ a : Ring12 V, Good G a ∧ a 0 = c 0 ∧ a 6 = c 6 ∧
      a 11 ≠ c 1 ∧ a 11 ≠ c 11 ∧ a 7 ≠ c 5 ∧ a 7 ≠ c 7 := by
  have h0 : G.Adj (c 0) (c 11) := (hc.step 11).symm
  have h1 : G.Adj (c 0) (c 1) := hc.step 0
  have hn := hc.inj.ne (by decide : (11 : Fin 12) ≠ 1)
  obtain ⟨v,hv,h11,hv1⟩ := fourth S.cubic h0 h1 hn
  have h : Star G (c 0) (c 11) (c 1) v := ⟨h0,h1,hv,hn,h11,hv1⟩
  have hm : c ∈ turn G (c 0) (c 1) (c 11) := mt.mpr ⟨hc,rfl,rfl,rfl⟩
  have he : c 6 ∈ ends G (c 0) (c 1) v := by
    rw [balance S h (everyLeast S used h0) ⟨c,hm⟩]
    exact mem_image.mpr ⟨c,hm,rfl⟩
  obtain ⟨a,ha,h6⟩ := mem_image.mp he
  obtain ⟨ha',ha0,_,ha11⟩ := mt.mp ha
  have hA : a 11 ≠ c 1 := ha11.symm ▸ hv1.symm
  have hB : a 11 ≠ c 11 := ha11.symm ▸ h11.symm
  exact ⟨a, ha',ha0,h6,hA,hB,
    ha'.flip.apart hc S.girth ha0 hA 5 5 (by decide) (by decide) (by decide),
    ha'.flip.apart hc.flip S.girth ha0 hB 5 5 (by decide) (by decide) (by decide)⟩

lemma sixteen (S : Setup G) (used : ∀ x y, G.Adj x y → (side G x y).Nonempty)
    (hc : Good G c) : cycleGraph 16 ⊑ G := by
  obtain ⟨a,ha,ha0,ha6,ha11,_,_,ha7⟩ := extra S used hc
  obtain ⟨b,hb,hb0,hb6,_,hb11,hb7,_⟩ := extra S used hc.shift.shift
  change b 0 = c 2 at hb0
  change b 6 = c 8 at hb6
  change b 11 ≠ c 1 at hb11
  change b 7 ≠ c 7 at hb7
  let f : Fin 16 → V := ![c 0,c 1,c 2,b 11,b 10,b 9,b 8,b 7,c 8,c 7,c 6,a 7,a 8,a 9,a 10,a 11]
  have hs : ∀ i, G.Adj (f i) (f (i+1)) := by
    intro i
    fin_cases i
    · exact hc.step 0
    · exact hc.step 1
    · change G.Adj (c 2) (b 11)
      rw [← hb0]
      exact (hb.step 11).symm
    · exact (hb.step 10).symm
    · exact (hb.step 9).symm
    · exact (hb.step 8).symm
    · exact (hb.step 7).symm
    · change G.Adj (b 7) (c 8)
      rw [← hb6]
      exact (hb.step 6).symm
    · exact (hc.step 7).symm
    · exact (hc.step 6).symm
    · change G.Adj (c 6) (a 7)
      rw [← ha6]
      exact ha.step 6
    · exact ha.step 7
    · exact ha.step 8
    · exact ha.step 9
    · exact ha.step 10
    · change G.Adj (a 11) (c 0)
      rw [← ha0]
      exact ha.step 11
  apply makeCycle f _ hs
  refine shortRing S.girth f hs ?_ (by decide)
  intro i
  fin_cases i
  · exact hc.inj.ne (by decide : (0 : Fin 12) ≠ 2)
  · exact hb11.symm
  · change c 2 ≠ b 10
    rw [← hb0]
    exact hb.inj.ne (by decide : (0 : Fin 12) ≠ 10)
  · exact hb.inj.ne (by decide : (11 : Fin 12) ≠ 9)
  · exact hb.inj.ne (by decide : (10 : Fin 12) ≠ 8)
  · exact hb.inj.ne (by decide : (9 : Fin 12) ≠ 7)
  · change b 8 ≠ c 8
    rw [← hb6]
    exact hb.inj.ne (by decide : (8 : Fin 12) ≠ 6)
  · exact hb7
  · exact hc.inj.ne (by decide : (8 : Fin 12) ≠ 6)
  · exact ha7.symm
  · change c 6 ≠ a 8
    rw [← ha6]
    exact ha.inj.ne (by decide : (6 : Fin 12) ≠ 8)
  · exact ha.inj.ne (by decide : (7 : Fin 12) ≠ 9)
  · exact ha.inj.ne (by decide : (8 : Fin 12) ≠ 10)
  · exact ha.inj.ne (by decide : (9 : Fin 12) ≠ 11)
  · change a 10 ≠ c 0
    rw [← ha0]
    exact ha.inj.ne (by decide : (10 : Fin 12) ≠ 0)
  · exact ha11

lemma goodCopy (C : (cycleGraph 12).Copy G) : Good G C := by
  exact ⟨C.injective, fun i => C.toHom.map_rel'
    ((by decide : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1)) i)⟩

-- At the end of the common path, all three incident edges lie on dodecagons.
lemma covered (S : Setup G) (ha : Good G a) (hb : Good G b)
    (h0 : a 0 = b 0) (h11 : a 11 = b 11) (hne : a 1 ≠ b 1) :
    ∀ x y, G.Adj x y → (side G x y).Nonempty := by
  have h1 : G.Adj (a 0) (a 1) := ha.step 0
  have h2 : G.Adj (a 0) (a 11) := (ha.step 11).symm
  have h3 : G.Adj (a 0) (b 1) := by rw [h0]; exact hb.step 0
  have hu (z : V) (hz : G.Adj (a 0) z) : (side G (a 0) z).Nonempty := by
    rcases three S.cubic h1 h2 h3 hz (ha.inj.ne (by decide)) hne
      (by rw [h11]; exact hb.inj.ne (by decide)) with rfl|rfl|rfl
    · exact ⟨a,ms.mpr ⟨ha,rfl,rfl⟩⟩
    · exact ⟨flip a,ms.mpr ⟨ha.flip,rfl,rfl⟩⟩
    · exact ⟨b,ms.mpr ⟨hb,h0.symm,rfl⟩⟩
  intro x y hy
  obtain ⟨g,hg⟩ := S.vt x (a 0)
  have hz : G.Adj (a 0) (g y) := by rw [← hg]; exact g.map_rel_iff.mpr hy
  have hh := hu _ hz
  rw [← hg] at hh
  have hp := (card_pos.mpr hh).trans_le (side_le_of_map (x := g x) (y := g y) g.symm)
  simpa using card_pos.mp hp

lemma finish (S : Setup G) (A B : (cycleGraph 12).Copy G) (i : Fin 12)
    (h0 : A i = B i) (h11 : A (11+i) = B (11+i))
    (hn : A (1+i) ≠ B (1+i)) : cycleGraph 16 ⊑ G := by
  have rot (C : (cycleGraph 12).Copy G) : Good G (fun j => C (j+i)) := by
    refine ⟨C.injective.comp (add_left_injective i), fun j => ?_⟩
    simpa only [add_right_comm j 1 i] using (goodCopy C).step (j+i)
  exact sixteen S (covered S (rot A) (rot B) (by simpa) h11 hn) (goodCopy A)

end Dodecagon
open Dodecagon

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2.H3 := by
  intro V G _ _ _ _ hd ht _ hodd h4 h6 h8 h10 _ h16 _ _ _ _ _ _ _ _ _ _ hover
  have hg : Girth G := by
    intro n hn hlt
    interval_cases n
    · exact hodd 1 (by decide)
    · exact h4
    · exact hodd 2 (by decide)
    · exact h6
    · exact hodd 3 (by decide)
    · exact h8
    · exact hodd 4 (by decide)
    · exact h10
    · exact hodd 5 (by decide)
  refine ⟨5, by decide, ?_⟩
  change cycleGraph 32 ⊑ G
  by_contra h32
  have S : Setup G := ⟨hd,ht,hg,h32⟩
  apply h16
  rcases hover with ⟨A,B,hm,he⟩|⟨A,B,hm,he⟩
  · apply finish S A B 3 (he 3 (by decide)) (he 2 (by decide))
    intro h
    exact (by decide : ¬ (4 : Fin 12).val ≤ 3) ((hm 4).mp ⟨4,h.symm⟩)
  · apply finish S A B 5 (he 5 (by decide)) (he 4 (by decide))
    intro h
    exact (by decide : ¬ (6 : Fin 12).val ≤ 5) ((hm 6).mp ⟨6,h.symm⟩)
