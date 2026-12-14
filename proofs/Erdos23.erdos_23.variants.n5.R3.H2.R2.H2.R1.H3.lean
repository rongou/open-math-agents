import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1.H3 states the same proposition as OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H1,
-- solved in proofs/Erdos23.erdos_23.variants.n5.R3.H2.R2.H1.lean (LTS b96aea6). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96aea6db813266323190fe00338c2273a7f3711/proofs/Erdos23.erdos_23.variants.n5.R3.H2.R2.H1.lean (via LTS Wiki)

/- Constructive high-degree case of the 25-vertex triangle-free cut problem.
   Credit: @JLawTOAO
   The degree-12 result is Split11.degreeTwelve25.
   The list and independent color extension are Split11.basic and Split11.paint.
   Earlier public work uses related cuts and weighted extensions at this order.
   See the accompanying comparison for attribution and scope. -/

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Split11

abbrev V := Fin 25

abbrev Graph := SimpleGraph V

abbrev Bag := Finset V

def S (G : Graph) (x : V) := G.neighborFinset x

def R (G : Graph) (x : V) := (univ.erase x) \ S G x

def row (G : Graph) (B : Bag) (s : V) := B.filter (G.Adj s)

def red (T : Bag) (v : V) : Bool := decide (v ∈ T)

def loss (J T : Bag) (b : Bool) : ℕ :=
  (if b = false then 1 else 0) + ∑ v ∈ J, if red T v = b then 1 else 0

def h (J T : Bag) := min (loss J T true) (loss J T false)

def choose (J T : Bag) := decide (loss J T true ≤ loss J T false)

def paint (G : Graph) (x : V) (T : Bag) (v : V) : Bool :=
  if v ∈ S G x then choose (row G (R G x) v) T else if v = x then false else red T v

def mono (G : Graph) (f : V → Bool) (u v : V) : ℕ :=
  if G.Adj u v ∧ f u = f v then 1 else 0

def inside (G : Graph) (B T : Bag) : ℕ :=
  ∑ u ∈ B, ∑ v ∈ B, if u < v then mono G (red T) u v else 0

def cost (G : Graph) (x : V) (T : Bag) :=
  inside G (R G x) T + ∑ s ∈ S G x, h (row G (R G x) s) T

def merit (G : Graph) (B J : Bag) := ∑ v ∈ B, h J (row G B v)

lemma inS (G : Graph) (x v : V) : v ∈ S G x ↔ G.Adj x v := by
  simp [S]

lemma inR (G : Graph) (x v : V) : v ∈ R G x ↔ v ≠ x ∧ v ∉ S G x := by
  simp [R]

lemma sep (G : Graph) (x : V) (f : V → ℕ) :
    ∑ v, f v = (∑ v ∈ R G x, f v) + (∑ v ∈ S G x, f v) + f x := by
  have hs : S G x ⊆ univ.erase x := by
    intro v hv
    exact mem_erase.mpr ⟨((inS G x v).mp hv).ne.symm, mem_univ _⟩
  rw [R, sum_sdiff hs, sum_erase_add _ _ (mem_univ x)]

lemma noTriangle (G : Graph) (ht : G.CliqueFree 3) {s u v : V}
    (hu : G.Adj s u) (hv : G.Adj s v) : ¬ G.Adj u v := by
  intro he
  exact (SimpleGraph.isIndepSet_neighborSet_of_triangleFree G ht s) hu hv he.ne he

lemma isBest (J T : Bag) : loss J T (choose J T) = h J T := by
  by_cases H : loss J T true ≤ loss J T false
  · simp [choose, H, h]
  · simp [choose, H, h, min_eq_right (le_of_not_ge H)]

lemma monoSym (G : Graph) (f : V → Bool) (u v : V) :
    mono G f u v = mono G f v u := by
  unfold mono
  simp only [G.adj_comm u v, eq_comm (a := f u)]

lemma twice (B : Bag) (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u)
    (hd : ∀ u, w u u = 0) :
    (∑ u ∈ B, ∑ v ∈ B, w u v) = 2 * ∑ u ∈ B, ∑ v ∈ B, if u < v then w u v else 0 := by
  let a := fun u v => if u < v then w u v else 0
  have H (u v : V) : w u v = a u v + a v u := by
    rcases lt_trichotomy u v with h | h | h
    · simp [a, h, not_lt_of_ge h.le]
    · subst v
      simp [a, hd]
    · simp [a, h, not_lt_of_ge h.le, hw u v]
  change _ = 2 * ∑ u ∈ B, ∑ v ∈ B, a u v
  have hh : (∑ u ∈ B, ∑ v ∈ B, a v u) = ∑ u ∈ B, ∑ v ∈ B, a u v :=
    Finset.sum_comm
  calc
    _ = ∑ u ∈ B, ∑ v ∈ B, (a u v + a v u) :=
      sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => H u v))
    _ = _ := by simp only [sum_add_distrib, hh, two_mul]

theorem exactCost (G : Graph) (x : V) (ht : G.CliqueFree 3) (T : Bag) :
    (∑ u, ∑ v, if G.Adj u v ∧ paint G x T u = paint G x T v then 1 else 0)
      = 2 * cost G x T := by
  let A := S G x
  let B := R G x
  let f := paint G x T
  let w := mono G f
  have fx : f x = false := by simp [f, paint, inS]
  have fr (v : V) (hv : v ∈ B) : f v = red T v := by
    obtain ⟨h₁,h₂⟩ := (inR G x v).mp hv
    simp [f, paint, h₁, h₂]
  have fs (s : V) (hs : s ∈ A) : f s = choose (row G B s) T := by
    change s ∈ S G x at hs
    simp [f, paint, hs, B]
  have wx (v : V) (hv : v ∈ B) : w x v = 0 := by
    have hh : ¬ G.Adj x v := fun h => ((inR G x v).mp hv).2 ((inS G x v).mpr h)
    simp [w, mono, hh]
  have wa (s t : V) (hs : s ∈ A) (ht' : t ∈ A) : w s t = 0 := by
    have hn := noTriangle G ht ((inS G x s).mp hs) ((inS G x t).mp ht')
    simp [w, mono, hn]
  have wr : (∑ u ∈ B, ∑ v ∈ B, w u v) = 2 * inside G B T := by
    have hr : (∑ u ∈ B, ∑ v ∈ B, w u v) = ∑ u ∈ B, ∑ v ∈ B, mono G (red T) u v := by
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      simp only [w, mono, fr u hu, fr v hv]
    rw [hr]
    exact twice B _ (monoSym G _) (by intro u; simp [mono])
  have ws (s : V) (hs : s ∈ A) :
      w s x + (∑ v ∈ B, w s v) = h (row G B s) T := by
    rw [← isBest, ← fs s hs]
    have adj := ((inS G x s).mp hs).symm
    simp only [w, mono, fx, adj, true_and, loss, row, sum_filter]
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [fr v hv]
    by_cases e : G.Adj s v <;> simp [e, eq_comm]
  have sym (u v : V) : w u v = w v u := monoSym G f u v
  have hm : (∑ u ∈ B, ∑ s ∈ A, w u s) = ∑ s ∈ A, ∑ u ∈ B, w s u := by
    rw [sum_comm]
    exact sum_congr rfl (fun s _ => sum_congr rfl (fun u _ => sym u s))
  have w1 : (∑ v ∈ B, w x v) = 0 := sum_eq_zero wx
  have w2 : (∑ v ∈ B, w v x) = 0 := sum_eq_zero (fun v hv => (sym v x).trans (wx v hv))
  have w3 : (∑ s ∈ A, ∑ t ∈ A, w s t) = 0 :=
    sum_eq_zero (fun s hs => sum_eq_zero (fun t ht' => wa s t hs ht'))
  have w4 : (∑ s ∈ A, w x s) = ∑ s ∈ A, w s x :=
    sum_congr rfl (fun s _ => sym x s)
  have w5 : w x x = 0 := by simp [w, mono]
  have w6 : (∑ s ∈ A, w s x) + (∑ s ∈ A, ∑ v ∈ B, w s v) =
      ∑ s ∈ A, h (row G B s) T := by
    rw [← sum_add_distrib]
    exact sum_congr rfl ws
  change (∑ u, ∑ v, w u v) = 2 * (inside G B T + ∑ s ∈ A, h (row G B s) T)
  have spl (q : V → ℕ) : (∑ u, q u) = (∑ u ∈ B, q u) + (∑ u ∈ A, q u) + q x :=
    sep G x q
  rw [spl]
  have inn (u : V) := spl (w u)
  simp only [inn, sum_add_distrib, w1, w2, w3, w4, w5, hm, wr]
  omega

def ind (G : Graph) (J : Bag) : Prop := ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v

def d (G : Graph) (B : Bag) (v : V) := (row G B v).card

def a (G : Graph) (u v : V) : ℕ := if G.Adj u v then 1 else 0

def vol (G : Graph) (B J : Bag) := ∑ v ∈ J, d G B v

def edges (G : Graph) (B : Bag) := inside G B ∅

lemma indRow (G : Graph) (ht : G.CliqueFree 3) (B : Bag) (s : V) : ind G (row G B s) :=
  fun _ hu _ hv => noTriangle G ht (mem_filter.mp hu).2 (mem_filter.mp hv).2

lemma rowSub (G : Graph) (B : Bag) (v : V) : row G B v ⊆ B := filter_subset _ _

lemma adeg (G : Graph) (B : Bag) (u : V) : (∑ v ∈ B, a G u v) = d G B u := by
  simp [a, d, row, ← sum_filter]

lemma aSym (G : Graph) (u v : V) : a G u v = a G v u := by
  simp only [a, G.adj_comm u v]

lemma sumdeg (G : Graph) (B : Bag) : vol G B B = 2 * edges G B := by
  have m (u v : V) : mono G (red ∅) u v = a G u v := by simp [mono, a, red]
  unfold vol edges inside
  simp only [← adeg, m]
  exact twice B _ (aSym G) (by intro v; simp [a])

lemma totaldeg (G : Graph) (x v : V) :
    G.degree v = d G (R G x) v + d G (S G x) v + a G v x := by
  have hh : row G univ v = G.neighborFinset v := by ext; simp [row]
  have H := sep G x (a G v)
  simp only [adeg] at H
  simpa only [d, hh, SimpleGraph.degree] using H

lemma independentCut (G : Graph) (B J : Bag) (sub : J ⊆ B) (hi : ind G J) :
    inside G B J + vol G B J = edges G B := by
  let t := fun u v => if u ∈ J then a G u v else 0
  have hh (u v : V) : a G u v = mono G (red J) u v + t u v + t v u := by
    by_cases hu : u ∈ J <;> by_cases hv : v ∈ J
    · have hn := hi u hu v hv
      simp [mono, a, t, hn, G.adj_comm v u]
    all_goals simp [mono, a, red, hu, hv, t, G.adj_comm v u]
  have hv : (∑ u ∈ B, ∑ v ∈ B, t u v) = vol G B J := by
    have hu (u : V) : (∑ v ∈ B, t u v) = if u ∈ J then d G B u else 0 := by
      by_cases he : u ∈ J <;> simp [t, he, adeg]
    have hset : B.filter (fun u => u ∈ J) = J := by
      ext v
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
    simp only [hu, ← sum_filter, hset, vol]
  have hw : (∑ u ∈ B, ∑ v ∈ B, t v u) = vol G B J := by rw [sum_comm, hv]
  have hr : (∑ u ∈ B, ∑ v ∈ B, mono G (red J) u v) = 2 * inside G B J :=
    twice B _ (monoSym G _) (by intro v; simp [mono])
  have H : (∑ u ∈ B, ∑ v ∈ B, a G u v) =
      ∑ u ∈ B, ∑ v ∈ B, (mono G (red J) u v + t u v + t v u) :=
    sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => hh u v))
  simp only [adeg, sum_add_distrib, hr, hv, hw] at H
  change vol G B B = _ at H
  rw [sumdeg] at H
  omega

lemma lossTrue (J T : Bag) : loss J T true = (J ∩ T).card := by
  simp [loss, red]

lemma lossFalse (J T : Bag) : loss J T false = 1 + (J \ T).card := by
  have he : J.filter (fun v => v ∉ T) = J \ T := by ext; simp
  have hh : (∑ v ∈ J, if v ∉ T then 1 else 0) = (J \ T).card := by
    rw [← sum_filter, he]
    simp
  simpa [loss, red] using hh

lemma hEq (J T : Bag) : h J T = min (J ∩ T).card (1 + (J \ T).card) := by
  rw [h, lossTrue, lossFalse]

lemma hle (J T : Bag) : h J T ≤ (J.card + 1) / 2 := by
  rw [hEq]
  have he := card_sdiff_add_card_inter J T
  omega

lemma hit (G : Graph) (B J : Bag) (sub : J ⊆ B) (v : V) :
    J ∩ row G B v = row G J v := by
  ext w
  simp only [mem_inter, row, mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,sub h.1,h.2⟩⟩

lemma zeroHit (G : Graph) (B J : Bag) (hi : ind G J) (v : V) (hv : v ∈ J) :
    h J (row G B v) = 0 := by
  have hz : J ∩ row G B v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact hi v hv u (mem_inter.mp hu).1 (mem_filter.mp (mem_inter.mp hu).2).2
  simp [hEq, hz]

lemma meritBound (G : Graph) (B J : Bag) (sub : J ⊆ B) (hi : ind G J) :
    merit G B J ≤ (B.card - J.card) * ((J.card + 1) / 2) := by
  have hs : (∑ v ∈ J, h J (row G B v)) = 0 := sum_eq_zero (zeroHit G B J hi)
  unfold merit
  rw [← sum_sdiff sub, hs, add_zero, ← card_sdiff_of_subset sub]
  calc
    _ ≤ ∑ _v ∈ B \ J, ((J.card + 1) / 2) := sum_le_sum (fun v _ => hle J _)
    _ = _ := by simp

lemma volSym (G : Graph) (B J : Bag) : vol G B J = vol G J B := by
  simp only [vol, ← adeg]
  rw [sum_comm]
  exact sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => aSym G v u))

lemma squareSum (G : Graph) (B : Bag) :
    (∑ v ∈ B, vol G B (row G B v)) = ∑ v ∈ B, d G B v * d G B v := by
  simp only [vol, row, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [G.adj_comm _ v, ← sum_filter]
  simp [d, row]

structure TinyBad (G : Graph) (x : V) (I : Bag) : Prop where
  zero : 26 ≤ cost G x ∅
  one : ∀ v ∈ R G x, 26 ≤ cost G x {v}
  near : ∀ v ∈ R G x, 26 ≤ cost G x (row G (R G x) v)
  atI : edges G (R G x) = 26 → 26 ≤ cost G x I

def pen (n : ℕ) := n*n+20-9*n

def variance (G : Graph) (B : Bag) := ∑ v ∈ B, pen (d G B v)

lemma penId (n : ℕ) : pen n + 9*n = n*n+20 := by
  have h : 9*n ≤ n*n+20 := by
    rcases (show n ≤ 4 ∨ 5 ≤ n by omega) with h | h <;> nlinarith
  unfold pen
  omega

lemma penLow (n : ℕ) : 8 ≤ pen n + 2*n := by
  have := penId n
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h | h <;> nlinarith

lemma scale {α : Type} [DecidableEq α] (b : Finset α) (c : ℕ) (f : α → ℕ) :
    (∑ v ∈ b, c * f v) = c * ∑ v ∈ b, f v := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert v b hv ih => rw [sum_insert hv, sum_insert hv, ih, Nat.mul_add]

lemma lowV (G : Graph) (B J : Bag) (sub : J ⊆ B) :
    8*J.card ≤ variance G B + 2*vol G B J := by
  have H : (∑ _v ∈ J, 8) ≤ ∑ v ∈ J, (pen (d G B v) + 2 * d G B v) :=
    sum_le_sum (fun v _ => penLow _)
  have hh : (∑ v ∈ J, pen (d G B v)) ≤ variance G B := sum_le_sum_of_subset sub
  simp only [sum_add_distrib, scale, sum_const, nsmul_eq_mul, Nat.cast_id] at H
  unfold vol
  omega

lemma atEmpty (G : Graph) (x : V) : cost G x ∅ = edges G (R G x) := by
  simp [cost, hEq, edges]

lemma atSingle (G : Graph) (x v : V) (hv : v ∈ R G x) :
    cost G x {v} + d G (R G x) v = edges G (R G x) + d G (S G x) v := by
  have he := independentCut G (R G x) {v} (by simpa) (by simp [ind])
  simp only [vol, sum_singleton] at he
  have hj (s : V) : h (row G (R G x) s) {v} = a G v s := by
    rw [hEq]
    by_cases hvs : G.Adj v s
    · have hin : v ∈ row G (R G x) s := mem_filter.mpr ⟨hv,hvs.symm⟩
      have hi : row G (R G x) s ∩ {v} = {v} := inter_eq_right.mpr (singleton_subset_iff.mpr hin)
      simp [hi,a,hvs]
    · have hout : v ∉ row G (R G x) s := fun h => hvs (mem_filter.mp h).2.symm
      have hi : row G (R G x) s ∩ {v} = ∅ := by ext u; simp; rintro h rfl; exact hout h
      simp [hi,a,hvs]
  simp only [cost,hj,adeg]
  omega

lemma failN (G : Graph) (x : V) (I : Bag) (ht : G.CliqueFree 3)
    (fail : TinyBad G x I) (v : V) (hv : v ∈ R G x) :
    26 + vol G (R G x) (row G (R G x) v) ≤
      edges G (R G x) + ∑ s ∈ S G x, h (row G (R G x) s) (row G (R G x) v) := by
  have hh := independentCut G (R G x) (row G (R G x) v) (rowSub ..) (indRow G ht _ _)
  have hc := fail.near v hv
  unfold cost at hc
  omega

def small (G : Graph) (B I : Bag) := (B \ I).filter (fun v => 2 * d G I v ≤ I.card)

def big (G : Graph) (B I : Bag) := (B \ I) \ small G B I

lemma smallSub (G : Graph) (B I : Bag) : small G B I ⊆ B \ I := filter_subset _ _

lemma pieces (G : Graph) (B I : Bag) (sub : I ⊆ B) (f : V → ℕ) :
    (∑ v ∈ big G B I, f v) + (∑ v ∈ small G B I, f v) + (∑ v ∈ I, f v) =
      ∑ v ∈ B, f v := by
  rw [big, sum_sdiff (smallSub G B I), sum_sdiff sub]

lemma inBig (G : Graph) (B I : Bag) (v : V) (hv : v ∈ big G B I) :
    v ∈ B \ I ∧ I.card < 2*d G I v := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
  exact ⟨h₁, by by_contra hh; exact h₂ (mem_filter.mpr ⟨h₁,by omega⟩)⟩

lemma across (G : Graph) (ht : G.CliqueFree 3) (J : Bag) {v w : V}
    (hadj : G.Adj v w) : d G J v + d G J w ≤ J.card := by
  have H : Disjoint (row G J v) (row G J w) := by
    apply disjoint_left.mpr
    intro u hu hv
    exact noTriangle G ht (mem_filter.mp hu).2.symm (mem_filter.mp hv).2.symm hadj
  unfold d
  rw [← card_union_of_disjoint H]
  exact card_le_card (union_subset (rowSub ..) (rowSub ..))

lemma bigInd (G : Graph) (ht : G.CliqueFree 3) (B I : Bag) : ind G (big G B I) := by
  intro u hu v hv he
  have := across G ht I he
  have := (inBig G B I u hu).2
  have := (inBig G B I v hv).2
  omega

lemma selfZero (G : Graph) (J : Bag) (hi : ind G J) (v : V) (hv : v ∈ J) :
    d G J v = 0 := by
  rw [← adeg]
  exact sum_eq_zero (fun u hu => by simp [a, hi v hv u hu])

lemma volZero (G : Graph) (J : Bag) (hi : ind G J) : vol G J J = 0 :=
  sum_eq_zero (selfZero G J hi)

lemma scoreHit (G : Graph) (B I : Bag) (sub : I ⊆ B) (v : V) :
    h I (row G B v) = min (d G I v) (1 + I.card - d G I v) := by
  rw [hEq,hit G B I sub]
  have hh := card_sdiff_add_card_inter I (row G B v)
  rw [hit G B I sub] at hh
  unfold d
  omega

lemma vols (G : Graph) (B I X : Bag) (sub : I ⊆ B) :
    vol G X (big G B I) + vol G X (small G B I) + vol G X I = vol G X B :=
  pieces G B I sub (d G X)

lemma crossing (G : Graph) (B I : Bag) (ht : G.CliqueFree 3) (sub : I ⊆ B)
    (hi : ind G I) :
    edges G B ≤ vol G B (small G B I) + vol G I (big G B I) := by
  let L := small G B I
  let Y := big G B I
  have H (X : Bag) : vol G X Y + vol G X L + vol G X I = vol G B X :=
    (vols G B I X sub).trans (volSym ..)
  have a := H B
  have b := H I
  have c := H Y
  have d := H L
  rw [sumdeg] at a
  rw [volZero _ _ hi] at b
  rw [volZero _ _ (bigInd G ht B I), volSym G Y I, volSym G Y L] at c
  rw [volSym G L I] at d
  change edges G B ≤ vol G B L + vol G I Y
  omega

lemma levelSums (G : Graph) (B I : Bag) (sub : I ⊆ B) (hi : ind G I) :
    let L := small G B I
    let Y := big G B I
    merit G B I + vol G I Y = vol G I L + Y.card * (I.card + 1) ∧
      vol G I L ≤ L.card * (I.card / 2) ∧
      Y.card * (I.card / 2 + 1) ≤ vol G I Y := by
  let L := small G B I
  let Y := big G B I
  let f := fun v => h I (row G B v)
  have hi₀ : (∑ v ∈ I, f v) = 0 := sum_eq_zero (zeroHit G B I hi)
  have hl (v : V) (hv : v ∈ L) : 2 * d G I v ≤ I.card := (mem_filter.mp hv).2
  have hy (v : V) (hv : v ∈ Y) : I.card < 2*d G I v := (inBig G B I v hv).2
  have hf (v : V) : f v = min (d G I v) (1 + I.card - d G I v) := scoreHit G B I sub v
  have ha : (∑ v ∈ L, f v) = vol G I L := by
    apply sum_congr rfl
    intro v hv
    have := hl v hv
    rw [hf]
    omega
  have hb : (∑ v ∈ Y, f v) + vol G I Y = Y.card * (I.card+1) := by
    have hh : (∑ v ∈ Y, (f v + d G I v)) = ∑ _v ∈ Y, (I.card+1) := by
      apply sum_congr rfl
      intro v hv
      have := hy v hv
      have hd : d G I v ≤ I.card := card_le_card (rowSub ..)
      rw [hf]
      omega
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,vol, Nat.mul_add] using hh
  have htot : (∑ v ∈ Y, f v) + (∑ v ∈ L, f v) + (∑ v ∈ I, f v) = merit G B I :=
    pieces G B I sub f
  dsimp only
  constructor
  · change _ + vol G I Y = vol G I L + Y.card * _
    omega
  constructor
  · calc
      _ ≤ ∑ _v ∈ L, I.card / 2 := sum_le_sum (fun v hv => by have := hl v hv; omega)
      _ = _ := by simp [L]
  · have H : (∑ _v ∈ Y, (I.card / 2 + 1)) ≤ vol G I Y :=
      sum_le_sum (fun v hv => by have := hy v hv; omega)
    simpa [Y] using H

lemma onlyOutside (G : Graph) (B I : Bag) (sub : I ⊆ B) (hi : ind G I) :
    (∑ v ∈ B \ I, h I (row G B v)) = merit G B I := by
  have hm := sum_eq_zero (zeroHit G B I hi)
  unfold merit
  rw [← sum_sdiff sub,hm,add_zero]

lemma diffVol (G : Graph) (B I J : Bag) (sub : I ⊆ B) :
    vol G (B \ I) J + vol G I J = vol G B J := by
  rw [volSym G (B \ I) J, volSym G I J, volSym G B J]
  exact sum_sdiff sub

lemma outsideCap (G : Graph) (B I : Bag) (sub : I ⊆ B) (hi : ind G I) :
    merit G B I + vol G B I ≤ (B.card-I.card)*(1+I.card) := by
  have hs : vol G I (B \ I) = vol G B I := by
    have h := diffVol G B I I sub
    rw [volZero G I hi,volSym G (B \ I) I] at h
    exact h
  rw [← onlyOutside G B I sub hi,← hs,vol,← sum_add_distrib]
  calc
    _ ≤ ∑ _v ∈ B \ I, (1+I.card) := by
      apply sum_le_sum
      intro v _
      have cap : d G I v ≤ I.card := card_le_card (rowSub ..)
      rw [scoreHit G B I sub]
      omega
    _ = _ := by simp [card_sdiff_of_subset sub]

def basic (G : Graph) (B : Bag) : List Bag :=
  [∅] ++ B.toList.map (fun v => {v}) ++ B.toList.map (row G B)

lemma largeNumerals (n k : ℕ) (hn : n ≤ 11) (hk : k ≤ n) :
    (24-n)*((n-k)*((k+1)/2))+20*n < 468 := by
  have h : ∀ u v : Fin 12, v.val ≤ u.val →
      (24-u.val)*((u.val-v.val)*((v.val+1)/2))+20*u.val < 468 := by decide +kernel
  exact h ⟨n,by omega⟩ ⟨k,by omega⟩ hk

lemma twelveOptions (k f : ℕ) (hk : k ≤ 12) (lo : 19 ≤ f)
    (hi : f ≤ (12-k)*((k+1)/2)) : k=5 ∨ (k=7 ∧ f ≤ 20) := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨
    k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 by omega) with
    h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> omega

lemma twelveBound (G : Graph) (B I : Bag) (hc : B.card=12) (ht : G.CliqueFree 3)
    (sub : I ⊆ B) (hi : ind G I) (he : 26 ≤ edges G B)
    (hd : ∀ v ∈ B, 2*d G B v+14 ≤ edges G B)
    (hm : 72+6*edges G B+variance G B ≤ 12*merit G B I) : False := by
  have hb := meritBound G B I sub hi
  rw [hc] at hb
  have hk := card_le_card sub
  rcases twelveOptions I.card (merit G B I) (by omega) (by omega) hb with k|⟨k,lim⟩
  swap
  · have hl := lowV G B I sub
    have hu := outsideCap G B I sub hi
    rw [hc,k] at hu
    omega
  let L := small G B I
  let Y := big G B I
  have sz : Y.card+L.card+I.card=12 := by simpa [Y,L,hc] using pieces G B I sub (fun _ => 1)
  have ht' : edges G B ≤ vol G B L + vol G I Y := crossing G B I ht sub hi
  have hcap : 2*vol G B L + L.card*14 ≤ L.card*edges G B := by
    have H := sum_le_sum (s := L) (fun v hv => hd v (sdiff_subset (smallSub G B I hv)))
    simpa only [vol,sum_add_distrib,scale,sum_const,nsmul_eq_mul,Nat.cast_id] using H
  have hs := levelSums G B I sub hi
  rw [k] at hs
  change merit G B I + vol G I Y = vol G I L + Y.card*6 ∧
    vol G I L ≤ L.card*2 ∧ Y.card*3 ≤ vol G I Y at hs
  have big : L.card=2 := by
    by_contra hn
    rcases (show L.card=0 ∨ L.card=1 by omega) with h|h <;> rw [h] at hcap <;> omega
  have hvol : vol G I Y + vol G I L = vol G B I := by
    have H := vols G B I I sub
    rw [volZero G I hi,volSym G I B, add_zero] at H
    exact H
  have lv := lowV G B I sub
  omega

lemma largeImpossible (G : Graph) (x : V) (ht : G.CliqueFree 3)
    (hx : 12 ≤ G.degree x) (mx : ∀ v, G.degree v ≤ G.degree x)
    (bad : ∀ T ∈ basic G (R G x), 26 ≤ cost G x T) : False := by
  let B := R G x
  let A := S G x
  have ha : A.card = G.degree x := rfl
  have hc : B.card + A.card = 24 := by
    have h := sep G x (fun _ => 1)
    simp at h
    unfold B A
    omega
  obtain ⟨i,hi,hp⟩ := exists_max_image A (fun s => merit G B (row G B s)) (card_pos.mp (by omega))
  let I := row G B i
  have sub : I ⊆ B := rowSub ..
  have indI : ind G I := indRow G ht B i
  have fail : TinyBad G x ∅ := by
    refine ⟨bad ∅ (by simp [basic]),?_,?_,fun _ => bad ∅ (by simp [basic])⟩
    · intro v hv; apply bad
      simp only [basic,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inl (Or.inr ⟨v,hv,rfl⟩)
    · intro v hv; apply bad
      simp only [basic,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inr ⟨v,hv,rfl⟩
  have he : 26 ≤ edges G B := by simpa only [atEmpty] using fail.zero
  let sq := ∑ v ∈ B, d G B v * d G B v
  have eq : variance G B + 18*edges G B = sq+20*B.card := by
    have h := sum_congr (s₁ := B) rfl (fun v _ => penId (d G B v))
    simp only [sum_add_distrib,scale,sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change variance G B + 9*vol G B B = sq+B.card*20 at h
    rw [sumdeg] at h
    omega
  have lower : B.card*26+sq ≤ B.card*edges G B + ∑ s ∈ A, merit G B (row G B s) := by
    have hh := sum_le_sum (failN G x ∅ ht fail)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,squareSum] at hh
    unfold merit
    rw [sum_comm]
    exact hh
  have upper : (∑ s ∈ A, merit G B (row G B s)) ≤ A.card*merit G B I := by
    simpa [I] using sum_le_sum hp
  by_cases h₁ : B.card=12
  · have h₂ : A.card=12 := by omega
    rw [h₁] at lower eq
    rw [h₂] at upper
    apply twelveBound G B I h₁ ht sub indI he _ (by omega)
    intro v hv
    have hh := fail.one v hv
    have h₃ : cost G x {v} + d G B v = edges G B + d G A v := atSingle G x v hv
    have h₄ : G.degree v = d G B v + d G A v + a G v x := totaldeg G x v
    have := mx v
    omega
  have num := largeNumerals B.card I.card (by omega) (card_le_card sub)
  have prod := Nat.mul_le_mul_left A.card (meritBound G B I sub indI)
  have hh : 24 - B.card = A.card := by omega
  rw [hh] at num
  have e₁ : 468+B.card*edges G B ≤ 18*edges G B + B.card*26 := by
    have h₂ : B.card ≤ 18 := by omega
    nlinarith only [h₂,he]
  omega

theorem highDegree25 (G : SimpleGraph (Fin 25)) (x : Fin 25) (ht : G.CliqueFree 3)
    (hx : 12 ≤ G.degree x) (mx : ∀ v, G.degree v ≤ G.degree x) :
    (basic G (R G x)).length ≤ 25 ∧ ∃ T ∈ basic G (R G x),
      (∑ u, ∑ v, if G.Adj u v ∧ paint G x T u = paint G x T v then 1 else 0) ≤ (50:ℕ) := by
  constructor
  · have h := sep G x (fun _ => 1)
    have ha : (S G x).card = G.degree x := rfl
    simp [ha] at h
    simp [basic]
    omega
  by_contra hn
  apply largeImpossible G x ht hx mx
  intro T hT
  by_contra low
  apply hn
  refine ⟨T,hT,?_⟩
  rw [exactCost G x ht]
  omega

/-- For any maximum-degree root of degree exactly 12, one of the 25 basic
trials leaves at most 25 undirected monochromatic edges. Each such edge
contributes twice to the sum in the conclusion. -/
theorem degreeTwelve25 (G : SimpleGraph (Fin 25)) (x : Fin 25) (ht : G.CliqueFree 3)
    (hx : G.degree x = 12) (mx : ∀ v, G.degree v ≤ G.degree x) :
    (basic G (R G x)).length ≤ 25 ∧ ∃ T ∈ basic G (R G x),
      (∑ u, ∑ v, if G.Adj u v ∧ paint G x T u = paint G x T v then 1 else 0) ≤ (50:ℕ) :=
  highDegree25 G x ht (by omega) mx

end Split11

end

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1.H3 := by
  intro G x triangleFree rootDegree maximal
  obtain ⟨_, T, _, good⟩ := Split11.highDegree25 G x triangleFree rootDegree maximal
  exact ⟨Split11.paint G x T, good⟩
