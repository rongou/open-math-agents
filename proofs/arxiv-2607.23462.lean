import OMAStatements.S_arxiv_2607_23462
import Mathlib


open OMA.S_arxiv_2607_23462

/-- Adjacency predicate for the 18-vertex diamond-free claw-free cubic graph `H` (the truncation
of the 6-vertex cubic multigraph with two parallel-edge lobes joined by a bridge):
triangles are `{0,1,2}`, `{3,4,5}`, `{6,7,8}`, `{9,10,11}`, `{12,13,14}`, `{15,16,17}`,
and inter-triangle edges are `0-3, 1-4, 2-6, 5-7, 8-17, 9-12, 10-13, 11-15, 14-16`. -/
def q1 (u v : Fin 18) : Bool :=
  let a := u.val
  let b := v.val
  (a != b && a / 3 == b / 3) ||
  (a == 0 && b == 3) || (a == 3 && b == 0) ||
  (a == 1 && b == 4) || (a == 4 && b == 1) ||
  (a == 2 && b == 6) || (a == 6 && b == 2) ||
  (a == 5 && b == 7) || (a == 7 && b == 5) ||
  (a == 8 && b == 17) || (a == 17 && b == 8) ||
  (a == 9 && b == 12) || (a == 12 && b == 9) ||
  (a == 10 && b == 13) || (a == 13 && b == 10) ||
  (a == 11 && b == 15) || (a == 15 && b == 11) ||
  (a == 14 && b == 16) || (a == 16 && b == 14)

lemma q2 : ∀ u v : Fin 18, q1 u v = true → q1 v u = true := by decide
lemma q3 : ∀ u : Fin 18, q1 u u = false := by decide

def H : SimpleGraph (Fin 18) where
  Adj u v := q1 u v = true
  symm := ⟨q2⟩
  loopless := ⟨fun u h => by rw [q3 u] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (q1 u v = true))

lemma q4 : ∀ v : Fin 18, (Finset.univ.filter (fun u => q1 v u = true)).card = 3 := by
  decide

lemma q5 : IsCubic H := by
  unfold IsCubic
  intro v
  rw [SimpleGraph.degree]
  convert q4 v using 1
  congr 1
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

/-- The two triangle neighbors and one external neighbor of each vertex in `H`. -/
def q6 (v : Fin 18) : Fin 18 :=
  ⟨3 * (v.val / 3) + (v.val % 3 + 1) % 3, by omega⟩

def q7 (v : Fin 18) : Fin 18 :=
  ⟨3 * (v.val / 3) + (v.val % 3 + 2) % 3, by omega⟩

def q8 (v : Fin 18) : Fin 18 :=
  match v.val with
  | 0 => 3 | 3 => 0 | 1 => 4 | 4 => 1 | 2 => 6 | 6 => 2 | 5 => 7 | 7 => 5
  | 8 => 17 | 17 => 8 | 9 => 12 | 12 => 9 | 10 => 13 | 13 => 10
  | 11 => 15 | 15 => 11 | 14 => 16 | 16 => 14 | _ => 0

lemma q9 : ∀ v u : Fin 18, q1 v u = true →
    u = q6 v ∨ u = q7 v ∨ u = q8 v := by decide

lemma q10 : ∀ v : Fin 18, q1 (q6 v) (q7 v) = true := by decide

lemma q11 {α : Type*} {x y z a b c : α}
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hc : c = x ∨ c = y ∨ c = z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨
    (a = x ∧ c = y) ∨ (a = y ∧ c = x) ∨
    (b = x ∧ c = y) ∨ (b = y ∧ c = x) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp_all

lemma q12 : IsClawFree H := by
  intro v a b c hva hvb hvc hab hac hbc
  have h12 : H.Adj (q6 v) (q7 v) := q10 v
  have h21 : H.Adj (q7 v) (q6 v) := q2 _ _ h12
  rcases q11 (q9 v a hva) (q9 v b hvb) (q9 v c hvc)
      hab hac hbc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h12
  · exact Or.inl h21
  · exact Or.inr (Or.inl h12)
  · exact Or.inr (Or.inl h21)
  · exact Or.inr (Or.inr h12)
  · exact Or.inr (Or.inr h21)

lemma q13 : ∀ u v : Fin 18, q1 u v = true →
    (Finset.univ.filter (fun w : Fin 18 => q1 u w = true ∧ q1 v w = true)).card ≤ 1 := by
  decide

lemma q14 : IsDiamondFree H := by
  intro u v x y huv hux hvx huy hvy
  have hle := q13 u v huv
  exact Finset.card_le_one.mp hle
    x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hux, hvx⟩)
    y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy, hvy⟩)

/-- Explicit parent tree rooted at vertex 0 showing `H` is connected. -/
def q15 (v : Fin 18) : Fin 18 :=
  match v.val with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 3 | 5 => 3
  | 6 => 2 | 7 => 6 | 8 => 6 | 17 => 8 | 15 => 17 | 16 => 17
  | 11 => 15 | 9 => 11 | 10 => 11 | 12 => 9 | 13 => 12 | 14 => 12
  | _ => 0

def depthVert (v : Fin 18) : ℕ :=
  match v.val with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2
  | 6 => 2 | 7 => 3 | 8 => 3 | 17 => 4 | 15 => 5 | 16 => 5
  | 11 => 6 | 9 => 7 | 10 => 7 | 12 => 8 | 13 => 9 | 14 => 9
  | _ => 0

lemma q16 : ∀ v : Fin 18, v ≠ 0 →
    q1 v (q15 v) = true ∧ depthVert (q15 v) < depthVert v := by decide

lemma q17 : ∀ v : Fin 18, H.Reachable v 0 := by
  have haux : ∀ d (v : Fin 18), depthVert v ≤ d → H.Reachable v 0 := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have h0 : v = 0 := by
        revert v hv; decide
      subst h0; exact SimpleGraph.Reachable.refl 0
    | succ d ih =>
      intro v hv
      by_cases h0 : v = 0
      · subst h0; exact SimpleGraph.Reachable.refl 0
      · obtain ⟨hadj, hlt⟩ := q16 v h0
        exact SimpleGraph.Adj.reachable hadj |>.trans (ih (q15 v) (by omega))
  intro v
  exact haux 9 v (by revert v; decide)

lemma q18 : H.Connected := by
  refine ⟨fun u v => (q17 u).trans (q17 v).symm⟩

lemma q19 : ¬ Nonempty (H ≃g triangularPrism) := by
  rintro ⟨e⟩
  have hc := Fintype.card_congr e.toEquiv
  norm_num at hc

/-- The 13 edges inside the left lobe `{0..8}` of `H`. -/
def q20 : Fin 13 → Fin 18 × Fin 18
  | ⟨0, _⟩  => (0, 1)
  | ⟨1, _⟩  => (0, 2)
  | ⟨2, _⟩  => (1, 2)
  | ⟨3, _⟩  => (3, 4)
  | ⟨4, _⟩  => (3, 5)
  | ⟨5, _⟩  => (4, 5)
  | ⟨6, _⟩  => (6, 7)
  | ⟨7, _⟩  => (6, 8)
  | ⟨8, _⟩  => (7, 8)
  | ⟨9, _⟩  => (0, 3)
  | ⟨10, _⟩ => (1, 4)
  | ⟨11, _⟩ => (2, 6)
  | ⟨12, _⟩ => (5, 7)

def q21 (i : Fin 13) : Sym2 (Fin 18) :=
  let p := q20 i
  s(p.1, p.2)

lemma q22 : ∀ i : Fin 13, q1 (q20 i).1 (q20 i).2 = true := by decide

lemma q23 : ∀ i : Fin 13, (q20 i).1 < (q20 i).2 := by decide

lemma q24 : Function.Injective q20 := by
  intro i j h
  revert i j h; decide

lemma q25 : Function.Injective q21 := by
  intro i j h
  have hi := q23 i
  have hj := q23 j
  simp only [q21, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact q24 (Prod.ext h1 h2)
  · exfalso
    have : (q20 i).1 < (q20 i).1 := by
      calc (q20 i).1 < (q20 i).2 := hi
        _ = (q20 j).1 := h2
        _ < (q20 j).2 := hj
        _ = (q20 i).1 := h1.symm
    exact lt_irrefl _ this

/-- Two lobe edges are strongly compatible (can receive the same color in a strong edge coloring). -/
def q26 (i j : Fin 13) : Bool :=
  let a := (q20 i).1
  let b := (q20 i).2
  let c := (q20 j).1
  let d := (q20 j).2
  a != c && a != d && b != c && b != d &&
  !q1 a c && !q1 a d && !q1 b c && !q1 b d

/-- No 3 of the 13 lobe edges are pairwise strongly compatible (max induced matching size is 2). -/
lemma q27 :
    ∀ i j k : Fin 13, i ≠ j → i ≠ k → j ≠ k →
      q26 i j = true → q26 i k = true → q26 j k = false := by
  decide

lemma q28 {c : Sym2 (Fin 18) → Fin 6}
    (hc : ∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet, e₁ ≠ e₂ → c e₁ = c e₂ →
      ∀ u ∈ e₁, ∀ v ∈ e₂, u ≠ v ∧ ¬ H.Adj u v)
    {i j : Fin 13} (hij : i ≠ j) (hceq : c (q21 i) = c (q21 j)) :
    q26 i j = true := by
  have hi : q21 i ∈ H.edgeSet := q22 i
  have hj : q21 j ∈ H.edgeSet := q22 j
  have hne : q21 i ≠ q21 j := fun h => hij (q25 h)
  have hdisj := hc (q21 i) hi (q21 j) hj hne hceq
  set a := (q20 i).1
  set b := (q20 i).2
  set p := (q20 j).1
  set q := (q20 j).2
  have ha : a ∈ q21 i := Sym2.mem_mk_left a b
  have hb : b ∈ q21 i := Sym2.mem_mk_right a b
  have hp : p ∈ q21 j := Sym2.mem_mk_left p q
  have hq : q ∈ q21 j := Sym2.mem_mk_right p q
  obtain ⟨hac, hHac⟩ := hdisj a ha p hp
  obtain ⟨had, hHad⟩ := hdisj a ha q hq
  obtain ⟨hbc, hHbc⟩ := hdisj b hb p hp
  obtain ⟨hbd, hHbd⟩ := hdisj b hb q hq
  have hHac' : q1 a p = false := Bool.eq_false_iff.mpr hHac
  have hHad' : q1 a q = false := Bool.eq_false_iff.mpr hHad
  have hHbc' : q1 b p = false := Bool.eq_false_iff.mpr hHbc
  have hHbd' : q1 b q = false := Bool.eq_false_iff.mpr hHbd
  simp only [q26, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  exact ⟨⟨⟨⟨⟨⟨⟨hac, had⟩, hbc⟩, hbd⟩, hHac'⟩, hHad'⟩, hHbc'⟩, hHbd'⟩

lemma q29 : ¬ IsStronglyEdgeColorable H 6 := by
  rintro ⟨c, hc⟩
  have hcard_le : ∀ col : Fin 6,
      (Finset.univ.filter (fun i : Fin 13 => c (q21 i) = col)).card ≤ 2 := by
    intro col
    by_contra hgt
    have h3 : 2 < (Finset.univ.filter (fun i : Fin 13 => c (q21 i) = col)).card :=
      Nat.lt_of_not_le hgt
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ :
        ∃ i ∈ Finset.univ.filter (fun i : Fin 13 => c (q21 i) = col),
        ∃ j ∈ Finset.univ.filter (fun i : Fin 13 => c (q21 i) = col),
        ∃ k ∈ Finset.univ.filter (fun i : Fin 13 => c (q21 i) = col),
        i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      set S := Finset.univ.filter (fun i : Fin 13 => c (q21 i) = col)
      have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := h1
      have h2 : (S.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
      obtain ⟨j, hj⟩ := h2
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
      have h3' : ((S.erase i).erase j).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]; omega
      obtain ⟨k, hk⟩ := h3'
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkS : k ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      exact ⟨i, hi, j, hjS, k, hkS, hji.symm, hki.symm, hkj.symm⟩
    have hci : c (q21 i) = col := (Finset.mem_filter.mp hi).2
    have hcj : c (q21 j) = col := (Finset.mem_filter.mp hj).2
    have hck : c (q21 k) = col := (Finset.mem_filter.mp hk).2
    have h12 := q28 hc hij (hci.trans hcj.symm)
    have h13 := q28 hc hik (hci.trans hck.symm)
    have h23 := q28 hc hjk (hcj.trans hck.symm)
    have hbad := q27 i j k hij hik hjk h12 h13
    rw [h23] at hbad
    exact Bool.false_ne_true hbad.symm
  have hsum : ∑ col : Fin 6,
      (Finset.univ.filter (fun i : Fin 13 => c (q21 i) = col)).card = 13 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 13)))
      (t := (Finset.univ : Finset (Fin 6)))
      (f := fun i => c (q21 i))
      (fun _ _ => Finset.mem_univ _)
    simpa using h.symm
  have hle : ∑ col : Fin 6,
      (Finset.univ.filter (fun i : Fin 13 => c (q21 i) = col)).card ≤
      ∑ _col : Fin 6, 2 := Finset.sum_le_sum (fun col _ => hcard_le col)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2607_23462.main) := by
  intro h
  exact q29
    (h 18 H
      q18
      q5
      q12
      q14
      q19)
