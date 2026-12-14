import OMAStatements.S_mo_334310
import Mathlib
open OMA.S_mo_334310 Finset
open scoped Pointwise
private theorem bound (A D : Finset ℝ) (hd : D ⊆ A) (s : ℝ) (hs : ∀ x ∈ D, 0 < s*x) : D.card*A.card ≤ (ratios A).card + D.card := by
  classical
  let G := D ×ˢ A
  let r : ℝ × ℝ → ℝ := fun p => p.2 / p.1
  let R := G.image r
  by_cases h : R.Nonempty
  · let m := R.max' h
    let T := G.filter (fun p => r p < m)
    have nextEx (p : ℝ × ℝ) (hp : p ∈ T) : (R.filter (fun u => r p < u)).Nonempty := ⟨m, mem_filter.mpr ⟨R.max'_mem h,(mem_filter.mp hp).2⟩⟩
    let n (p : ℝ × ℝ) := if hp : p ∈ T then (R.filter (fun u => r p < u)).min' (nextEx p hp) else 0
    have hn p (hp : p ∈ T) : n p ∈ R ∧ r p < n p := by simpa [n,hp] using mem_filter.mp ((R.filter (fun u => r p < u)).min'_mem (nextEx p hp))
    let anchor (u : ℝ) := if hu : u ∈ R then (mem_image.mp hu).choose else (0,0)
    have ha u (hu : u ∈ R) : anchor u ∈ G ∧ r (anchor u) = u := by simpa [anchor,hu] using (mem_image.mp hu).choose_spec
    let f (p : ℝ × ℝ) := (p.2 + (anchor (n p)).2)/(p.1 + (anchor (n p)).1)
    have data p (hp : p ∈ T) : p ∈ G ∧ anchor (n p) ∈ G := ⟨(mem_filter.mp hp).1,(ha _ (hn p hp).1).1⟩
    have idr p (hp : p ∈ G) : r p * p.1 = p.2 := div_mul_cancel₀ _ (fun e => by have := hs _ (mem_product.mp hp).1; simp [e] at this)
    have eqf p (hp : p ∈ T) : f p * (p.1 + (anchor (n p)).1) = p.2 + (anchor (n p)).2 := by
      apply div_mul_cancel₀
      have h1 := hs _ (mem_product.mp (data p hp).1).1
      have h2 := hs _ (mem_product.mp (data p hp).2).1
      intro e; have := add_pos h1 h2; rw [← mul_add,e,mul_zero] at this; exact lt_irrefl _ this
    have interval p (hp : p ∈ T) : r p < f p ∧ f p < n p := by
      let q := anchor (n p)
      have h1 := hs _ (mem_product.mp (data p hp).1).1
      have h2 : 0 < s*q.1 := hs _ (mem_product.mp (data p hp).2).1
      have e1 := idr p (data p hp).1
      have e2 : n p * q.1 = q.2 := by rw [← (ha _ (hn p hp).1).2]; exact idr _ (data p hp).2
      have e3 : f p * (p.1 + q.1) = p.2 + q.2 := eqf p hp
      have bal : (f p-r p)*(s*p.1) = (n p-f p)*(s*q.1) := by linear_combination s*e3 - s*e1 - s*e2
      have lt := (hn p hp).2
      constructor <;> by_contra! bad
      · nlinarith
      · nlinarith
    have sep p q (hp : p ∈ T) (hq : q ∈ T) (hl : r p < r q) : f p < f q := by
      have hq' : r q ∈ R := mem_image_of_mem _ (data q hq).1
      have le : n p ≤ r q := by simp only [n,dif_pos hp]; exact min'_le _ _ (mem_filter.mpr ⟨hq',hl⟩)
      exact lt_trans (interval p hp).2 (lt_of_le_of_lt le (interval q hq).1)
    have ht : T.card ≤ (ratios A).card := by
      apply card_le_card_of_injOn f
      · intro p hp
        obtain ⟨a,b⟩ := mem_product.mp (data p hp).1
        obtain ⟨c,d⟩ := mem_product.mp (data p hp).2
        apply mem_image.mpr
        refine ⟨(p.2 + (anchor (n p)).2, p.1 + (anchor (n p)).1),mem_product.mpr ⟨add_mem_add b d,mem_erase.mpr ⟨?_,add_mem_add (hd a) (hd c)⟩⟩,rfl⟩
        change p.1 + (anchor (n p)).1 ≠ 0
        intro e; have := add_pos (hs _ a) (hs _ c); rw [← mul_add,e,mul_zero] at this; exact lt_irrefl _ this
      · intro p hp q hq he
        have hr : r p = r q := le_antisymm (le_of_not_gt (fun l => (sep q p hq hp l).ne he.symm)) (le_of_not_gt (fun l => (sep p q hp hq l).ne he))
        have heq : n p = n q := by simp [n,show p ∈ T from hp,show q ∈ T from hq,hr]
        have e := eqf p hp; rw [he,heq] at e
        have i := idr p (data p hp).1; rw [hr] at i
        have j := idr q (data q hq).1
        have k := eqf q hq
        have prod : (f q-r q)*(p.1-q.1) = 0 := by linear_combination e-k-i+j
        have hx := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr (interval q hq).1.ne'))
        exact Prod.ext hx (by rw [← i,← j,hx])
    have rest : (G.filter (fun p => ¬ r p < m)).card ≤ D.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro p hp q hq he
        have aux x (hx : x ∈ G.filter (fun p => ¬ r p < m)) : x.2 = m*x.1 := by
          have hh := mem_filter.mp hx
          have eq : r x = m := le_antisymm (R.le_max' _ (mem_image_of_mem r hh.1)) (le_of_not_gt hh.2)
          rw [← eq]; exact (idr x hh.1).symm
        exact Prod.ext he (by rw [aux p hp,aux q hq,he])
    have tot := card_filter_add_card_filter_not (s := G) (fun p => r p < m)
    change T.card + _ = G.card at tot
    rw [show G.card = D.card*A.card from card_product ..] at tot
    omega
  · have : G = ∅ := by by_contra k; obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr k; exact h ⟨_,mem_image_of_mem r hp⟩
    have e : D.card*A.card = 0 := by rw [← card_product]; change G.card = 0; simp [this]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_334310.main := by
  classical
  refine ⟨1/8,by norm_num,?_⟩
  intro A h
  let P := A.filter (0 < ·)
  let N := A.filter (· < 0)
  have p := bound A P (filter_subset ..) 1 (by intro x hx; simpa using (mem_filter.mp hx).2)
  have n := bound A N (filter_subset ..) (-1) (by intro x hx; simpa using (mem_filter.mp hx).2)
  have sub : A ⊆ (P ∪ N) ∪ {0} := by
    intro x hx
    rcases lt_trichotomy x 0 with l|e|g
    · simp [P,N,hx,l]
    · simp [e]
    · simp [P,N,hx,g]
  have hc := card_le_card sub
  have hc' : A.card ≤ P.card + N.card + 1 := by grw [hc,card_union_le,card_union_le]; simp
  have hm := Nat.mul_le_mul_right A.card hc'
  have up : P.card + N.card ≤ A.card := by
    rw [← card_union_of_disjoint (show Disjoint P N by simp [P,N,disjoint_left]; grind)]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have key : A.card^2 ≤ 2*(ratios A).card + 2*A.card := by simp only [Nat.add_mul,one_mul] at hm; nlinarith
  have key' : (A.card : ℝ)^2 ≤ 2*((ratios A).card : ℝ) + 2*A.card := by exact_mod_cast key
  have h' : (4:ℝ) ≤ A.card := by exact_mod_cast h
  nlinarith
