import OMAStatements.S_mo_363198
/- References:
Max Alekseyev, pair-counting lower bound, MathOverflow (2020), https://mathoverflow.net/questions/363026
Lawrence G. Chouinard II, Partitions of the 4-subsets of a 13-set into disjoint projective planes (1983), https://doi.org/10.1016/0012-365X(83)90045-6
Emre Kolotoğlu and Spyros S. Magliveras, On large sets of projective planes of orders 3 and 4 (2013), https://www.sciencedirect.com/science/article/pii/S0012365X1300263X
Peter Keevash, The existence of designs II, Theorem 1.2 (2018), https://arxiv.org/abs/1802.05900
-/

namespace QuadColoringProof
open Finset OMA.S_mo_363198.QuadColoring

def Packing {n : ℕ} (s : Finset (Block n)) : Prop :=
  ∀ A ∈ s, ∀ B ∈ s, 2 ≤ (A.val ∩ B.val).card → A = B

def through {n : ℕ} (s : Finset (Block n)) (t : Finset (Fin n)) : Finset (Block n) :=
  s.filter (fun A => t ⊆ A.val)

def fiber {n m : ℕ} (s : Finset (Block n)) (c : Block n → Fin m) (j : Fin m) :
    Finset (Block n) :=
  s.filter (fun A => c A = j)

theorem fiber_packing {n m : ℕ} {c : Block n → Fin m} (h : Good c)
    (s : Finset (Block n)) (j : Fin m) : Packing (fiber s c j) := by
  intro A hA B hB hab
  exact h A B ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm) hab

theorem pair_le_inter {n : ℕ} {x y : Fin n} (hne : x ≠ y)
    {A B : Finset (Fin n)} (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) :
    2 ≤ (A ∩ B).card := by
  have h : {x,y} ⊆ A ∩ B := by simp [insert_subset_iff, hxA, hyA, hxB, hyB]
  simpa [card_pair hne] using card_le_card h

theorem card_through {n : ℕ} (t : Finset (Fin n)) (ht : t.card ≤ 4) :
    (through univ t).card = (n - t.card).choose (4 - t.card) := by
  classical
  let u : Finset (Fin n) := univ \ t
  have ht' : t ⊆ (univ : Finset (Fin n)) := subset_univ _
  have hu : u.card = n - t.card := by simpa [u] using card_sdiff_of_subset ht'
  rw [← hu, ← card_powersetCard (4 - t.card) u]
  have hdisj : ∀ v ∈ u.powersetCard (4 - t.card), Disjoint t v :=
    fun v hv => sdiff_disjoint.symm.mono_right (mem_powersetCard.mp hv).1
  have hvcard : ∀ v ∈ u.powersetCard (4 - t.card), (t ∪ v).card = 4 := by
    intro v hv
    rw [card_union_of_disjoint (hdisj v hv), (mem_powersetCard.mp hv).2]
    omega
  refine card_bij' (fun A _ => A.val \ t) (fun v hv => ⟨t ∪ v, hvcard v hv⟩) ?_ ?_ ?_ ?_
  · intro A hA
    have hsub : t ⊆ A.val := (mem_filter.mp hA).2
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),
      by rw [card_sdiff_of_subset hsub, A.property]⟩
  · intro v hv
    simp [through, subset_union_left]
  · intro A hA
    apply Subtype.ext
    have hsub : t ⊆ A.val := (mem_filter.mp hA).2
    simpa [union_comm] using sdiff_union_of_subset hsub
  · intro v hv
    exact union_sdiff_cancel_left (hdisj v hv)

theorem blocks_card (n : ℕ) : (univ : Finset (Block n)).card = n.choose 4 := by
  simpa only [through, empty_subset, filter_true, card_empty, Nat.sub_zero] using
    card_through (∅ : Finset (Fin n)) (Nat.zero_le 4)

theorem sum_fibers {n m : ℕ} (s : Finset (Block n)) (c : Block n → Fin m) :
    ∑ j : Fin m, (fiber s c j).card = s.card := by
  simpa [fiber] using sum_card_fiberwise_eq_card_filter s (univ : Finset (Fin m)) c

theorem color_count {n m : ℕ} {s : Finset (Block n)} {c : Block n → Fin m} {q : ℕ}
    (h : ∀ j, (fiber s c j).card ≤ q) : s.card ≤ m * q := by
  rw [← sum_fibers s c]
  simpa using sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => h j)

def atPoint {n : ℕ} (s : Finset (Block n)) (x : Fin n) : Finset (Block n) :=
  s.filter (fun A => x ∈ A.val)

theorem sum_degrees {n : ℕ} (s : Finset (Block n)) :
    ∑ x : Fin n, (atPoint s x).card = s.card * 4 := by
  unfold atPoint
  simp only [card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro A hA
  rw [← card_filter]
  have he : (univ.filter (fun x : Fin n => x ∈ A.val)) = A.val := by ext; simp
  rw [he, A.property]

theorem links_disjoint {n : ℕ} {s : Finset (Block n)} (h : Packing s) (x : Fin n) :
    (↑(atPoint s x) : Set (Block n)).PairwiseDisjoint (fun A => A.val.erase x) := by
  intro A hA B hB hne
  change A ∈ atPoint s x at hA
  change B ∈ atPoint s x at hB
  obtain ⟨hAs,hAx⟩ := mem_filter.mp hA
  obtain ⟨hBs,hBx⟩ := mem_filter.mp hB
  change Disjoint (A.val.erase x) (B.val.erase x)
  rw [disjoint_left]
  intro y hyA hyB
  obtain ⟨hyx, hyA⟩ := mem_erase.mp hyA
  obtain ⟨_, hyB⟩ := mem_erase.mp hyB
  exact hne (h A hAs B hBs (pair_le_inter hyx hyA hAx hyB hBx))

theorem link_count {n : ℕ} {s : Finset (Block n)} (h : Packing s) (x : Fin n) :
    ((atPoint s x).biUnion (fun A => A.val.erase x)).card = (atPoint s x).card * 3 := by
  rw [card_biUnion (links_disjoint h x)]
  apply sum_const_nat
  intro A hA
  rw [card_erase_of_mem (mem_filter.mp hA).2, A.property]

theorem point_bound {n : ℕ} {s : Finset (Block n)} (h : Packing s) (x : Fin n) :
    (atPoint s x).card ≤ (n-1)/3 := by
  have hs : (atPoint s x).biUnion (fun A => A.val.erase x) ⊆ univ.erase x := by
    intro y hy
    obtain ⟨A,hA,hy⟩ := mem_biUnion.mp hy
    simp [(mem_erase.mp hy).1]
  have hc := card_le_card hs
  rw [link_count h, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hc
  exact (Nat.le_div_iff_mul_le (by decide)).2 hc

theorem packing_bound {n : ℕ} {s : Finset (Block n)} (h : Packing s) :
    s.card ≤ n*((n-1)/3)/4 := by
  apply (Nat.le_div_iff_mul_le (by decide)).2
  rw [← sum_degrees]
  simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ => point_bound h x)

theorem global_bound {n m : ℕ} (c : Block n → Fin m) (h : Good c) :
    n.choose 4 ≤ m*(n*((n-1)/3)/4) := by
  rw [← blocks_card]
  exact color_count (fun j => packing_bound (fiber_packing h univ j))

theorem vertex_bound {n m : ℕ} (hn : 4 ≤ n) {c : Block n → Fin m} (h : Good c) :
    (n-1).choose 3 ≤ m*((n-1)/3) := by
  let x : Fin n := ⟨0, by omega⟩
  have hc := card_through {x} (by simp)
  rw [card_singleton] at hc
  rw [← hc]
  refine color_count (c := c) (fun j => ?_)
  have he : fiber (through univ {x}) c j = atPoint (fiber univ c j) x := by
    ext A
    simp [fiber, through, atPoint, and_comm]
  rw [he]
  exact point_bound (fiber_packing h univ j) x

theorem twice_choose (a : ℕ) : 2 * a.choose 2 = a * (a-1) := by
  simpa [Nat.mul_comm, Nat.choose_one_right] using
    (Nat.choose_mul (n := a) (k := 2) (s := 1) (by decide))

theorem six_choose (a : ℕ) : 6 * a.choose 3 = a * (a-1) * (a-2) := by
  have h : a.choose 3 * 3 = a * (a-1).choose 2 := by
    simpa [Nat.choose_one_right] using
      (Nat.choose_mul (n := a) (k := 3) (s := 1) (by decide))
  calc
    6 * a.choose 3 = 2 * (a.choose 3 * 3) := by ring
    _ = a * (2 * (a-1).choose 2) := by rw [h]; ring
    _ = a * (a-1) * (a-2) := by rw [twice_choose, Nat.sub_sub, ← Nat.mul_assoc]

theorem residue_bounds {n m : ℕ} (hn : 4 ≤ n) (c : Block n → Fin m) (h : Good c) :
    (n % 3 = 0 → (n-1)*(n-2) ≤ 2*m) ∧ (n % 3 = 2 → (n-1)*(n-3) ≤ 2*m) := by
  let q := (n-1)/3
  have hq : 0 < 3*q := by dsimp [q]; omega
  have hb := Nat.mul_le_mul_left 6 (vertex_bound hn h)
  rw [six_choose] at hb
  change (n-1) * (n-1-1) * (n-1-2) ≤ 6 * (m * q) at hb
  simp only [Nat.sub_sub] at hb
  constructor
  · intro hr
    have he : n-3 = 3*q := by dsimp [q]; omega
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [he] at hb
    convert hb using 1; ring
  · intro hr
    have he : n-2 = 3*q := by dsimp [q]; omega
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [he] at hb
    convert hb using 1 <;> ring

-- Counting quadruples through a pair gives the universal lower bound.
theorem pair_inj {n m : ℕ} {c : Block n → Fin m} (h : Good c)
    (T : Pair n) : Set.InjOn c (↑(through univ T.val) : Set (Block n)) := by
  intro A hA B hB hab
  change A ∈ through univ T.val at hA
  change B ∈ through univ T.val at hB
  apply h A B hab
  rw [← T.property]
  exact card_le_card (subset_inter (mem_filter.mp hA).2 (mem_filter.mp hB).2)

theorem pair_lower {n m : ℕ} (hn : 4 ≤ n) {c : Block n → Fin m} (h : Good c) :
    (n-2).choose 2 ≤ m := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let T : Pair n := ⟨{x,y}, card_pair (by intro e; exact Nat.zero_ne_one (congrArg Fin.val e))⟩
  have hcard := card_through T.val (by rw [T.property]; decide)
  rw [T.property] at hcard
  rw [← hcard, ← Fintype.card_fin m, ← card_univ]
  exact card_le_card_of_injOn c (fun _ _ => mem_univ _) (pair_inj h T)

theorem good_iff_large {n : ℕ} (c : Block n → Fin ((n-2).choose 2)) :
    Good c ↔ Large c := by
  constructor
  · intro h j T
    have hj : (through univ T.val).image c = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn (pair_inj h T),
        card_through T.val (by rw [T.property]; decide), T.property,
        card_univ, Fintype.card_fin]
    obtain ⟨A, hA, hAj⟩ := mem_image.mp (hj ▸ mem_univ j)
    refine ⟨A, ⟨hAj, (mem_filter.mp hA).2⟩, ?_⟩
    intro B hB
    exact pair_inj h T (mem_filter.mpr ⟨mem_univ _, hB.2⟩) hA (hB.1.trans hAj.symm)
  · intro h A B hc hab
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hab
    obtain ⟨C, _, hC⟩ := h (c A) ⟨T,hTc⟩
    exact (hC A ⟨rfl, hT.trans inter_subset_left⟩).trans
      (hC B ⟨hc.symm, hT.trans inter_subset_right⟩).symm

theorem large_mod {n : ℕ} (hn : 4 ≤ n)
    {c : Block n → Fin ((n-2).choose 2)} (hl : Large c) :
    n%12 = 1 ∨ n%12 = 4 := by
  let j : Fin ((n-2).choose 2) := ⟨0, Nat.choose_pos (by omega)⟩
  let s := fiber univ c j
  have hpack : Packing s := fiber_packing ((good_iff_large c).2 hl) univ j
  have hlink (x : Fin n) :
      ((atPoint s x).biUnion (fun A => A.val.erase x)) = univ.erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨A, hA, hy⟩ := mem_biUnion.mp hy
      simp [(mem_erase.mp hy).1]
    · intro hy
      have hne := (mem_erase.mp hy).1
      obtain ⟨A, ⟨hAj, hA⟩, _⟩ := hl j ⟨{y,x}, card_pair hne⟩
      have hAy : y ∈ A.val := hA (by simp)
      have hAx : x ∈ A.val := hA (by simp)
      exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hAj⟩, hAx⟩,
        mem_erase.mpr ⟨hne,hAy⟩⟩
  have hdegree (x : Fin n) : (atPoint s x).card * 3 = n-1 := by
    rw [← link_count hpack x, hlink x, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  let x : Fin n := ⟨0, by omega⟩
  have hm3 := hdegree x
  have hcongr : n%3 = 1 := by omega
  have hsum := sum_degrees s
  have he : ∀ y : Fin n, (atPoint s y).card = (n-1)/3 := fun y => by
    have hd := hdegree y
    omega
  have hsd : ∑ y : Fin n, (atPoint s y).card = n * ((n-1)/3) := by
    simpa only [card_univ, Fintype.card_fin] using
      sum_const_nat (s := (univ : Finset (Fin n))) (fun y _ => he y)
  rw [hsd] at hsum
  have hmul : (n * ((n-1)/3)) % 4 = 0 := by rw [hsum]; omega
  rw [Nat.mul_mod] at hmul
  have hr : n%12 < 12 := Nat.mod_lt _ (by decide)
  have hcases : n%12 = 1 ∨ n%12 = 4 ∨ n%12 = 7 ∨ n%12 = 10 := by omega
  rcases hcases with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have h₁ : n%4 = 3 := by omega
    have h₂ : (n-1)/3%4 = 2 := by omega
    simp [h₁,h₂] at hmul
  · have h₁ : n%4 = 2 := by omega
    have h₂ : (n-1)/3%4 = 3 := by omega
    simp [h₁,h₂] at hmul

theorem restrict {n N m : ℕ} (hn : n ≤ N) (h : Feasible N m) : Feasible n m := by
  obtain ⟨c,hc⟩ := h
  let e := Fin.castLEEmb hn
  let f : Block n → Block N := fun A => ⟨A.val.map e, by rw [card_map, A.property]⟩
  refine ⟨c ∘ f, ?_⟩
  intro A B he hi
  have hI : 2 ≤ ((f A).val ∩ (f B).val).card := by
    change 2 ≤ (A.val.map e ∩ B.val.map e).card
    rw [← map_inter, card_map]
    exact hi
  exact Subtype.ext (map_injective _ (congrArg Subtype.val (hc (f A) (f B) he hI)))

theorem feasible_of_large {n : ℕ} (h : LargeAt n) : Feasible n ((n-2).choose 2) :=
  let ⟨c,hc⟩ := h
  ⟨c,(good_iff_large c).2 hc⟩

theorem minimum_from_large {n : ℕ} (hn : 4 ≤ n) (h : LargeAt n) :
    Minimum n ((n-2).choose 2) := by
  refine ⟨feasible_of_large h, ?_⟩
  rintro m ⟨c,hc⟩
  exact pair_lower hn hc

theorem minimum_before_large {n : ℕ} (hn : 4 ≤ n) (h3 : n%3 = 0)
    (h : LargeAt (n+1)) : Minimum n ((n-1).choose 2) := by
  have hf := restrict (Nat.le_succ n) (feasible_of_large h)
  have he : n+1-2 = n-1 := by omega
  rw [he] at hf
  refine ⟨hf, ?_⟩
  rintro m ⟨c,hc⟩
  have hb := (residue_bounds hn c hc).1 h3
  rw [← show (n-1)-1 = n-2 by omega, ← twice_choose] at hb
  omega

theorem eventual_bounds {N₀ : ℕ}
    (hex : ∀ N, N₀ ≤ N → (N%12=1 ∨ N%12=4) → LargeAt N)
    (n : ℕ) (hn : 4 ≤ n) (hN : N₀ ≤ n) :
    (∃ m, Minimum n m ∧ (n-2).choose 2 ≤ m ∧ m ≤ (n+6).choose 2) ∧
      ((n%12=1 ∨ n%12=4) → Minimum n ((n-2).choose 2)) ∧
      ((n%12=0 ∨ n%12=3) → Minimum n ((n-1).choose 2)) := by
  classical
  let r := n%12
  let d := if r ≤ 1 then 1-r else if r ≤ 4 then 4-r else 13-r
  have hr : r < 12 := Nat.mod_lt _ (by decide)
  have hd : d ≤ 8 ∧ ((n+d)%12 = 1 ∨ (n+d)%12 = 4) := by
    dsimp [d]; split
    · dsimp [r] at *; omega
    · split <;> (dsimp [r] at *; omega)
  have hlarge := hex (n+d) (by omega) hd.2
  have hupper := restrict (show n ≤ n+d by omega) (feasible_of_large hlarge)
  have hnonempty : ∃ m, Feasible n m := ⟨_,hupper⟩
  refine ⟨?_, ?_, ?_⟩
  · let m := Nat.find hnonempty
    have hm : Feasible n m := Nat.find_spec hnonempty
    refine ⟨m, ⟨hm, fun p hp => Nat.find_min' hnonempty hp⟩, ?_, ?_⟩
    · obtain ⟨c,hc⟩ := hm
      exact pair_lower hn hc
    · exact (Nat.find_min' hnonempty hupper).trans (Nat.choose_le_choose 2 (by omega))
  · intro h
    exact minimum_from_large hn (hex n hN h)
  · intro h
    apply minimum_before_large hn (by omega)
    apply hex (n+1) (by omega)
    omega

-- Count intersecting pairs of blocks to sharpen the small packing bounds.
theorem counted_intersections {n : ℕ} {s : Finset (Block n)} (h : Packing s) :
    (∑ x : Fin n, (atPoint s x).card.choose 2) ≤ s.card.choose 2 := by
  let links (x : Fin n) := (atPoint s x).powersetCard 2
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint links := by
    intro x _ y _ hxy
    change Disjoint (links x) (links y)
    rw [disjoint_left]
    intro T hx hy
    obtain ⟨hx,ht⟩ := mem_powersetCard.mp hx
    have hy := (mem_powersetCard.mp hy).1
    obtain ⟨A,B,hAB,rfl⟩ := card_eq_two.mp ht
    have hAx := mem_filter.mp (hx (by simp : A ∈ ({A,B} : Finset (Block n))))
    have hAy := mem_filter.mp (hy (by simp : A ∈ ({A,B} : Finset (Block n))))
    have hBx := mem_filter.mp (hx (by simp : B ∈ ({A,B} : Finset (Block n))))
    have hBy := mem_filter.mp (hy (by simp : B ∈ ({A,B} : Finset (Block n))))
    exact hAB (h A hAx.1 B hBx.1 (pair_le_inter hxy hAx.2 hAy.2 hBx.2 hBy.2))
  have hs : (univ.biUnion links) ⊆ s.powersetCard 2 := by
    intro T hT
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hT
    obtain ⟨hx,ht⟩ := mem_powersetCard.mp hx
    exact mem_powersetCard.mpr ⟨fun A hA => (mem_filter.mp (hx hA)).1, ht⟩
  have hc := card_le_card hs
  rw [card_biUnion hd, card_powersetCard] at hc
  simpa [links, card_powersetCard] using hc

theorem degree_arithmetic (d : ℕ) : 2*d ≤ d.choose 2+3 := by
  rcases d with _ | _ | d
  · decide
  · decide
  · induction d with
    | zero => decide
    | succ d ih =>
      change 2*d.succ.succ.succ ≤ d.succ.succ.succ.choose 2+3
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change 2 * (d+1+1+1) ≤ (d+1+1) + (d+1+1).choose 2 + 3
      omega

theorem packing_small {n : ℕ} {s : Finset (Block n)} (h : Packing s) :
    8*s.card ≤ s.card.choose 2 + 3*n := by
  have hb := sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ =>
    degree_arithmetic (atPoint s x).card)
  rw [← mul_sum, sum_degrees, sum_add_distrib] at hb
  have hs : ∑ _ : Fin n, (3 : ℕ) = n * 3 := by
    simpa only [card_univ, Fintype.card_fin] using
      (sum_const_nat (s := (univ : Finset (Fin n))) (fun _ _ => rfl : ∀ x ∈ univ, (3 : ℕ) = 3))
  rw [hs] at hb
  have hh := counted_intersections h
  omega

theorem packing10 {s : Finset (Block 10)} (h : Packing s) : s.card ≤ 5 := by
  have hb := packing_small h
  have hc := packing_bound h
  change s.card ≤ 7 at hc
  generalize s.card = k at *
  interval_cases k <;> norm_num [Nat.choose] at *

theorem packing11 {s : Finset (Block 11)} (h : Packing s) : s.card ≤ 6 := by
  have hb := packing_small h
  have hc := packing_bound h
  change s.card ≤ 8 at hc
  generalize s.card = k at *
  interval_cases k <;> norm_num [Nat.choose] at *

theorem lower10 {m : ℕ} (h : Feasible 10 m) : 42 ≤ m := by
  obtain ⟨c,hc⟩ := h
  have hb := color_count (s := (univ : Finset (Block 10))) (c := c)
    (fun j => packing10 (fiber_packing hc univ j))
  rw [blocks_card] at hb
  change 210 ≤ m * 5 at hb
  omega

theorem lower11 {m : ℕ} (h : Feasible 11 m) : 55 ≤ m := by
  obtain ⟨c,hc⟩ := h
  have hb := color_count (s := (univ : Finset (Block 11))) (c := c)
    (fun j => packing11 (fiber_packing hc univ j))
  rw [blocks_card] at hb
  change 330 ≤ m * 6 at hb
  omega

theorem lower12 {m : ℕ} (h : Feasible 12 m) : 55 ≤ m := by
  obtain ⟨c,hc⟩ := h
  have hb := global_bound c hc
  change 495 ≤ m * 9 at hb
  omega

theorem lower13 {m : ℕ} (h : Feasible 13 m) : 55 ≤ m := by
  obtain ⟨c,hc⟩ := h
  exact pair_lower (by decide) hc

-- Encode each block by its point mask. Each row is a color class.
def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val = true)

theorem mask_of_finset {n : ℕ} (s : Finset (Fin n)) :
    ∃ a < 2^n, decode n a = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Nat.two_pow_pos _, by ext i; simp [decode]⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha, rfl⟩ := ih
    refine ⟨2^i.val ||| a, Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ha, ?_⟩
    ext j
    simp only [decode, mem_filter, mem_univ, true_and, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, mem_insert, ← Fin.val_inj, eq_comm (a := i.val)]

def rowCheck (n : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest => rest.all (fun b => decide ((decode n a ∩ decode n b).card ≤ 1)) &&
      rowCheck n rest

theorem row_check_sound {n : ℕ} {row : List ℕ} (h : rowCheck n row = true)
    {a b : ℕ} (ha : a ∈ row) (hb : b ∈ row) (hab : a ≠ b) :
    (decode n a ∩ decode n b).card ≤ 1 := by
  induction row with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hall, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hx := List.all_eq_true.mp hall
    rcases List.mem_cons.mp ha with he | ha'
    · subst a
      exact of_decide_eq_true (hx b (List.mem_cons.mp hb |>.resolve_left (Ne.symm hab)))
    · rcases List.mem_cons.mp hb with he | hb'
      · subst b
        rw [inter_comm]
        exact of_decide_eq_true (hx a ha')
      · exact ih hrest ha' hb'

def bucket (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => (if a / 256 = k then 2^(a%256) else 0) ||| bucket k rest

theorem mem_of_bucket_bit {k : ℕ} {as : List ℕ} {r : ℕ}
    (h : (bucket k as).testBit r = true) : 256*k+r ∈ as := by
  induction as with
  | nil => simp [bucket] at h
  | cons a rest ih =>
    simp only [bucket, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i hk
        have he : a % 256 = r := by simpa [Nat.testBit_two_pow] using h
        exact List.mem_cons.mpr (Or.inl (by omega))
      · simp at h
    · exact List.mem_cons.mpr (Or.inr (ih h))

def coverCheck (n : ℕ) (rows : List (List ℕ)) (k : ℕ) : Bool :=
  let bits := bucket k rows.flatten
  (List.range 256).all (fun r =>
    if (decode n (256*k+r)).card = 4 then bits.testBit r else true)

theorem feasible_of_rows {n m : ℕ} (rows : List (List ℕ))
    (hlen : rows.length = m)
    (hrows : ∀ i (hi : i < rows.length), rowCheck n rows[i] = true)
    (hc : ∀ k < 2^n/256, coverCheck n rows k = true)
    (hn : 256 ∣ 2^n) : Feasible n m := by
  classical
  have covers (A : Block n) : ∃ i, ∃ hi : i < rows.length, ∃ a ∈ rows[i], decode n a = A.val := by
    obtain ⟨a, ha, hA⟩ := mask_of_finset A.val
    let k := a/256
    let r := a%256
    have hkr : 256*k+r = a := by dsimp [k,r]; omega
    have hk : k < 2^n/256 := by
      obtain ⟨q,hq⟩ := hn
      rw [hq] at ha ⊢
      dsimp [k]
      omega
    have hr : r < 256 := Nat.mod_lt _ (by decide)
    have test := List.all_eq_true.mp (hc k hk) r (List.mem_range.mpr hr)
    change (if (decode n (256*k+r)).card = 4 then (bucket k rows.flatten).testBit r
      else true) = true at test
    rw [hkr, hA, if_pos A.property] at test
    have hm : a ∈ rows.flatten := hkr ▸ mem_of_bucket_bit test
    obtain ⟨row, hrow, hm⟩ := List.mem_flatten.mp hm
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hrow
    exact ⟨i,hi,a,hm,hA⟩
  choose i hi a ha hA using covers
  let c : Block n → Fin m := fun A => ⟨i A, hlen ▸ hi A⟩
  refine ⟨c, ?_⟩
  intro A B hcolor hinter
  have hiAB : i A = i B := congrArg Fin.val hcolor
  have hb : a B ∈ rows[i A]'(hi A) := by simpa only [hiAB] using ha B
  by_contra hne
  have hab : a A ≠ a B := by
    intro he
    apply hne
    exact Subtype.ext ((hA A).symm.trans (he ▸ hA B))
  have bound := row_check_sound (hrows (i A) (hi A)) (ha A) hb hab
  rw [hA A, hA B] at bound
  omega
def rows10 : List (List ℕ) := [
  [113, 897, 150, 298, 588],
  [99, 898, 172, 340, 537],
  [71, 900, 216, 297, 562],
  [15, 904, 177, 338, 612],
  [30, 912, 226, 293, 585],
  [60, 928, 197, 330, 531],
  [120, 960, 139, 277, 550],
  [785, 225, 294, 650, 92],
  [802, 195, 332, 660, 57],
  [836, 135, 281, 680, 114],
  [777, 142, 306, 720, 101],
  [786, 156, 356, 673, 75],
  [804, 184, 329, 706, 23],
  [840, 240, 275, 645, 46],
  [201, 801, 390, 58, 596],
  [147, 834, 396, 116, 553],
  [166, 773, 408, 105, 594],
  [204, 778, 432, 83, 549],
  [153, 788, 480, 39, 586],
  [178, 808, 449, 78, 533],
  [228, 848, 387, 29, 554],
  [169, 833, 102, 658, 284],
  [210, 771, 77, 676, 312],
  [165, 774, 27, 712, 368],
  [202, 780, 54, 657, 353],
  [149, 792, 108, 674, 323],
  [170, 816, 89, 708, 263],
  [212, 864, 51, 649, 270],
  [393, 609, 646, 90, 308],
  [402, 579, 652, 53, 360],
  [420, 519, 664, 106, 337],
  [456, 526, 688, 85, 291],
  [401, 540, 736, 43, 326],
  [418, 568, 705, 86, 269],
  [452, 624, 643, 45, 282],
  [389, 593, 154, 354, 556],
  [394, 547, 180, 325, 600],
  [404, 582, 232, 267, 561],
  [424, 525, 209, 278, 610],
  [464, 538, 163, 300, 581],
  [417, 564, 198, 344, 523],
  [450, 616, 141, 305, 534]]

set_option maxRecDepth 4096 in
theorem feasible10 : Feasible 10 42 := by
  refine feasible_of_rows rows10 rfl ?_ ?_ (by decide)
  · intro i hi
    have hi' : i < 42 := hi
    interval_cases i <;> rfl
  · intro k hk
    have hk' : k < 4 := hk
    interval_cases k <;> rfl

def rows13 : List (List ℕ) := [
  [101, 202, 404, 808, 1616, 3232, 6464, 4737, 1283, 2566, 5132, 2073, 4146],
  [141, 282, 564, 1128, 2256, 4512, 833, 1666, 3332, 6664, 5137, 2083, 4166],
  [177, 354, 708, 1416, 2832, 5664, 3137, 6274, 4357, 523, 1046, 2092, 4184],
  [275, 1158, 60, 5384, 2464, 4304, 3600, 1121, 4642, 6149, 2122, 836, 649],
  [550, 2316, 120, 2577, 4928, 417, 7200, 2242, 1093, 4107, 4244, 1672, 1298],
  [1100, 4632, 240, 5154, 1665, 834, 6209, 4484, 2186, 23, 297, 3344, 2596],
  [2200, 1073, 480, 2117, 3330, 1668, 4227, 777, 4372, 46, 594, 6688, 5192],
  [4400, 2146, 960, 4234, 6660, 3336, 263, 1554, 553, 92, 1188, 5185, 2193],
  [609, 4292, 1920, 277, 5129, 6672, 526, 3108, 1106, 184, 2376, 2179, 4386],
  [1218, 393, 3840, 554, 2067, 5153, 1052, 6216, 2212, 368, 4752, 4358, 581],
  [2436, 786, 7680, 1108, 4134, 2115, 2104, 4241, 4424, 736, 1313, 525, 1162],
  [4872, 1572, 7169, 2216, 77, 4230, 4208, 291, 657, 1472, 2626, 1050, 2324],
  [1553, 3144, 6147, 4432, 154, 269, 225, 582, 1314, 2944, 5252, 2100, 4648],
  [3106, 6288, 4103, 673, 308, 538, 450, 1164, 2628, 5888, 2313, 4200, 1105],
  [6212, 4385, 15, 1346, 616, 1076, 900, 2328, 5256, 3585, 4626, 209, 2210],
  [4233, 579, 30, 2692, 1232, 2152, 1800, 4656, 2321, 7170, 1061, 418, 4420],
  [547, 2310, 652, 4392, 2224, 6720, 1808, 449, 5250, 4117, 90, 1124, 3081],
  [1094, 4620, 1304, 593, 4448, 5249, 3616, 898, 2309, 43, 180, 2248, 6162],
  [2188, 1049, 2608, 1186, 705, 2307, 7232, 1796, 4618, 86, 360, 4496, 4133],
  [4376, 2098, 5216, 2372, 1410, 4614, 6273, 3592, 1045, 172, 720, 801, 75],
  [561, 4196, 2241, 4744, 2820, 1037, 4355, 7184, 2090, 344, 1440, 1602, 150],
  [1122, 201, 4482, 1297, 5640, 2074, 519, 6177, 4180, 688, 2880, 3204, 300],
  [2244, 402, 773, 2594, 3089, 4148, 1038, 4163, 169, 1376, 5760, 6408, 600],
  [4488, 804, 1546, 5188, 6178, 105, 2076, 135, 338, 2752, 3329, 4625, 1200],
  [785, 1608, 3092, 2185, 4165, 210, 4152, 270, 676, 5504, 6658, 1059, 2400],
  [1570, 3216, 6184, 4370, 139, 420, 113, 540, 1352, 2817, 5125, 2118, 4800],
  [3140, 6432, 4177, 549, 278, 840, 226, 1080, 2704, 5634, 2059, 4236, 1409],
  [6280, 4673, 163, 1098, 556, 1680, 452, 2160, 5408, 3077, 4118, 281, 2818],
  [4369, 1155, 326, 2196, 1112, 3360, 904, 4320, 2625, 6154, 45, 562, 5636],
  [531, 102, 2572, 216, 6192, 928, 5696, 2369, 3202, 4229, 4362, 1300, 1065],
  [1062, 204, 5144, 432, 4193, 1856, 3201, 4738, 6404, 267, 533, 2600, 2130],
  [2124, 408, 2097, 864, 195, 3712, 6402, 1285, 4617, 534, 1066, 5200, 4260],
  [4248, 816, 4194, 1728, 390, 7424, 4613, 2570, 1043, 1068, 2132, 2209, 329],
  [305, 1632, 197, 3456, 780, 6657, 1035, 5140, 2086, 2136, 4264, 4418, 658],
  [610, 3264, 394, 6912, 1560, 5123, 2070, 2089, 4172, 4272, 337, 645, 1316],
  [1220, 6528, 788, 5633, 3120, 2055, 4140, 4178, 153, 353, 674, 1290, 2632],
  [2440, 4865, 1576, 3075, 6240, 4110, 89, 165, 306, 706, 1348, 2580, 5264],
  [4880, 1539, 3152, 6150, 4289, 29, 178, 330, 612, 1412, 2696, 5160, 2337],
  [1569, 3078, 6304, 4109, 387, 58, 356, 660, 1224, 2824, 5392, 2129, 4674],
  [3138, 6156, 4417, 27, 774, 116, 712, 1320, 2448, 5648, 2593, 4258, 1157],
  [6276, 4121, 643, 54, 1548, 232, 1424, 2640, 4896, 3105, 5186, 325, 2314],
  [4361, 51, 1286, 108, 3096, 464, 2848, 5280, 1601, 6210, 2181, 650, 4628],
  [4115, 1542, 4364, 2584, 1328, 7296, 4704, 897, 2370, 2085, 170, 212, 1097],
  [39, 3084, 537, 5168, 2656, 6401, 1217, 1794, 4740, 4170, 340, 424, 2194],
  [78, 6168, 1074, 2145, 5312, 4611, 2434, 3588, 1289, 149, 680, 848, 4388],
  [156, 4145, 2148, 4290, 2433, 1031, 4868, 7176, 2578, 298, 1360, 1696, 585],
  [312, 99, 4296, 389, 4866, 2062, 1545, 6161, 5156, 596, 2720, 3392, 1170],
  [624, 198, 401, 778, 1541, 4124, 3090, 4131, 2121, 1192, 5440, 6784, 2340],
  [1248, 396, 802, 1556, 3082, 57, 6180, 71, 4242, 2384, 2689, 5377, 4680],
  [2496, 792, 1604, 3112, 6164, 114, 4169, 142, 293, 4768, 5378, 2563, 1169],
  [4992, 1584, 3208, 6224, 4137, 228, 147, 284, 586, 1345, 2565, 5126, 2338],
  [1793, 3168, 6416, 4257, 83, 456, 294, 568, 1172, 2690, 5130, 2061, 4676],
  [3586, 6336, 4641, 323, 166, 912, 588, 1136, 2344, 5380, 2069, 4122, 1161],
  [7172, 4481, 1091, 646, 332, 1824, 1176, 2272, 4688, 2569, 4138, 53, 2322],
  [6153, 771, 2182, 1292, 664, 3648, 2352, 4544, 1185, 5138, 85, 106, 4644]]

set_option maxRecDepth 4096 in
theorem covered13_0 : coverCheck 13 rows13 0 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_1 : coverCheck 13 rows13 1 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_2 : coverCheck 13 rows13 2 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_3 : coverCheck 13 rows13 3 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_4 : coverCheck 13 rows13 4 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_5 : coverCheck 13 rows13 5 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_6 : coverCheck 13 rows13 6 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_7 : coverCheck 13 rows13 7 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_8 : coverCheck 13 rows13 8 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_9 : coverCheck 13 rows13 9 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_10 : coverCheck 13 rows13 10 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_11 : coverCheck 13 rows13 11 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_12 : coverCheck 13 rows13 12 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_13 : coverCheck 13 rows13 13 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_14 : coverCheck 13 rows13 14 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_15 : coverCheck 13 rows13 15 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_16 : coverCheck 13 rows13 16 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_17 : coverCheck 13 rows13 17 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_18 : coverCheck 13 rows13 18 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_19 : coverCheck 13 rows13 19 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_20 : coverCheck 13 rows13 20 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_21 : coverCheck 13 rows13 21 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_22 : coverCheck 13 rows13 22 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_23 : coverCheck 13 rows13 23 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_24 : coverCheck 13 rows13 24 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_25 : coverCheck 13 rows13 25 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_26 : coverCheck 13 rows13 26 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_27 : coverCheck 13 rows13 27 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_28 : coverCheck 13 rows13 28 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_29 : coverCheck 13 rows13 29 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_30 : coverCheck 13 rows13 30 = true := by rfl

set_option maxRecDepth 4096 in
theorem covered13_31 : coverCheck 13 rows13 31 = true := by rfl

theorem feasible13 : Feasible 13 55 := by
  refine feasible_of_rows rows13 rfl ?_ ?_ (by decide)
  · intro i hi
    have hi' : i < 55 := hi
    interval_cases i <;> rfl
  · intro k hk
    have hk' : k < 32 := hk
    interval_cases k
    · exact covered13_0
    · exact covered13_1
    · exact covered13_2
    · exact covered13_3
    · exact covered13_4
    · exact covered13_5
    · exact covered13_6
    · exact covered13_7
    · exact covered13_8
    · exact covered13_9
    · exact covered13_10
    · exact covered13_11
    · exact covered13_12
    · exact covered13_13
    · exact covered13_14
    · exact covered13_15
    · exact covered13_16
    · exact covered13_17
    · exact covered13_18
    · exact covered13_19
    · exact covered13_20
    · exact covered13_21
    · exact covered13_22
    · exact covered13_23
    · exact covered13_24
    · exact covered13_25
    · exact covered13_26
    · exact covered13_27
    · exact covered13_28
    · exact covered13_29
    · exact covered13_30
    · exact covered13_31

end QuadColoringProof

open OMA.S_mo_363198.QuadColoring QuadColoringProof

theorem OMA.solution : type_of% @OMA.S_mo_363198.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨feasible10, fun _ => lower10⟩,
      ⟨restrict (by decide) feasible13, fun _ => lower11⟩,
      ⟨restrict (by decide) feasible13, fun _ => lower12⟩,
      ⟨feasible13, fun _ => lower13⟩⟩
  · intro n m c hc
    exact global_bound c hc
  · intro n m hn c hc
    exact residue_bounds hn c hc
  · intro n hn c
    exact ⟨good_iff_large c, fun h => large_mod hn ((good_iff_large c).1 h)⟩
  · intro N₀ h n hn hN
    exact eventual_bounds h n hn hN
  · intro h
    exact ⟨minimum_before_large (n := 15) (by decide) (by decide) h,
      minimum_from_large (n := 16) (by decide) h⟩
