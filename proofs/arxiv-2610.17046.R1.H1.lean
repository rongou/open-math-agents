import OMAReductions.R_arxiv_2610_17046_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2610.17046.lean (author @LocalSymmetry)
-- The declarations in namespace Arxiv2610 below are copied verbatim from that merged proof (the dependency
-- closure of myAdj_mod0_shift, myAdj_mod1_shift, myAdj_mod2_shift and D_eq_mod0/1/2, in their original order).
-- Namespace W4A is new: the step's moment identity for n = m + 1 >= 4 follows from those three residue-class
-- formulas after writing corner/imbalance through D, T and ratios of trinomial masses; n = 1, 2, 3 are computed.

open Filter Topology Finset

namespace Arxiv2610

noncomputable def triP (a b c : ℕ) : ℝ :=
  ((a + b + c).factorial : ℝ) /
    ((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ) * (3 : ℝ) ^ (a + b + c))

noncomputable def q (m k : ℕ) : ℝ :=
  if 2 * k ≤ m then triP (m - 2 * k) k k else 0

noncomputable def q0 (k : ℕ) : ℝ := triP k k k

noncomputable def T (m : ℕ) : ℝ := ∑ k ∈ range (m + 1), q m k

noncomputable def D (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1),
    if 3 * k < m then q m k else if m < 3 * k then -q m k else 0

lemma q_eq_zero_of_gt {m k : ℕ} (h : m < 2 * k) : q m k = 0 := by
  unfold q; rw [if_neg (by omega)]

lemma q_three_mul (k : ℕ) : q (3 * k) k = q0 k := by
  unfold q q0
  rw [if_pos (by omega)]
  have h : 3 * k - 2 * k = k := by omega
  rw [h]

lemma q_3k1 (k : ℕ) :
    q (3 * k + 1) k = ((3 * (k : ℝ) + 1) / (3 * ((k : ℝ) + 1))) * q0 k := by
  unfold q q0 triP
  rw [if_pos (by omega)]
  have hs : 3 * k + 1 - 2 * k = k + 1 := by omega
  have ha1 : (k + 1) + k + k = 3 * k + 1 := by omega
  have ha0 : k + k + k = 3 * k := by omega
  rw [hs, ha1, ha0]
  have hf3 : ((3 * k + 1).factorial : ℝ) = (3 * (k : ℝ) + 1) * ((3 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf3, hfk, pow_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  field_simp

lemma D_add_T (m : ℕ) :
    D m + T m = ∑ j ∈ range (m + 1),
      if 3 * j < m then 2 * q m j else if m < 3 * j then 0 else q m j := by
  unfold D T
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma D_eq_mod0 (k : ℕ) :
    D (3 * k) = 2 * (∑ j ∈ range (k + 1), q (3 * k) j) - T (3 * k) - q0 k := by
  have h := D_add_T (3 * k)
  have hsum : (∑ j ∈ range (3 * k + 1),
      if 3 * j < 3 * k then 2 * q (3 * k) j else if 3 * k < 3 * j then 0 else q (3 * k) j) =
      2 * (∑ j ∈ range (k + 1), q (3 * k) j) - q0 k := by
    have h1 : (∑ j ∈ range (3 * k + 1),
        if 3 * j < 3 * k then 2 * q (3 * k) j else if 3 * k < 3 * j then 0 else q (3 * k) j) =
        ∑ j ∈ range (k + 1),
          if 3 * j < 3 * k then 2 * q (3 * k) j else if 3 * k < 3 * j then 0 else q (3 * k) j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), if_pos (by omega)]
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt : ∀ j ∈ range k, (if 3 * j < 3 * k then 2 * q (3 * k) j
        else if 3 * k < 3 * j then 0 else q (3 * k) j) = 2 * q (3 * k) j := by
      intro j hj; rw [Finset.mem_range] at hj; rw [if_pos (by omega)]
    rw [Finset.sum_congr rfl hlt, ← Finset.mul_sum, if_neg (by omega), if_neg (by omega), q_three_mul]
    ring
  linarith

lemma D_eq_mod1 (k : ℕ) :
    D (3 * k + 1) = 2 * (∑ j ∈ range (k + 1), q (3 * k + 1) j) - T (3 * k + 1) := by
  have h := D_add_T (3 * k + 1)
  have hsum : (∑ j ∈ range (3 * k + 1 + 1),
      if 3 * j < 3 * k + 1 then 2 * q (3 * k + 1) j else if 3 * k + 1 < 3 * j then 0 else q (3 * k + 1) j) =
      2 * (∑ j ∈ range (k + 1), q (3 * k + 1) j) := by
    have h1 : (∑ j ∈ range (3 * k + 1 + 1),
        if 3 * j < 3 * k + 1 then 2 * q (3 * k + 1) j else if 3 * k + 1 < 3 * j then 0 else q (3 * k + 1) j) =
        ∑ j ∈ range (k + 1),
          if 3 * j < 3 * k + 1 then 2 * q (3 * k + 1) j else if 3 * k + 1 < 3 * j then 0 else q (3 * k + 1) j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), if_pos (by omega)]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos (by omega)]
  linarith

lemma D_eq_mod2 (k : ℕ) :
    D (3 * k + 2) = 2 * (∑ j ∈ range (k + 1), q (3 * k + 2) j) - T (3 * k + 2) := by
  have h := D_add_T (3 * k + 2)
  have hsum : (∑ j ∈ range (3 * k + 2 + 1),
      if 3 * j < 3 * k + 2 then 2 * q (3 * k + 2) j else if 3 * k + 2 < 3 * j then 0 else q (3 * k + 2) j) =
      2 * (∑ j ∈ range (k + 1), q (3 * k + 2) j) := by
    have h1 : (∑ j ∈ range (3 * k + 2 + 1),
        if 3 * j < 3 * k + 2 then 2 * q (3 * k + 2) j else if 3 * k + 2 < 3 * j then 0 else q (3 * k + 2) j) =
        ∑ j ∈ range (k + 1),
          if 3 * j < 3 * k + 2 then 2 * q (3 * k + 2) j else if 3 * k + 2 < 3 * j then 0 else q (3 * k + 2) j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), if_pos (by omega)]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos (by omega)]
  linarith

noncomputable def myAdj (l : ℕ) : ℝ :=
  (∑ x ∈ Finset.range (l + 1),
      ∑ y ∈ Finset.range (l - x + 1),
        let z := l - x - y
        (l.choose x : ℝ) * ((l - x).choose y : ℝ) * |(y : ℝ) - x| * |(z : ℝ) - y|) / 3 ^ l

def simplex (l : ℕ) : Finset (ℕ × ℕ) :=
  (range (l + 1) ×ˢ range (l + 1)).filter (fun p => p.1 + p.2 ≤ l)

lemma mem_simplex {l : ℕ} {p : ℕ × ℕ} : p ∈ simplex l ↔ p.1 + p.2 ≤ l := by
  simp only [simplex, mem_filter, mem_product, mem_range]
  omega

lemma triP_comm12 (a b c : ℕ) : triP a b c = triP b a c := by
  unfold triP
  have h : a + b + c = b + a + c := by omega
  rw [h]; ring

lemma triP_comm13 (a b c : ℕ) : triP a b c = triP c b a := by
  unfold triP
  have h : a + b + c = c + b + a := by omega
  rw [h]; ring

lemma triP_comm23 (a b c : ℕ) : triP a b c = triP a c b := by
  unfold triP
  have h : a + b + c = a + c + b := by omega
  rw [h]; ring

lemma choose_mul_choose_eq_triP {l x y : ℕ} (h : x + y ≤ l) :
    ((l.choose x : ℝ) * ((l - x).choose y : ℝ)) / (3 : ℝ) ^ l = triP x y (l - x - y) := by
  unfold triP
  have hsum : x + y + (l - x - y) = l := by omega
  rw [hsum]
  have hc1 : (l.choose x : ℝ) * (x.factorial : ℝ) * ((l - x).factorial : ℝ) = (l.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ l)
  have hc2 : ((l - x).choose y : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ) = ((l - x).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : y ≤ l - x)
  have h1 : (x.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (y.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((l - x - y).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((l - x).factorial : ℝ) ≠ 0 := by positivity
  have h5 : (3 : ℝ) ^ l ≠ 0 := by positivity
  rw [div_eq_div_iff h5 (by positivity)]
  have hprod : (l.choose x : ℝ) * ((l - x).choose y : ℝ) *
      ((x.factorial : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ)) = (l.factorial : ℝ) := by
    calc (l.choose x : ℝ) * ((l - x).choose y : ℝ) *
          ((x.factorial : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ))
        = (l.choose x : ℝ) * (x.factorial : ℝ) *
            (((l - x).choose y : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ)) := by ring
      _ = (l.choose x : ℝ) * (x.factorial : ℝ) * ((l - x).factorial : ℝ) := by rw [hc2]
      _ = (l.factorial : ℝ) := hc1
  linear_combination (3 : ℝ) ^ l * hprod

lemma sum_simplex_eq_nested (l : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex l, f p.1 p.2 = ∑ x ∈ range (l + 1), ∑ y ∈ range (l - x + 1), f x y := by
  unfold simplex
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  have hsub : ∑ y ∈ range (l + 1), (if x + y ≤ l then f x y else 0) =
      ∑ y ∈ range (l - x + 1), (if x + y ≤ l then f x y else 0) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro y _ hy
    rw [Finset.mem_range] at hy
    rw [if_neg (by omega)]
  rw [hsub]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_range] at hy
  rw [if_pos (by omega)]

lemma myAdj_eq_simplex (l : ℕ) :
    myAdj l = ∑ p ∈ simplex l,
      triP p.1 p.2 (l - p.1 - p.2) * |(p.2 : ℝ) - p.1| * |((l - p.1 - p.2 : ℕ) : ℝ) - p.2| := by
  unfold myAdj
  rw [Finset.sum_div,
      sum_simplex_eq_nested l (fun x y => triP x y (l - x - y) * |(y : ℝ) - x| * |((l - x - y : ℕ) : ℝ) - y|)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_range] at hy
  have hxy : x + y ≤ l := by omega
  have h := choose_mul_choose_eq_triP hxy
  rw [← h]
  ring

lemma sum_simplex_triP (l : ℕ) :
    ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) = 1 := by
  rw [sum_simplex_eq_nested l (fun x y => triP x y (l - x - y))]
  have h1 : (∑ x ∈ range (l + 1), ∑ y ∈ range (l - x + 1), triP x y (l - x - y)) =
      (∑ x ∈ range (l + 1), (l.choose x : ℝ) * (∑ y ∈ range (l - x + 1), ((l - x).choose y : ℝ))) / (3 : ℝ) ^ l := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hy
    exact (choose_mul_choose_eq_triP (by omega)).symm
  rw [h1]
  have hinner : ∀ x ∈ range (l + 1),
      (∑ y ∈ range (l - x + 1), ((l - x).choose y : ℝ)) = (2 : ℝ) ^ (l - x) := by
    intro x _
    have hp := add_pow (1 : ℝ) (1 : ℝ) (l - x)
    norm_num at hp
    simpa [one_pow, one_mul] using hp.symm
  have houter : (∑ x ∈ range (l + 1), (l.choose x : ℝ) * (2 : ℝ) ^ (l - x)) = (3 : ℝ) ^ l := by
    have hp := add_pow (1 : ℝ) (2 : ℝ) l
    norm_num at hp
    rw [hp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mul_comm]
  rw [Finset.sum_congr rfl (fun x hx => by rw [hinner x hx]), houter]
  have h3 : (3 : ℝ) ^ l ≠ 0 := by positivity
  exact div_self h3

lemma sum_simplex_swapXY (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex l, f p.1 p.2 (l - p.1 - p.2) =
      ∑ p ∈ simplex l, f p.2 p.1 (l - p.1 - p.2) := by
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_simplex] at hp ⊢; omega
  · intro p1 _ p2 _ h; ext <;> simp_all
  · intro q hq; rw [mem_simplex] at hq
    exact ⟨(q.2, q.1), mem_simplex.mpr (by omega), rfl⟩
  · intro p _; congr 1; omega

lemma sum_simplex_swapXZ (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex l, f p.1 p.2 (l - p.1 - p.2) =
      ∑ p ∈ simplex l, f (l - p.1 - p.2) p.2 p.1 := by
  refine Finset.sum_bij (fun p _ => (l - p.1 - p.2, p.2)) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_simplex] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    rw [mem_simplex] at hp1 hp2
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext <;> omega
  · intro q hq; rw [mem_simplex] at hq
    refine ⟨(l - q.1 - q.2, q.2), mem_simplex.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  · intro p hp; rw [mem_simplex] at hp
    have h : l - (l - p.1 - p.2) - p.2 = p.1 := by omega
    rw [h]

lemma sum_simplex_swapYZ (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex l, f p.1 p.2 (l - p.1 - p.2) =
      ∑ p ∈ simplex l, f p.1 (l - p.1 - p.2) p.2 := by
  refine Finset.sum_bij (fun p _ => (p.1, l - p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_simplex] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    rw [mem_simplex] at hp1 hp2
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext <;> omega
  · intro q hq; rw [mem_simplex] at hq
    refine ⟨(q.1, l - q.1 - q.2), mem_simplex.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  · intro p hp; rw [mem_simplex] at hp
    have h : l - p.1 - (l - p.1 - p.2) = p.2 := by omega
    rw [h]

lemma mul_succ_triP (a b c : ℕ) :
    ((a + 1 : ℕ) : ℝ) * triP (a + 1) b c =
      ((((a + b + c : ℕ) : ℝ) + 1) / 3) * triP a b c := by
  unfold triP
  have ha : (a + 1) + b + c = (a + b + c) + 1 := by omega
  rw [ha, Nat.factorial_succ (a + b + c), Nat.factorial_succ a, pow_succ]
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (c.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (3 : ℝ) ^ (a + b + c) ≠ 0 := by positivity
  push_cast
  field_simp

lemma sum_simplex_mul_x (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex (l + 1),
      (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2) =
      (((l : ℝ) + 1) / 3) *
        ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f (p.1 + 1) p.2 (l - p.1 - p.2) := by
  rw [Finset.mul_sum]
  have hfilt : (∑ p ∈ simplex (l + 1),
      (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2)) =
      ∑ p ∈ (simplex (l + 1)).filter (fun p => 0 < p.1),
        (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hnot
    simp only [mem_filter, not_and, not_lt, Nat.le_zero] at hnot
    rw [hnot hp]; simp
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun p _ => (p.1 + 1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_simplex] at hp; simp [mem_simplex]; omega
  · intro p1 _ p2 _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext <;> omega
  · intro q hq
    simp only [mem_filter, mem_simplex] at hq
    refine ⟨(q.1 - 1, q.2), mem_simplex.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  · intro p hp
    rw [mem_simplex] at hp
    have hsub : l + 1 - (p.1 + 1) - p.2 = l - p.1 - p.2 := by omega
    have htot : p.1 + p.2 + (l - p.1 - p.2) = l := by omega
    rw [hsub]
    have hm := mul_succ_triP p.1 p.2 (l - p.1 - p.2)
    rw [htot] at hm
    calc (((l : ℝ) + 1) / 3) * (triP p.1 p.2 (l - p.1 - p.2) * f (p.1 + 1) p.2 (l - p.1 - p.2))
        = ((((l : ℝ) + 1) / 3) * triP p.1 p.2 (l - p.1 - p.2)) * f (p.1 + 1) p.2 (l - p.1 - p.2) := by ring
      _ = ((p.1 + 1 : ℕ) : ℝ) * triP (p.1 + 1) p.2 (l - p.1 - p.2) * f (p.1 + 1) p.2 (l - p.1 - p.2) := by rw [← hm]

lemma sum_simplex_mul_y (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex (l + 1),
      (p.2 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2) =
      (((l : ℝ) + 1) / 3) *
        ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f p.1 (p.2 + 1) (l - p.1 - p.2) := by
  have h1 := sum_simplex_swapXY (l + 1) (fun a b c => (b : ℝ) * triP a b c * f a b c)
  have h2 := sum_simplex_swapXY l (fun a b c => triP a b c * f a (b + 1) c)
  rw [h1, h2]
  have h3 := sum_simplex_mul_x l (fun a b c => f b a c)
  have hL : (∑ p ∈ simplex (l + 1), (p.1 : ℝ) * triP p.2 p.1 (l + 1 - p.1 - p.2) * f p.2 p.1 (l + 1 - p.1 - p.2)) =
      ∑ p ∈ simplex (l + 1), (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.2 p.1 (l + 1 - p.1 - p.2) := by
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm12]
  have hR : (∑ p ∈ simplex l, triP p.2 p.1 (l - p.1 - p.2) * f p.2 (p.1 + 1) (l - p.1 - p.2)) =
      ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f p.2 (p.1 + 1) (l - p.1 - p.2) := by
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm12]
  rw [hL, hR]; exact h3

lemma sum_simplex_mul_z (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex (l + 1),
      ((l + 1 - p.1 - p.2 : ℕ) : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2) =
      (((l : ℝ) + 1) / 3) *
        ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f p.1 p.2 (l - p.1 - p.2 + 1) := by
  have h1 := sum_simplex_swapXZ (l + 1) (fun a b c => (c : ℝ) * triP a b c * f a b c)
  have h2 := sum_simplex_swapXZ l (fun a b c => triP a b c * f a b (c + 1))
  rw [h1, h2]
  have h3 := sum_simplex_mul_x l (fun a b c => f c b a)
  have hL : (∑ p ∈ simplex (l + 1), (p.1 : ℝ) * triP (l + 1 - p.1 - p.2) p.2 p.1 * f (l + 1 - p.1 - p.2) p.2 p.1) =
      ∑ p ∈ simplex (l + 1), (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f (l + 1 - p.1 - p.2) p.2 p.1 := by
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm13]
  have hR : (∑ p ∈ simplex l, triP (l - p.1 - p.2) p.2 p.1 * f (l - p.1 - p.2) p.2 (p.1 + 1)) =
      ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f (l - p.1 - p.2) p.2 (p.1 + 1) := by
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm13]
  rw [hL, hR]; exact h3

lemma sum_simplex_signed_moment (l : ℕ) :
    ∑ p ∈ simplex l,
      triP p.1 p.2 (l - p.1 - p.2) * (-(((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2))) =
      (l : ℝ) / 3 := by
  have hyz : (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) * ((l - p.1 - p.2 : ℕ) : ℝ))) =
      ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * ((p.1 : ℝ) * ((l - p.1 - p.2 : ℕ) : ℝ)) := by
    rw [sum_simplex_swapXY l (fun a b c => triP a b c * ((b : ℝ) * (c : ℝ)))]
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm12]
  have hrew : (∑ p ∈ simplex l,
      triP p.1 p.2 (l - p.1 - p.2) * (-(((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)))) =
      ∑ p ∈ simplex l, (p.2 : ℝ) * triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1) := by
    have hsplit : (∑ p ∈ simplex l,
        triP p.1 p.2 (l - p.1 - p.2) * (-(((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)))) =
        (∑ p ∈ simplex l, (p.2 : ℝ) * triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1)) -
        (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) * ((l - p.1 - p.2 : ℕ) : ℝ))) +
        (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * ((p.1 : ℝ) * ((l - p.1 - p.2 : ℕ) : ℝ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  rw [hrew]
  cases l with
  | zero =>
    have h0 : simplex 0 = {(0, 0)} := by decide
    rw [h0]; simp
  | succ m =>
    rw [sum_simplex_mul_y m (fun a b _ => (b : ℝ) - (a : ℝ))]
    have hxy0 : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * ((p.2 : ℝ) - p.1)) = 0 := by
      have hsw := sum_simplex_swapXY m (fun a b c => triP a b c * ((b : ℝ) - (a : ℝ)))
      have hneg : (∑ p ∈ simplex m, triP p.2 p.1 (m - p.1 - p.2) * ((p.1 : ℝ) - p.2)) =
          -(∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * ((p.2 : ℝ) - p.1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => by rw [triP_comm12]; ring
      linarith
    have hsum1 : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (((p.2 + 1 : ℕ) : ℝ) - p.1)) = 1 := by
      have hsp : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (((p.2 + 1 : ℕ) : ℝ) - p.1)) =
          (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2)) +
          (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * ((p.2 : ℝ) - p.1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by push_cast; ring
      rw [hsp, sum_simplex_triP m, hxy0, add_zero]
    rw [hsum1, mul_one]; push_cast; ring

noncomputable def Sord (l : ℕ) : ℝ :=
  ∑ p ∈ simplex l,
    if p.1 < p.2 ∧ p.2 < l - p.1 - p.2 then
      triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)
    else 0

lemma myAdj_eq_four_Sord_add (l : ℕ) :
    myAdj l = 4 * Sord l + (l : ℝ) / 3 := by
  rw [myAdj_eq_simplex]
  have hpt : ∀ a b c : ℕ,
      triP a b c * |(b : ℝ) - a| * |(c : ℝ) - b| =
        triP a b c * (-(((b : ℝ) - a) * ((c : ℝ) - b))) +
        2 * (if a < b ∧ b < c then triP a b c * ((b : ℝ) - a) * ((c : ℝ) - b) else 0) +
        2 * (if c < b ∧ b < a then triP a b c * ((b : ℝ) - a) * ((c : ℝ) - b) else 0) := by
    intro a b c
    have hmul : |(b : ℝ) - a| * |(c : ℝ) - b| = |((b : ℝ) - a) * ((c : ℝ) - b)| := (abs_mul _ _).symm
    rw [mul_assoc, hmul]
    by_cases h1 : a < b ∧ b < c
    · rw [if_pos h1, if_neg (by omega)]
      have hba : (0 : ℝ) < (b : ℝ) - a := by
        have hlt : (a : ℝ) < b := by exact_mod_cast h1.1
        linarith
      have hcb : (0 : ℝ) < (c : ℝ) - b := by
        have hlt : (b : ℝ) < c := by exact_mod_cast h1.2
        linarith
      have hp : 0 < ((b : ℝ) - a) * ((c : ℝ) - b) := mul_pos hba hcb
      rw [abs_of_pos hp]; ring
    · by_cases h2 : c < b ∧ b < a
      · rw [if_neg h1, if_pos h2]
        have hba : (b : ℝ) - a < 0 := by
          have hlt : (b : ℝ) < a := by exact_mod_cast h2.2
          linarith
        have hcb : (c : ℝ) - b < 0 := by
          have hlt : (c : ℝ) < b := by exact_mod_cast h2.1
          linarith
        have hp : 0 < ((b : ℝ) - a) * ((c : ℝ) - b) := mul_pos_of_neg_of_neg hba hcb
        rw [abs_of_pos hp]; ring
      · rw [if_neg h1, if_neg h2]
        have hnp : ((b : ℝ) - a) * ((c : ℝ) - b) ≤ 0 := by
          rcases lt_trichotomy a b with hab | hab | hab
          · have hbc : c ≤ b := by omega
            have h1' : (a : ℝ) < b := by exact_mod_cast hab
            have h2' : (c : ℝ) ≤ b := by exact_mod_cast hbc
            nlinarith
          · subst hab; simp
          · have hbc : b ≤ c := by omega
            have h1' : (b : ℝ) < a := by exact_mod_cast hab
            have h2' : (b : ℝ) ≤ c := by exact_mod_cast hbc
            nlinarith
        rw [abs_of_nonpos hnp]; ring
  have hsum : (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * |(p.2 : ℝ) - p.1| * |((l - p.1 - p.2 : ℕ) : ℝ) - p.2|) =
      (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * (-(((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)))) +
      2 * Sord l +
      2 * (∑ p ∈ simplex l,
        if l - p.1 - p.2 < p.2 ∧ p.2 < p.1 then
          triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)
        else 0) := by
    unfold Sord
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hpt p.1 p.2 (l - p.1 - p.2)
  have hrev : (∑ p ∈ simplex l,
      if l - p.1 - p.2 < p.2 ∧ p.2 < p.1 then
        triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)
      else 0) = Sord l := by
    rw [sum_simplex_swapXZ l (fun a b c => if c < b ∧ b < a then triP a b c * ((b : ℝ) - a) * ((c : ℝ) - b) else 0)]
    unfold Sord
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> try rw [triP_comm13]
    · ring
    · rfl
  rw [hsum, sum_simplex_signed_moment l, hrev]; ring

noncomputable def w2 (a b c : ℕ) : ℝ :=
  (if a < b + 1 ∧ b + 1 < c + 1 then (1 : ℝ) else 0) +
  (if a + 1 < b + 1 ∧ b + 1 < c then 1 else 0) -
  (if a + 1 < b ∧ b < c + 1 then 1 else 0) -
  (if a < b + 2 ∧ b + 2 < c then 1 else 0)

noncomputable def A2 (m : ℕ) : ℝ :=
  ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * w2 p.1 p.2 (m - p.1 - p.2)

noncomputable def A1 (n : ℕ) : ℝ :=
  ∑ p ∈ simplex n,
    if p.1 < p.2 + 1 ∧ p.2 + 1 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0

lemma Sord_double_shift (m : ℕ) :
    Sord (m + 2) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) * A2 m - (((m : ℝ) + 2) / 3) * A1 (m + 1) := by
  have hyz : (∑ p ∈ simplex (m + 2),
      (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((m + 2 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 < p.2 + 1 ∧ p.2 + 1 < (m - p.1 - p.2) + 1 then (1 : ℝ) else 0) := by
    rw [sum_simplex_mul_y (m + 1) (fun a b c => (c : ℝ) * (if a < b ∧ b < c then (1 : ℝ) else 0))]
    have h1 : (∑ p ∈ simplex (m + 1), triP p.1 p.2 (m + 1 - p.1 - p.2) *
        (((m + 1 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 + 1 ∧ p.2 + 1 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0))) =
        ∑ p ∈ simplex (m + 1), ((m + 1 - p.1 - p.2 : ℕ) : ℝ) * triP p.1 p.2 (m + 1 - p.1 - p.2) *
          (if p.1 < p.2 + 1 ∧ p.2 + 1 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, sum_simplex_mul_z m (fun a b c => if a < b + 1 ∧ b + 1 < c then (1 : ℝ) else 0)]
    push_cast; ring
  have hxy : (∑ p ∈ simplex (m + 2),
      (p.1 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        ((p.2 : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 + 1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then (1 : ℝ) else 0) := by
    rw [sum_simplex_mul_x (m + 1) (fun a b c => (b : ℝ) * (if a < b ∧ b < c then (1 : ℝ) else 0))]
    have h1 : (∑ p ∈ simplex (m + 1), triP p.1 p.2 (m + 1 - p.1 - p.2) *
        ((p.2 : ℝ) * (if p.1 + 1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0))) =
        ∑ p ∈ simplex (m + 1), (p.2 : ℝ) * triP p.1 p.2 (m + 1 - p.1 - p.2) *
          (if p.1 + 1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, sum_simplex_mul_y m (fun a b c => if a + 1 < b ∧ b < c then (1 : ℝ) else 0)]
    push_cast; ring
  have hxz : (∑ p ∈ simplex (m + 2),
      (p.1 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((m + 2 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 + 1 < p.2 ∧ p.2 < (m - p.1 - p.2) + 1 then (1 : ℝ) else 0) := by
    rw [sum_simplex_mul_x (m + 1) (fun a b c => (c : ℝ) * (if a < b ∧ b < c then (1 : ℝ) else 0))]
    have h1 : (∑ p ∈ simplex (m + 1), triP p.1 p.2 (m + 1 - p.1 - p.2) *
        (((m + 1 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 + 1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0))) =
        ∑ p ∈ simplex (m + 1), ((m + 1 - p.1 - p.2 : ℕ) : ℝ) * triP p.1 p.2 (m + 1 - p.1 - p.2) *
          (if p.1 + 1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, sum_simplex_mul_z m (fun a b c => if a + 1 < b ∧ b < c then (1 : ℝ) else 0)]
    push_cast; ring
  have hyy : (∑ p ∈ simplex (m + 2),
      (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((p.2 : ℝ) - 1) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 < p.2 + 2 ∧ p.2 + 2 < m - p.1 - p.2 then (1 : ℝ) else 0) := by
    rw [sum_simplex_mul_y (m + 1) (fun a b c => ((b : ℝ) - 1) * (if a < b ∧ b < c then (1 : ℝ) else 0))]
    have h1 : (∑ p ∈ simplex (m + 1), triP p.1 p.2 (m + 1 - p.1 - p.2) *
        ((((p.2 + 1 : ℕ) : ℝ) - 1) * (if p.1 < p.2 + 1 ∧ p.2 + 1 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0))) =
        ∑ p ∈ simplex (m + 1), (p.2 : ℝ) * triP p.1 p.2 (m + 1 - p.1 - p.2) *
          (if p.1 < p.2 + 1 ∧ p.2 + 1 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => by push_cast; ring
    rw [h1, sum_simplex_mul_y m (fun a b c => if a < b + 1 ∧ b + 1 < c then (1 : ℝ) else 0)]
    push_cast; ring
  have hy1 : (∑ p ∈ simplex (m + 2),
      (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0)) =
      (((m : ℝ) + 2) / 3) * A1 (m + 1) := by
    rw [sum_simplex_mul_y (m + 1) (fun a b c => if a < b ∧ b < c then (1 : ℝ) else 0)]
    unfold A1
    push_cast
    rw [show ((m : ℝ) + 1 + 1) / 3 = ((m : ℝ) + 2) / 3 by ring]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  have hSord : Sord (m + 2) =
      (∑ p ∈ simplex (m + 2), (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((m + 2 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) +
      (∑ p ∈ simplex (m + 2), (p.1 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        ((p.2 : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) -
      (∑ p ∈ simplex (m + 2), (p.1 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((m + 2 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) -
      (∑ p ∈ simplex (m + 2), (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((p.2 : ℝ) - 1) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) -
      (∑ p ∈ simplex (m + 2), (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0)) := by
    unfold Sord
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  rw [hSord, hyz, hxy, hxz, hyy, hy1]
  unfold A2 w2
  have hA2 : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) *
      ((if p.1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 + 1 then (1 : ℝ) else 0) +
       (if p.1 + 1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then 1 else 0) -
       (if p.1 + 1 < p.2 ∧ p.2 < m - p.1 - p.2 + 1 then 1 else 0) -
       (if p.1 < p.2 + 2 ∧ p.2 + 2 < m - p.1 - p.2 then 1 else 0))) =
      (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 + 1 then (1 : ℝ) else 0)) +
      (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 + 1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then (1 : ℝ) else 0)) -
      (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 + 1 < p.2 ∧ p.2 < m - p.1 - p.2 + 1 then (1 : ℝ) else 0)) -
      (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 < p.2 + 2 ∧ p.2 + 2 < m - p.1 - p.2 then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hA2]; ring

lemma simplex_partition (n : ℕ) :
    6 * (∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
    3 * (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
    3 * (∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
    (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = 1 := by
  set Slt := ∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0
  set Se1 := ∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0
  set Se2 := ∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0
  set Se3 := ∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0
  have hlt_bac : (∑ p ∈ simplex n, if p.2 < p.1 ∧ p.1 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapXY n (fun a b c => if b < a ∧ a < c then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm12] | rfl
  have hlt_acb : (∑ p ∈ simplex n, if p.1 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapYZ n (fun a b c => if a < c ∧ c < b then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm23] | rfl
  have hlt_cba : (∑ p ∈ simplex n, if n - p.1 - p.2 < p.2 ∧ p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapXZ n (fun a b c => if c < b ∧ b < a then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm13] | rfl
  have hlt_bca : (∑ p ∈ simplex n, if p.2 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapXY n (fun a b c => if b < c ∧ c < a then triP a b c else 0)]
    have h1 : (∑ p ∈ simplex n, if p.1 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.2 p.1 (n - p.1 - p.2) else 0) =
        ∑ p ∈ simplex n, if p.1 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0 := by
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm12] | rfl
    rw [h1, hlt_acb]
  have hlt_cab : (∑ p ∈ simplex n, if n - p.1 - p.2 < p.1 ∧ p.1 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapXY n (fun a b c => if c < a ∧ a < b then triP a b c else 0)]
    have h1 : (∑ p ∈ simplex n, if n - p.1 - p.2 < p.2 ∧ p.2 < p.1 then triP p.2 p.1 (n - p.1 - p.2) else 0) =
        ∑ p ∈ simplex n, if n - p.1 - p.2 < p.2 ∧ p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0 := by
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm12] | rfl
    rw [h1, hlt_cba]
  have he1_ac : (∑ p ∈ simplex n, if p.1 = n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Se1 := by
    rw [sum_simplex_swapYZ n (fun a b c => if a = c ∧ c < b then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm23] | rfl
  have he1_bc : (∑ p ∈ simplex n, if p.2 = n - p.1 - p.2 ∧ n - p.1 - p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Se1 := by
    rw [sum_simplex_swapXZ n (fun a b c => if b = c ∧ c < a then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by
      split_ifs with h1 h2
      · rw [triP_comm13]
      · omega
      · omega
      · rfl
  have he2_ac : (∑ p ∈ simplex n, if p.2 < p.1 ∧ p.1 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Se2 := by
    rw [sum_simplex_swapXY n (fun a b c => if b < a ∧ a = c then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm12] | rfl
  have he2_ab : (∑ p ∈ simplex n, if n - p.1 - p.2 < p.1 ∧ p.1 = p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Se2 := by
    rw [sum_simplex_swapXZ n (fun a b c => if c < a ∧ a = b then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by
      split_ifs with h1 h2
      · rw [triP_comm13]
      · omega
      · omega
      · rfl
  have htot : (∑ p ∈ simplex n, triP p.1 p.2 (n - p.1 - p.2)) =
      Slt +
      (∑ p ∈ simplex n, if p.2 < p.1 ∧ p.1 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if p.1 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if n - p.1 - p.2 < p.2 ∧ p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if p.2 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if n - p.1 - p.2 < p.1 ∧ p.1 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      Se1 +
      (∑ p ∈ simplex n, if p.1 = n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if p.2 = n - p.1 - p.2 ∧ n - p.1 - p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      Se2 +
      (∑ p ∈ simplex n, if p.2 < p.1 ∧ p.1 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if n - p.1 - p.2 < p.1 ∧ p.1 = p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      Se3 := by
    simp only [Slt, Se1, Se2, Se3]
    repeat rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    set a := p.1; set b := p.2; set c := n - p.1 - p.2
    rcases lt_trichotomy a b with hab | hab | hab <;>
    rcases lt_trichotomy b c with hbc | hbc | hbc <;>
    rcases lt_trichotomy a c with hac | hac | hac <;>
    (try omega) <;>
    simp [hab, hbc, hac, ne_of_lt, ne_of_gt, not_lt_of_ge, le_of_lt]
  rw [sum_simplex_triP n] at htot
  rw [hlt_bac, hlt_acb, hlt_cba, hlt_bca, hlt_cab, he1_ac, he1_bc, he2_ac, he2_ab] at htot
  linarith

lemma Se1_sub_Se2_eq_D (n : ℕ) :
    (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) -
    (∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) =
      D n := by
  have h1 : (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) =
      ∑ k ∈ range (n + 1), if 3 * k < n then q n k else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun k _ => (k, k)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter, mem_range, mem_simplex] at hk ⊢; exact ⟨by omega, trivial, by omega⟩
    · intro k1 _ k2 _ h; exact congrArg Prod.fst h
    · intro p hp; simp only [mem_filter, mem_range, mem_simplex] at hp ⊢
      exact ⟨p.1, ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
    · intro k hk; simp only [mem_filter, mem_range] at hk
      unfold q; rw [if_pos (by omega)]
      have h : n - k - k = n - 2 * k := by omega
      rw [h, triP_comm13]
  have h2 : (∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) =
      ∑ k ∈ range (n + 1), if n < 3 * k then q n k else 0 := by
    have hfilt : (∑ k ∈ range (n + 1), if n < 3 * k then q n k else 0) =
        ∑ k ∈ (range (n + 1)).filter (fun k => n < 3 * k ∧ 2 * k ≤ n), q n k := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset (fun k hk => by simp only [mem_filter, mem_range] at hk ⊢; exact ⟨hk.1, hk.2.1⟩) ?_
      intro k hk hnot
      simp only [mem_filter, mem_range] at hk hnot
      exact q_eq_zero_of_gt (by omega)
    rw [hfilt, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun k _ => (n - 2 * k, k)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter, mem_range, mem_simplex] at hk ⊢; exact ⟨by omega, by omega, by omega⟩
    · intro k1 _ k2 _ h; exact congrArg Prod.snd h
    · intro p hp; simp only [mem_filter, mem_range, mem_simplex] at hp ⊢
      exact ⟨p.2, ⟨by omega, by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
    · intro k hk; simp only [mem_filter, mem_range] at hk
      unfold q; rw [if_pos hk.2.2]
      have h : n - (n - 2 * k) - k = k := by omega
      rw [h]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  unfold D
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> try omega
  · ring
  · ring
  · ring

lemma Se3_eq (n : ℕ) :
    (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) =
      if n % 3 = 0 then q0 (n / 3) else 0 := by
  by_cases h : n % 3 = 0
  · rw [if_pos h]
    have hmem : (n / 3, n / 3) ∈ simplex n := mem_simplex.mpr (by omega)
    rw [Finset.sum_eq_single (n / 3, n / 3)]
    · rw [if_pos (by omega)]
      have hsub : n - n / 3 - n / 3 = n / 3 := by omega
      rw [hsub]; rfl
    · intro p hp hne
      rw [mem_simplex] at hp
      rw [if_neg]
      intro hc
      apply hne; ext <;> dsimp <;> omega
    · intro habs; exact absurd hmem habs
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_simplex] at hp
    rw [if_neg (by omega)]

lemma ray_A1_eq (m : ℕ) :
    (((m : ℝ) + 2) / 3) *
      (∑ p ∈ simplex (m + 1), if p.1 ≤ p.2 ∧ m + 1 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) =
      ∑ j ∈ range (m + 3), if 2 * j ≤ m + 2 ∧ m + 3 ≤ 3 * j then (j : ℝ) * q (m + 2) j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => p.2 + 1) ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_simplex, mem_range] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    simp only [mem_filter, mem_simplex] at hp1 hp2
    ext <;> omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    refine ⟨(m + 2 - 2 * j, j - 1), ?_, by dsimp; omega⟩
    simp only [mem_filter, mem_simplex]; omega
  · intro p hp
    simp only [mem_filter, mem_simplex] at hp
    unfold q
    rw [if_pos (by omega)]
    have h1 : m + 1 - p.1 - p.2 = p.2 + 1 := hp.2.2
    have h2 : m + 2 - 2 * (p.2 + 1) = p.1 := by omega
    rw [h1, h2, triP_comm12 p.1 (p.2 + 1) (p.2 + 1), triP_comm12 p.1 p.2 (p.2 + 1)]
    have hm := mul_succ_triP p.2 p.1 (p.2 + 1)
    have htot : p.2 + p.1 + (p.2 + 1) = m + 1 := by omega
    rw [htot] at hm
    push_cast at hm ⊢
    linarith

lemma ray_R1_eq (m : ℕ) :
    (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
      (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (m - p.1 - p.2) else 0) =
      ∑ j ∈ range (m + 3), if 2 * j ≤ m + 2 ∧ m + 6 ≤ 3 * j then (j : ℝ) * ((j : ℝ) - 1) * q (m + 2) j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => p.2 + 2) ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_simplex, mem_range] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    simp only [mem_filter, mem_simplex] at hp1 hp2
    ext <;> omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    refine ⟨(m + 2 - 2 * j, j - 2), ?_, by dsimp; omega⟩
    simp only [mem_filter, mem_simplex]; omega
  · intro p hp
    simp only [mem_filter, mem_simplex] at hp
    unfold q
    rw [if_pos (by omega)]
    have h1 : m - p.1 - p.2 = p.2 + 2 := hp.2.2
    have h2 : m + 2 - 2 * (p.2 + 2) = p.1 := by omega
    rw [h1, h2]
    have hm1 := mul_succ_triP p.2 p.1 (p.2 + 2)
    have hm2 := mul_succ_triP (p.2 + 1) p.1 (p.2 + 2)
    have ht1 : p.2 + p.1 + (p.2 + 2) = m := by omega
    have ht2 : (p.2 + 1) + p.1 + (p.2 + 2) = m + 1 := by omega
    rw [ht1] at hm1
    rw [ht2] at hm2
    rw [triP_comm12 p.1 p.2 (p.2 + 2), triP_comm12 p.1 (p.2 + 2) (p.2 + 2)]
    push_cast at hm1 hm2 ⊢
    have hcomb : (((m : ℝ) + 2) / 3) * ((((m : ℝ) + 1) / 3) * triP p.2 p.1 (p.2 + 2)) =
        ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 2) * triP (p.2 + 2) p.1 (p.2 + 2)) := by
      calc (((m : ℝ) + 2) / 3) * ((((m : ℝ) + 1) / 3) * triP p.2 p.1 (p.2 + 2))
          = (((m : ℝ) + 2) / 3) * (((p.2 : ℝ) + 1) * triP (p.2 + 1) p.1 (p.2 + 2)) := by rw [← hm1]
        _ = ((p.2 : ℝ) + 1) * ((((m : ℝ) + 1 + 1) / 3) * triP (p.2 + 1) p.1 (p.2 + 2)) := by ring
        _ = ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 1 + 1) * triP (p.2 + 1 + 1) p.1 (p.2 + 2)) := by rw [← hm2]
        _ = ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 2) * triP (p.2 + 2) p.1 (p.2 + 2)) := by ring_nf
    linarith

lemma ray_R2_eq (m : ℕ) :
    (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
      (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) =
      ∑ j ∈ range (m + 3), if 2 * j ≤ m + 2 ∧ m + 5 ≤ 3 * j then (j : ℝ) ^ 2 * q (m + 2) j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => p.2 + 1) ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_simplex, mem_range] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    simp only [mem_filter, mem_simplex] at hp1 hp2
    ext <;> omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    refine ⟨(m + 2 - 2 * j, j - 1), ?_, by dsimp; omega⟩
    simp only [mem_filter, mem_simplex]; omega
  · intro p hp
    simp only [mem_filter, mem_simplex] at hp
    unfold q
    rw [if_pos (by omega)]
    have h1 : m - p.1 - p.2 = p.2 := hp.2.2
    have h2 : m + 2 - 2 * (p.2 + 1) = p.1 := by omega
    rw [h1, h2]
    have hm1 := mul_succ_triP p.2 p.1 p.2
    have hm2 := mul_succ_triP p.2 p.1 (p.2 + 1)
    have ht1 : p.2 + p.1 + p.2 = m := by omega
    have ht2 : p.2 + p.1 + (p.2 + 1) = m + 1 := by omega
    rw [ht1] at hm1
    rw [ht2] at hm2
    rw [triP_comm12 p.1 p.2 p.2, triP_comm12 p.1 (p.2 + 1) (p.2 + 1)]
    have hcomm : triP (p.2 + 1) p.1 p.2 = triP p.2 p.1 (p.2 + 1) := triP_comm13 _ _ _
    push_cast at hm1 hm2 ⊢
    have hcomb : (((m : ℝ) + 2) / 3) * ((((m : ℝ) + 1) / 3) * triP p.2 p.1 p.2) =
        ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 1) * triP (p.2 + 1) p.1 (p.2 + 1)) := by
      calc (((m : ℝ) + 2) / 3) * ((((m : ℝ) + 1) / 3) * triP p.2 p.1 p.2)
          = (((m : ℝ) + 2) / 3) * (((p.2 : ℝ) + 1) * triP (p.2 + 1) p.1 p.2) := by rw [← hm1]
        _ = ((p.2 : ℝ) + 1) * ((((m : ℝ) + 1 + 1) / 3) * triP p.2 p.1 (p.2 + 1)) := by rw [hcomm]; ring
        _ = ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 1) * triP (p.2 + 1) p.1 (p.2 + 1)) := by rw [← hm2]
    linarith

noncomputable def singSum (m : ℕ) : ℝ :=
  ∑ p ∈ simplex m,
    ((if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
     (if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0) +
     (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 1 then 1 else 0) +
     (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (m - p.1 - p.2)

noncomputable def rayRem (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 3),
    if 2 * j ≤ m + 2 then
      ((if m + 6 ≤ 3 * j then (j : ℝ) * ((j : ℝ) - 1) else 0) -
       (if m + 5 ≤ 3 * j then (j : ℝ) ^ 2 else 0) +
       (if m + 3 ≤ 3 * j then (j : ℝ) else 0)) * q (m + 2) j
    else 0

lemma myAdj_master (m : ℕ) :
    myAdj (m + 2) =
      ((m : ℝ) + 2) / 9 - (2 * ((m : ℝ) + 2) / 3) * D (m + 1) +
      4 * ((((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) * singSum m +
           rayRem m +
           (((m : ℝ) + 2) / 18) * (if (m + 1) % 3 = 0 then q0 ((m + 1) / 3) else 0)) := by
  have hw2 : ∀ a b c : ℕ, w2 a b c =
      (if b = a + 1 ∧ b < c then (1 : ℝ) else 0) -
      (if a = b + 1 ∧ b + 2 < c then 1 else 0) +
      (if a = b ∧ c = b + 1 then 1 else 0) +
      (if a = b ∧ c = b + 2 then 1 else 0) +
      (if b = a + 1 ∧ c = b + 2 then 1 else 0) +
      (if a + 2 ≤ b ∧ c = b + 2 then 1 else 0) -
      (if a + 2 ≤ b ∧ c = b then 1 else 0) := by
    intro a b c; unfold w2
    have hab : a = b ∨ b = a + 1 ∨ a = b + 1 ∨ a + 2 ≤ b ∨ b + 2 ≤ a := by omega
    have hbc : c < b ∨ c = b ∨ c = b + 1 ∨ c = b + 2 ∨ b + 3 ≤ c := by omega
    rcases hab with rfl | rfl | rfl | hab | hab <;>
    rcases hbc with hbc | rfl | rfl | rfl | hbc <;>
    (repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]) <;> ring
  have hcancel : (∑ p ∈ simplex m, (if p.1 = p.2 + 1 ∧ p.2 + 2 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0)) =
      ∑ p ∈ simplex m, (if p.2 = p.1 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) := by
    rw [sum_simplex_swapXY m (fun a b c => if a = b + 1 ∧ b + 2 < c then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h1 h2
    · rw [triP_comm12]
    · omega
    · omega
    · rfl
  have hA2 : A2 m = singSum m +
      (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
      (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) := by
    unfold A2 singSum
    have hstep1 : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * w2 p.1 p.2 (m - p.1 - p.2)) =
        (∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ p.2 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
        (∑ p ∈ simplex m, if p.1 = p.2 + 1 ∧ p.2 + 2 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) +
        (∑ p ∈ simplex m, ((if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
          (if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0) +
          (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (m - p.1 - p.2)) +
        (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
        (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hw2]
      simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero, add_mul, ite_mul, one_mul, zero_mul]
      ring
    rw [hstep1, hcancel]
    have hdiff : (∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ p.2 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
        (∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) =
        ∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m - p.1 - p.2) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> first | omega | ring
    have hcomb : (∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m - p.1 - p.2) else 0) +
        (∑ p ∈ simplex m, ((if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
          (if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0) +
          (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (m - p.1 - p.2)) =
        ∑ p ∈ simplex m, ((if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
          (if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0) +
          (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 1 then 1 else 0) +
          (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (m - p.1 - p.2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    linarith
  have hA1 : A1 (m + 1) =
      (1 - (if (m + 1) % 3 = 0 then q0 ((m + 1) / 3) else 0)) / 6 + D (m + 1) / 2 -
      (∑ p ∈ simplex (m + 1), if p.1 ≤ p.2 ∧ m + 1 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) := by
    have hp := simplex_partition (m + 1)
    have hd := Se1_sub_Se2_eq_D (m + 1)
    have h3 := Se3_eq (m + 1)
    have hsplit : A1 (m + 1) =
        (∑ p ∈ simplex (m + 1), if p.1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (m + 1), if p.1 = p.2 ∧ p.2 < m + 1 - p.1 - p.2 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) -
        (∑ p ∈ simplex (m + 1), if p.1 ≤ p.2 ∧ m + 1 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) := by
      unfold A1
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> first | omega | ring
    linarith
  have hray : rayRem m =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) +
      (((m : ℝ) + 2) / 3) *
        (∑ p ∈ simplex (m + 1), if p.1 ≤ p.2 ∧ m + 1 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) := by
    rw [ray_R1_eq m, ray_R2_eq m, ray_A1_eq m]
    unfold rayRem
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | omega | ring
  have hmain := myAdj_eq_four_Sord_add (m + 2)
  have hs := Sord_double_shift m
  rw [hA2, hA1] at hs
  rw [hmain, hs]
  push_cast
  linarith

lemma myAdj_mod0_shift (k : ℕ) :
    myAdj (3 * (k + 2)) =
      (3 * ((k : ℝ) + 2)) / 9 - (2 * (3 * ((k : ℝ) + 2)) / 3) * D (3 * (k + 1) + 2) +
      4 * ((k : ℝ) + 2) ^ 2 * q0 (k + 2) := by
  have hm : 3 * (k + 2) = (3 * k + 4) + 2 := by omega
  have hd : 3 * k + 4 + 1 = 3 * (k + 1) + 2 := by omega
  rw [hm, myAdj_master (3 * k + 4), hd]
  have hmod : (3 * (k + 1) + 2) % 3 ≠ 0 := by omega
  rw [if_neg hmod, mul_zero, add_zero]
  have hsing : singSum (3 * k + 4) = triP (k + 1) (k + 1) (k + 2) + triP k (k + 1) (k + 3) := by
    unfold singSum
    have hsplit : (∑ p ∈ simplex (3 * k + 4),
        ((if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
         (if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (3 * k + 4 - p.1 - p.2)) =
        (∑ p ∈ simplex (3 * k + 4), if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 4), if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 4), if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 4), if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) := by
      repeat rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsplit]
    have hs1 : (∑ p ∈ simplex (3 * k + 4), if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) =
        triP (k + 1) (k + 1) (k + 2) := by
      rw [Finset.sum_eq_single (k + 1, k + 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro p hp hne; rw [mem_simplex] at hp; rw [if_neg]; intro hc; apply hne; ext <;> dsimp <;> omega
      · intro h; exact absurd (mem_simplex.mpr (by omega)) h
    have hs2 : (∑ p ∈ simplex (3 * k + 4), if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs3 : (∑ p ∈ simplex (3 * k + 4), if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs4 : (∑ p ∈ simplex (3 * k + 4), if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) =
        triP k (k + 1) (k + 3) := by
      rw [Finset.sum_eq_single (k, k + 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro p hp hne; rw [mem_simplex] at hp; rw [if_neg]; intro hc; apply hne; ext <;> dsimp <;> omega
      · intro h; exact absurd (mem_simplex.mpr (by omega)) h
    rw [hs1, hs2, hs3, hs4]; ring
  have hray : rayRem (3 * k + 4) = -(((k : ℝ) + 2) * ((k : ℝ) + 3)) * triP k (k + 3) (k + 3) := by
    unfold rayRem
    rw [Finset.sum_eq_single (k + 3)]
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      unfold q; rw [if_pos (by omega)]
      have hs : 3 * k + 4 + 2 - 2 * (k + 3) = k := by omega
      rw [hs]; push_cast; ring
    · intro j hj hne
      rw [Finset.mem_range] at hj
      split_ifs <;> first | omega | ring
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hsing, hray]
  have hS1 : triP (k + 1) (k + 1) (k + 2) =
      (9 * ((k : ℝ) + 2) ^ 2 / ((3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5))) * q0 (k + 2) := by
    unfold q0 triP
    have ha1 : (k + 1) + (k + 1) + (k + 2) = 3 * k + 4 := by omega
    have ha2 : (k + 2) + (k + 2) + (k + 2) = 3 * k + 6 := by omega
    rw [ha1, ha2]
    have hf3 : ((3 * k + 6).factorial : ℝ) =
        (3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5) * ((3 * k + 4).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 5), Nat.factorial_succ (3 * k + 4)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    rw [hf3, hfk2, show 3 * k + 6 = (3 * k + 4) + 2 by omega, pow_succ, pow_succ]
    have h1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 4) ≠ 0 := by positivity
    field_simp; ring
  have hS4 : triP k (k + 1) (k + 3) =
      (9 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) / (((k : ℝ) + 3) * (3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5))) * q0 (k + 2) := by
    unfold q0 triP
    have ha1 : k + (k + 1) + (k + 3) = 3 * k + 4 := by omega
    have ha2 : (k + 2) + (k + 2) + (k + 2) = 3 * k + 6 := by omega
    rw [ha1, ha2]
    have hf3 : ((3 * k + 6).factorial : ℝ) =
        (3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5) * ((3 * k + 4).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 5), Nat.factorial_succ (3 * k + 4)]; push_cast; ring
    have hfk3 : ((k + 3).factorial : ℝ) = ((k : ℝ) + 3) * ((k + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 2)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ k]; push_cast; ring
    rw [hf3, hfk3, hfk2, hfk1, show 3 * k + 6 = (3 * k + 4) + 2 by omega, pow_succ, pow_succ]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 4) ≠ 0 := by positivity
    field_simp; ring
  have hR : triP k (k + 3) (k + 3) =
      (((k : ℝ) + 2) * ((k : ℝ) + 1) / ((k : ℝ) + 3) ^ 2) * q0 (k + 2) := by
    unfold q0 triP
    have ha1 : k + (k + 3) + (k + 3) = 3 * k + 6 := by omega
    have ha2 : (k + 2) + (k + 2) + (k + 2) = 3 * k + 6 := by omega
    rw [ha1, ha2]
    have hfk3 : ((k + 3).factorial : ℝ) = ((k : ℝ) + 3) * ((k + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 2)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
    rw [hfk3, hfk2]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 6) ≠ 0 := by positivity
    field_simp
  rw [hS1, hS4, hR]
  push_cast
  field_simp; ring

lemma myAdj_mod1_shift (k : ℕ) :
    myAdj (3 * (k + 1) + 1) =
      (3 * ((k : ℝ) + 1) + 1) / 9 - (2 * (3 * ((k : ℝ) + 1) + 1) / 3) * D (3 * (k + 1)) +
      (2 * (6 * ((k : ℝ) + 1) + 1) * (((k : ℝ) + 1) + 1) / 3) * q (3 * (k + 1) + 1) (k + 1) := by
  have hm : 3 * (k + 1) + 1 = (3 * k + 2) + 2 := by omega
  have hd : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
  rw [hm, myAdj_master (3 * k + 2), hd]
  have hmod : (3 * (k + 1)) % 3 = 0 := by omega
  have hdiv : (3 * (k + 1)) / 3 = k + 1 := by omega
  rw [if_pos hmod, hdiv]
  have hsing : singSum (3 * k + 2) = triP k k (k + 2) := by
    unfold singSum
    have hsplit : (∑ p ∈ simplex (3 * k + 2),
        ((if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
         (if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (3 * k + 2 - p.1 - p.2)) =
        (∑ p ∈ simplex (3 * k + 2), if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 2), if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 2), if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 2), if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) := by
      repeat rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsplit]
    have hs1 : (∑ p ∈ simplex (3 * k + 2), if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs2 : (∑ p ∈ simplex (3 * k + 2), if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) =
        triP k k (k + 2) := by
      rw [Finset.sum_eq_single (k, k)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro p hp hne; rw [mem_simplex] at hp; rw [if_neg]; intro hc; apply hne; ext <;> dsimp <;> omega
      · intro h; exact absurd (mem_simplex.mpr (by omega)) h
    have hs3 : (∑ p ∈ simplex (3 * k + 2), if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs4 : (∑ p ∈ simplex (3 * k + 2), if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    rw [hs1, hs2, hs3, hs4]; ring
  have hray : rayRem (3 * k + 2) = ((k : ℝ) + 2) * triP k (k + 2) (k + 2) := by
    unfold rayRem
    rw [Finset.sum_eq_single (k + 2)]
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      unfold q; rw [if_pos (by omega)]
      have hs : 3 * k + 2 + 2 - 2 * (k + 2) = k := by omega
      rw [hs]; push_cast; ring
    · intro j hj hne
      rw [Finset.mem_range] at hj
      split_ifs <;> first | omega | ring
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hq1 : q (3 * k + 2 + 2) (k + 1) = q (3 * (k + 1) + 1) (k + 1) := by rw [← hm]
  rw [hsing, hray, hq1, q_3k1 (k + 1)]
  have hS2 : triP k k (k + 2) =
      (((k : ℝ) + 1) / ((k : ℝ) + 2)) * q0 (k + 1) := by
    unfold q0 triP
    have ha1 : k + k + (k + 2) = 3 * k + 2 := by omega
    have ha2 : (k + 1) + (k + 1) + (k + 1) = 3 * k + 3 := by omega
    rw [ha1, ha2]
    have hf3 : ((3 * k + 3).factorial : ℝ) = (3 * (k : ℝ) + 3) * ((3 * k + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 2)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ k]; push_cast; ring
    rw [hf3, hfk2, hfk1, pow_succ]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 2) ≠ 0 := by positivity
    field_simp; ring
  have hR : triP k (k + 2) (k + 2) =
      ((3 * (k : ℝ) + 4) * ((k : ℝ) + 1) / (3 * ((k : ℝ) + 2) ^ 2)) * q0 (k + 1) := by
    unfold q0 triP
    have ha1 : k + (k + 2) + (k + 2) = 3 * k + 4 := by omega
    have ha2 : (k + 1) + (k + 1) + (k + 1) = 3 * k + 3 := by omega
    rw [ha1, ha2]
    have hf4 : ((3 * k + 4).factorial : ℝ) = (3 * (k : ℝ) + 4) * ((3 * k + 3).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 3)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ k]; push_cast; ring
    rw [hf4, hfk2, hfk1, pow_succ]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 3) ≠ 0 := by positivity
    field_simp
  rw [hS2, hR]
  push_cast
  field_simp; ring

lemma myAdj_mod2_shift (k : ℕ) :
    myAdj (3 * (k + 1) + 2) =
      (3 * ((k : ℝ) + 1) + 2) / 9 - (2 * (3 * ((k : ℝ) + 1) + 2) / 3) * D (3 * (k + 1) + 1) +
      4 * (((k : ℝ) + 1) + 1) ^ 2 * q0 ((k + 1) + 1) := by
  have hm : 3 * (k + 1) + 2 = (3 * k + 3) + 2 := by omega
  have hd : 3 * k + 3 + 1 = 3 * (k + 1) + 1 := by omega
  rw [hm, myAdj_master (3 * k + 3), hd]
  have hmod : (3 * (k + 1) + 1) % 3 ≠ 0 := by omega
  rw [if_neg hmod, mul_zero, add_zero]
  have hsing : singSum (3 * k + 3) = triP k (k + 1) (k + 2) := by
    unfold singSum
    have hsplit : (∑ p ∈ simplex (3 * k + 3),
        ((if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
         (if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (3 * k + 3 - p.1 - p.2)) =
        (∑ p ∈ simplex (3 * k + 3), if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 3), if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 3), if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 3), if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) := by
      repeat rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsplit]
    have hs1 : (∑ p ∈ simplex (3 * k + 3), if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs2 : (∑ p ∈ simplex (3 * k + 3), if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs3 : (∑ p ∈ simplex (3 * k + 3), if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) =
        triP k (k + 1) (k + 2) := by
      rw [Finset.sum_eq_single (k, k + 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro p hp hne; rw [mem_simplex] at hp; rw [if_neg]; intro hc; apply hne; ext <;> dsimp <;> omega
      · intro h; exact absurd (mem_simplex.mpr (by omega)) h
    have hs4 : (∑ p ∈ simplex (3 * k + 3), if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    rw [hs1, hs2, hs3, hs4]; ring
  have hray : rayRem (3 * k + 3) = ((k : ℝ) + 2) * triP (k + 1) (k + 2) (k + 2) := by
    unfold rayRem
    rw [Finset.sum_eq_single (k + 2)]
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      unfold q; rw [if_pos (by omega)]
      have hs : 3 * k + 3 + 2 - 2 * (k + 2) = k + 1 := by omega
      rw [hs]; push_cast; ring
    · intro j hj hne
      rw [Finset.mem_range] at hj
      split_ifs <;> first | omega | ring
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hsing, hray]
  have hS3 : triP k (k + 1) (k + 2) =
      (27 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) / ((3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5) * (3 * (k : ℝ) + 4))) * q0 (k + 2) := by
    unfold q0 triP
    have ha1 : k + (k + 1) + (k + 2) = 3 * k + 3 := by omega
    have ha2 : (k + 2) + (k + 2) + (k + 2) = 3 * k + 6 := by omega
    rw [ha1, ha2]
    have hf3 : ((3 * k + 6).factorial : ℝ) =
        (3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5) * (3 * (k : ℝ) + 4) * ((3 * k + 3).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 5), Nat.factorial_succ (3 * k + 4), Nat.factorial_succ (3 * k + 3)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ k]; push_cast; ring
    rw [hf3, hfk2, hfk1, show 3 * k + 6 = (3 * k + 3) + 3 by omega, pow_succ, pow_succ, pow_succ]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 3) ≠ 0 := by positivity
    field_simp; ring
  have hR : triP (k + 1) (k + 2) (k + 2) =
      (3 * ((k : ℝ) + 2) / (3 * (k : ℝ) + 6)) * q0 (k + 2) := by
    unfold q0
    have hm1 := mul_succ_triP (k + 1) (k + 2) (k + 2)
    have ht1 : (k + 1) + (k + 2) + (k + 2) = 3 * k + 5 := by omega
    rw [ht1] at hm1
    push_cast at hm1
    have hpos : 3 * (k : ℝ) + 6 ≠ 0 := by positivity
    field_simp; linarith
  rw [hS3, hR]
  push_cast
  field_simp; ring

-- ============================================================================
-- Section 6: Final limit assembly for scaledRemainder mod 3
-- ============================================================================

end Arxiv2610

namespace W4A

open Arxiv2610 Finset

noncomputable def mass (m j : ℕ) : ℝ := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ) ^ m

noncomputable def corner (m : ℕ) : ℝ :=
  (((m + 2) / 3 : ℕ) : ℝ) * mass m ((m + 2) / 3) +
    (if m % 3 = 1 then mass m ((m + 2) / 3 - 1) else 0) -
    (if m % 3 = 0 then mass m ((m + 2) / 3) / 3 else 0)

noncomputable def imbalance (m : ℕ) : ℝ :=
  (∑ i ∈ range (m / 2 + 1), mass m i) / 2 - ∑ i ∈ range ((m + 2) / 3), mass m i

lemma mass_eq_q (m i : ℕ) : mass m i = q m i := by
  unfold mass q
  split_ifs with h
  · rw [choose_mul_choose_eq_triP (by omega : i + i ≤ m), triP_comm13,
      show m - i - i = m - 2 * i by omega]
  · have h0 : (m - i).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

lemma sum_half (m : ℕ) : ∑ i ∈ range (m / 2 + 1), q m i = T m := by
  unfold T
  rw [← Finset.sum_range_add_sum_Ico _ (show m / 2 + 1 ≤ m + 1 by omega)]
  have h0 : ∑ i ∈ Ico (m / 2 + 1) (m + 1), q m i = 0 :=
    Finset.sum_eq_zero (fun i hi => q_eq_zero_of_gt (by simp only [mem_Ico] at hi; omega))
  rw [h0, add_zero]

lemma triP_congr {a b c a' b' c' : ℕ} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    triP a b c = triP a' b' c' := by
  subst h1 h2 h3; rfl

lemma q_val {m j a : ℕ} (h : 2 * j ≤ m) (ha : m - 2 * j = a) : q m j = triP a j j := by
  unfold q; rw [if_pos h, ha]

/-- `mul_succ_triP` with the casts pushed. -/
lemma succ_rel (a b c : ℕ) :
    ((a : ℝ) + 1) * triP (a + 1) b c = (((a : ℝ) + b + c + 1) / 3) * triP a b c := by
  have h := mul_succ_triP a b c
  push_cast at h
  exact h

/-- `q0 (k + 2) = triP (k + 1) (k + 2) (k + 2)`. -/
lemma q0_eq (k : ℕ) : q0 (k + 2) = triP (k + 1) (k + 2) (k + 2) := by
  have h := succ_rel (k + 1) (k + 2) (k + 2)
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h' : ((k : ℝ) + 2) * triP (k + 2) (k + 2) (k + 2) =
      ((k : ℝ) + 2) * triP (k + 1) (k + 2) (k + 2) := by
    have e : triP (k + 1 + 1) (k + 2) (k + 2) = triP (k + 2) (k + 2) (k + 2) := rfl
    rw [e] at h
    push_cast at h
    linear_combination h
  exact mul_left_cancel₀ hk h'

lemma key_mod2 (k : ℕ) :
    myAdj (3 * (k + 1) + 2 + 1) = (((3 * (k + 1) + 2) + 1 : ℕ) : ℝ) / 9 +
      4 * (((3 * (k + 1) + 2) + 1 : ℕ) : ℝ) / 3 *
        (corner (3 * (k + 1) + 2) + imbalance (3 * (k + 1) + 2)) := by
  have hj : (3 * (k + 1) + 2 + 2) / 3 = k + 1 + 1 := by omega
  have hQ : q (3 * (k + 1) + 2) (k + 1 + 1) = triP (k + 1) (k + 2) (k + 2) := by
    rw [q_val (by omega) (show 3 * (k + 1) + 2 - 2 * (k + 1 + 1) = k + 1 by omega)]
  unfold corner imbalance
  rw [hj, if_neg (by omega), if_neg (by omega), sub_zero, add_zero]
  simp only [mass_eq_q]
  rw [sum_half, hQ, show 3 * (k + 1) + 2 + 1 = 3 * (k + 2) by ring, myAdj_mod0_shift k,
    D_eq_mod2 (k + 1), q0_eq]
  push_cast
  ring

lemma key_mod0 (k : ℕ) :
    myAdj (3 * (k + 1) + 1) = ((3 * (k + 1) + 1 : ℕ) : ℝ) / 9 +
      4 * ((3 * (k + 1) + 1 : ℕ) : ℝ) / 3 *
        (corner (3 * (k + 1)) + imbalance (3 * (k + 1))) := by
  have hj : (3 * (k + 1) + 2) / 3 = k + 1 := by omega
  unfold corner imbalance
  rw [hj, if_neg (by omega), if_pos (by omega), add_zero]
  simp only [mass_eq_q]
  rw [sum_half, myAdj_mod1_shift k, D_eq_mod0 (k + 1), Finset.sum_range_succ _ (k + 1),
    q_three_mul, q_3k1 (k + 1)]
  have hk : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma key_mod1 (k : ℕ) :
    myAdj (3 * (k + 1) + 1 + 1) = ((3 * (k + 1) + 1 + 1 : ℕ) : ℝ) / 9 +
      4 * ((3 * (k + 1) + 1 + 1 : ℕ) : ℝ) / 3 *
        (corner (3 * (k + 1) + 1) + imbalance (3 * (k + 1) + 1)) := by
  have hj : (3 * (k + 1) + 1 + 2) / 3 = k + 1 + 1 := by omega
  have hB : q (3 * (k + 1) + 1) (k + 1 + 1) = triP k (k + 2) (k + 2) := by
    rw [q_val (by omega) (show 3 * (k + 1) + 1 - 2 * (k + 1 + 1) = k by omega)]
  have hC : q (3 * (k + 1) + 1) (k + 1 + 1 - 1) = triP (k + 1) (k + 1) (k + 2) := by
    rw [show k + 1 + 1 - 1 = k + 1 by omega,
      q_val (by omega) (show 3 * (k + 1) + 1 - 2 * (k + 1) = k + 2 by omega), triP_comm13]
  -- (k+1) A = (3k+5)/3 B   and   (k+2) A = (3k+5)/3 C
  have rB := succ_rel k (k + 2) (k + 2)
  have rC := succ_rel (k + 1) (k + 1) (k + 2)
  have eC : triP (k + 1 + 1) (k + 1) (k + 2) = triP (k + 1) (k + 2) (k + 2) := by
    rw [triP_comm12]
  rw [eC] at rC
  push_cast at rB rC
  unfold corner imbalance
  rw [hj, if_pos (by omega), if_neg (by omega), sub_zero]
  simp only [mass_eq_q]
  rw [hB, hC, sum_half, show 3 * (k + 1) + 1 + 1 = 3 * (k + 1) + 2 by ring, myAdj_mod2_shift k,
    D_eq_mod1 (k + 1)]
  rw [show q0 (k + 1 + 1) = q0 (k + 2) from rfl, q0_eq]
  push_cast
  linear_combination 4 * ((k : ℝ) + 2) * rB + 4 * rC

lemma key (m : ℕ) :
    myAdj (m + 1) = ((m + 1 : ℕ) : ℝ) / 9 + 4 * ((m + 1 : ℕ) : ℝ) / 3 * (corner m + imbalance m) := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · interval_cases m <;>
      norm_num [myAdj, corner, imbalance, mass, Finset.sum_range_succ, Nat.choose, abs_of_nonneg,
        abs_of_nonpos]
  · obtain ⟨k, hk⟩ : ∃ k, m = 3 * (k + 1) ∨ m = 3 * (k + 1) + 1 ∨ m = 3 * (k + 1) + 2 :=
      ⟨m / 3 - 1, by omega⟩
    rcases hk with rfl | rfl | rfl
    · exact key_mod0 k
    · exact key_mod1 k
    · exact key_mod2 k

end W4A

theorem OMA.solution : OMA.R_arxiv_2610_17046_R1.H1 := fun m => W4A.key m
