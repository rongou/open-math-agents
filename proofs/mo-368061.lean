import OMAStatements.S_mo_368061

/- Crux. For every finite vertex type V, graph G on V, finite set W of vertices,
natural q > 0 and nonnegative real d,t,R and positive real L, suppose that
every vertex of G has at most d neighbors. Suppose also that for every
vertex v of W, at most t neighbors of v are adjacent to some other neighbor
of v in G. If
  L * exp R + d + (2 + R) * d / L + (1 + R) * t ≤ (1 + R) * q,
then for every S contained in W and every v in W outside S the number of
proper q-colorings of S union {v} is at least L times that of S. -/

open Finset SimpleGraph Real Filter Topology
open scoped Classical
open OMA.S_mo_368061
noncomputable section
namespace Count368
variable {V : Type} {q : ℕ}

/- Represent a coloring of S by a total map with value zero off S. This gives
a unique representative and lets us insert or erase vertices by updating one
coordinate. The palette of u lists the colors avoiding its neighbors in S. -/
def paints [Fintype V] (G : SimpleGraph V) (q : ℕ) [NeZero q] (S : Finset V) :=
  univ.filter fun x : V → Fin q =>
    (∀ i, i ∉ S → x i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → x i ≠ x j

def pal (G : SimpleGraph V) (S : Finset V) (u : V) (x : V → Fin q) :=
  univ.filter fun c => ∀ i ∈ S, G.Adj u i → c ≠ x i

variable {G : SimpleGraph V} {S : Finset V} {u v : V} {x : V → Fin q}

lemma mem_paints [Fintype V] [NeZero q] : x ∈ paints G q S ↔
    (∀ i, i ∉ S → x i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → x i ≠ x j := by
  simp [paints]

lemma mem_pal {c : Fin q} : c ∈ pal G S u x ↔ ∀ i ∈ S, G.Adj u i → c ≠ x i := by
  simp [pal]

/-- Sum over all extensions by first fixing the coloring on S. -/
lemma sum_extensions [Fintype V] [NeZero q] (hu : u ∉ S) (G : SimpleGraph V) (f : (V → Fin q) → ℝ) :
    ∑ x ∈ paints G q (insert u S), f x =
    ∑ x ∈ paints G q S, ∑ c ∈ pal G S u x, f (Function.update x u c) := by
  symm
  rw [sum_sigma']
  apply sum_nbij' (fun a => Function.update a.1 u a.2)
    (fun y => ⟨Function.update y u 0, y u⟩)
  · rintro ⟨y,c⟩ h
    obtain ⟨hy,hc⟩ := mem_sigma.mp h
    obtain ⟨hz,hp⟩ := mem_paints.mp hy
    have hl := mem_pal.mp hc
    have ne : ∀ i ∈ S, i ≠ u := fun i hi e => hu (e ▸ hi)
    apply mem_paints.mpr
    constructor
    · intro i hi
      simp only [mem_insert, not_or] at hi
      rw [Function.update_of_ne hi.1, hz i hi.2]
    · intro i hi j hj ha
      rcases mem_insert.mp hi with ei | hi <;> rcases mem_insert.mp hj with ej | hj
        <;> try subst i
      all_goals try subst j
      · exact (ha.ne rfl).elim
      · simpa only [Function.update_self, Function.update_of_ne (ne j hj)] using
          (show c ≠ y j from hl j hj ha)
      · simpa only [Function.update_self, Function.update_of_ne (ne i hi)] using
          (show y i ≠ c from (hl i hi ha.symm).symm)
      · simpa only [Function.update_of_ne (ne i hi), Function.update_of_ne (ne j hj)] using
          (show y i ≠ y j from hp i hi j hj ha)
  · intro y h
    obtain ⟨hz,hp⟩ := mem_paints.mp h
    have ne : ∀ i ∈ S, i ≠ u := fun i hi e => hu (e ▸ hi)
    apply mem_sigma.mpr
    dsimp only
    refine ⟨mem_paints.mpr ⟨?_,?_⟩,mem_pal.mpr ?_⟩
    · intro i hi
      by_cases e : i = u
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne e, hz i (by simp [e,hi])]
    · intro i hi j hj ha
      rw [Function.update_of_ne (ne i hi), Function.update_of_ne (ne j hj)]
      exact hp i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) ha
    · intro i hi ha
      rw [Function.update_of_ne (ne i hi)]
      exact hp u (mem_insert_self ..) i (mem_insert_of_mem hi) ha
  · rintro ⟨y,c⟩ h
    have hz : y u = 0 := (mem_paints.mp (mem_sigma.mp h).1).1 u hu
    simp [← hz, Function.update_idem]
  · intro y _
    simp [Function.update_idem]
  · intros
    rfl

lemma pal_up (hne : ¬G.Adj v u) (c : Fin q) :
    pal G S v (Function.update x u c) = pal G S v x := by
  ext b
  simp only [mem_pal]
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => by
    rw [Function.update_of_ne (show i ≠ u from fun e => hne (e ▸ hi))]

lemma pal_ins : pal G (insert u S) u x = pal G S u x := by
  ext
  simp [mem_pal]

/- Grouping by the coloring with u removed, each nonempty group contributes
exactly one to the reciprocal sum. A group with no extensions contributes zero. -/
lemma inv_bound [Fintype V] (hu : u ∉ S) (G : SimpleGraph V) (q : ℕ) [NeZero q] :
    (∑ x ∈ paints G q (insert u S), 1 / ((pal G (insert u S) u x).card : ℝ)) ≤
    ((paints G q S).card : ℝ) := by
  rw [sum_extensions hu]
  calc
    _ ≤ ∑ _x ∈ paints G q S, (1 : ℝ) := by
      refine sum_le_sum fun y _ => ?_
      simp only [pal_ins, pal_up (G.loopless.irrefl u), sum_const, nsmul_eq_mul]
      rw [← mul_div_assoc, mul_one]
      exact div_self_le_one _
    _ = _ := by simp

/- For a proposed color c at the new vertex, miss tests whether a neighbor
avoids c. Its average over a list A is the probability of avoidance under a
uniform choice from A. -/
def miss (c b : Fin q) : ℝ := if b = c then 0 else 1

def avg (A : Finset (Fin q)) (c : Fin q) : ℝ :=
  (∑ b ∈ A, miss c b) / A.card

/- For lists of size a ≥ 2 containing c, the bound
  exp (-1 / (a - 1)) ≤ 1 - 1 / a
lets us add charges when multiplying avoidance probabilities. For a singleton
forcing c, a charge of 1 + R suffices to make the linear lower bound zero. -/
def charge (R : ℝ) (A : Finset (Fin q)) (c : Fin q) : ℝ :=
  if c ∈ A then if A.card = 1 then 1 + R else 1 / ((A.card : ℝ) - 1) else 0

lemma avg_nonneg (A : Finset (Fin q)) (c : Fin q) : 0 ≤ avg A c := by
  unfold avg
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun b _ => by unfold miss; split <;> norm_num

lemma charge_nonneg {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin q)) (c : Fin q) :
    0 ≤ charge R A c := by
  unfold charge
  split_ifs with h h'
  · positivity
  · have : 1 < (A.card : ℝ) := by
      have := card_pos.mpr (show A.Nonempty from ⟨c,h⟩)
      exact_mod_cast (show 1 < A.card by omega)
    exact div_nonneg zero_le_one (by linarith)
  · exact le_rfl

lemma charge_sum {R : ℝ} (hR : 0 ≤ R) {A : Finset (Fin q)} (h : A.Nonempty) :
    ∑ c, charge R A c ≤ 1 + (2 + R) * (1 / (A.card : ℝ)) := by
  unfold charge
  rw [← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  split_ifs with ha
  · rw [ha]
    norm_num
  · have hb : 2 ≤ (A.card : ℝ) := by
      have := card_pos.mpr h
      exact_mod_cast (show 2 ≤ A.card by omega)
    have h1 : 0 < (A.card : ℝ) - 1 := by linarith
    have h2 : 0 < (A.card : ℝ) := by linarith
    field_simp
    nlinarith

lemma avg_lower (R : ℝ) {A : Finset (Fin q)} (h : A.Nonempty) (c : Fin q)
    (hc : c ∈ A → A.card ≠ 1) : exp (-charge R A c) ≤ avg A c := by
  have h0 : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr h
  by_cases ha : c ∈ A
  · have h1 : 0 < (A.card : ℝ) - 1 := by
      have he := hc ha
      have hp := card_pos.mpr h
      have : 1 < (A.card : ℝ) := by exact_mod_cast (show 1 < A.card by omega)
      linarith
    have eq : ∑ b ∈ A, miss c b = (A.card : ℝ) - 1 := by
      have e : ∀ b, miss c b = 1 - (if b = c then (1 : ℝ) else 0) := by
        intro b; unfold miss; split <;> simp
      simp [e, sum_sub_distrib, ha]
    rw [avg, eq, charge, if_pos ha, if_neg (hc ha), exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (1 / ((A.card : ℝ) - 1)))
      (div_nonneg h1.le h0.le)
    rw [mul_comm]
    apply le_trans _ ht
    field_simp
    linarith
  · have e : ∀ b ∈ A, miss c b = 1 := fun b hb => if_neg (by rintro rfl; contradiction)
    rw [avg, sum_congr rfl e, charge, if_neg ha]
    simp [div_self h0.ne']

/-- Apply the tangent line to the exponential at -R after adding the charges. -/
lemma prod_lower {R : ℝ} (hR : 0 ≤ R) (N : Finset V)
    (A : V → Finset (Fin q)) (hn : ∀ i ∈ N, (A i).Nonempty) (c : Fin q) :
    exp (-R) * (1 + R - ∑ i ∈ N, charge R (A i) c) ≤ ∏ i ∈ N, avg (A i) c := by
  by_cases h : ∀ i ∈ N, c ∈ A i → (A i).card ≠ 1
  · calc
      _ ≤ exp (-R) * exp (R - ∑ i ∈ N, charge R (A i) c) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        linarith [add_one_le_exp (R - ∑ i ∈ N, charge R (A i) c)]
      _ = ∏ i ∈ N, exp (-charge R (A i) c) := by
        rw [← exp_add, ← exp_sum, sum_neg_distrib]
        congr 1
        ring
      _ ≤ _ := prod_le_prod (fun _ _ => (exp_pos _).le) fun i hi =>
        avg_lower R (hn i hi) c (h i hi)
  · push Not at h
    obtain ⟨i,hi,hc,he⟩ := h
    have hb := single_le_sum (f := fun j => charge R (A j) c)
      (fun j _ => charge_nonneg hR (A j) c) hi
    rw [charge, if_pos hc, if_pos he] at hb
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hb))
      (prod_nonneg fun _ _ => avg_nonneg _ _)

def neighborsIn (G : SimpleGraph V) (S : Finset V) (v : V) := S.filter (G.Adj v)

/- N is the neighborhood of the new vertex within S. Freeze the color of each
vertex incident to an edge inside N. Each other vertex in N can be recolored
without changing any of the lists, including its own. -/
def hasEdgeIn (G : SimpleGraph V) (N : Finset V) (i : V) : Prop :=
  ∃ j ∈ N, G.Adj i j

def lists (G : SimpleGraph V) (S N : Finset V) (x : V → Fin q) (i : V) :=
  if hasEdgeIn G N i then {x i} else pal G S i x

variable {N : Finset V}

lemma lists_ne [Fintype V] [NeZero q] (hN : N ⊆ S) (hx : x ∈ paints G q S) (hi : u ∈ N) :
    (lists G S N x u).Nonempty := by
  refine ⟨x u,?_⟩
  unfold lists
  split
  · simp
  · exact mem_pal.mpr ((mem_paints.mp hx).2 u (hN hi))

lemma lists_fixed (hu : ¬hasEdgeIn G N u) (hi : v ∈ N) (c : Fin q) :
    lists G S N (Function.update x u c) v = lists G S N x v := by
  have hne : ¬G.Adj v u := fun ha => hu ⟨v,hi,ha.symm⟩
  unfold lists
  split
  · have hv : v ≠ u := by rintro rfl; contradiction
    rw [Function.update_of_ne hv]
  · exact pal_up hne c

lemma replace_one [Fintype V] [NeZero q] (hN : N ⊆ S) (hu : u ∈ N) (c : Fin q)
    (F : (V → Fin q) → ℝ)
    (hf : ¬hasEdgeIn G N u → ∀ y b, F (Function.update y u b) = F y) :
    ∑ y ∈ paints G q S, miss c (y u) * F y =
    ∑ y ∈ paints G q S, avg (lists G S N y u) c * F y := by
  by_cases hb : hasEdgeIn G N u
  · simp [lists,hb,avg]
  simp only [lists, if_neg hb]
  have h := insert_erase (hN hu)
  conv_lhs => arg 1; rw [← h]
  conv_rhs => arg 1; rw [← h]
  rw [sum_extensions (notMem_erase u S), sum_extensions (notMem_erase u S)]
  refine sum_congr rfl fun y _ => ?_
  simp only [hf hb, Function.update_self, pal_up (G.loopless.irrefl u)]
  have hp : pal G S u y = pal G (S.erase u) u y := by
    conv_lhs => rw [← h, pal_ins]
  rw [hp]
  by_cases he : pal G (S.erase u) u y = ∅
  · simp [he]
  have h0 : ((pal G (S.erase u) u y).card : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
  rw [← sum_mul, sum_const, nsmul_eq_mul, avg, ← mul_assoc, mul_div_cancel₀ _ h0]

/- Average one coordinate at a time. The extra factor F contains the averages
already taken. The induction maintains that F is unchanged by updates at
all the vertices still to be averaged. -/
lemma replace_all [Fintype V] [NeZero q] (hN : N ⊆ S) (c : Fin q) (G : SimpleGraph V)
    (T : Finset V) (hT : T ⊆ N) (F : (V → Fin q) → ℝ)
    (hf : ∀ i ∈ T, ¬hasEdgeIn G N i → ∀ y b, F (Function.update y i b) = F y) :
    ∑ y ∈ paints G q S, (∏ i ∈ T, miss c (y i)) * F y =
    ∑ y ∈ paints G q S, (∏ i ∈ T, avg (lists G S N y i) c) * F y := by
  induction T using Finset.induction_on generalizing F with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨hin,ht⟩ := insert_subset_iff.mp hT
    have e := replace_one (G := G) hN hin c
      (fun y => (∏ j ∈ T, miss c (y j)) * F y) (by
        intro hb y b
        rw [hf i (mem_insert_self ..) hb]
        congr 1
        refine prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))])
    have e' := ih ht (fun y => avg (lists G S N y i) c * F y) (by
      intro j hj hb y b
      rw [hf j (mem_insert_of_mem hj) hb, lists_fixed hb hin])
    simp only [prod_insert hi, mul_assoc]
    refine e.trans ?_
    simpa only [mul_left_comm, mul_comm, mul_assoc] using e'

def colorCount [Fintype V] (G : SimpleGraph V) (q : ℕ) [NeZero q] (S : Finset V) : ℝ :=
  (paints G q S).card

lemma pal_count (G : SimpleGraph V) (S : Finset V) (v : V) (x : V → Fin q) :
    ((pal G S v x).card : ℝ) = ∑ c, ∏ u ∈ neighborsIn G S v, miss c (x u) := by
  have e : ∀ c, (∏ u ∈ neighborsIn G S v, miss c (x u)) =
      if c ∈ pal G S v x then (1 : ℝ) else 0 := by
    intro c
    split_ifs with h
    · refine prod_eq_one fun i hi => ?_
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      exact if_neg (mem_pal.mp h i hi ha).symm
    · rw [mem_pal] at h
      push Not at h
      obtain ⟨i,hi,ha,rfl⟩ := h
      exact prod_eq_zero (mem_filter.mpr ⟨hi,ha⟩ : i ∈ neighborsIn G S v) (by simp [miss])
  simp [e]

/-- Count extensions by summing over the proposed color at the new vertex. -/
lemma count_step [Fintype V] (G : SimpleGraph V) (q : ℕ) [NeZero q] (hv : v ∉ S) :
    colorCount G q (insert v S) =
      ∑ c : Fin q, ∑ x ∈ paints G q S, ∏ i ∈ neighborsIn G S v,
        avg (lists G S (neighborsIn G S v) x i) c := by
  have hN : neighborsIn G S v ⊆ S := filter_subset _ _
  calc
    _ = ∑ _x ∈ paints G q (insert v S), (1 : ℝ) := by simp [colorCount]
    _ = ∑ x ∈ paints G q S, ((pal G S v x).card : ℝ) := by rw [sum_extensions hv]; simp
    _ = _ := by
      simp_rw [pal_count]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      simpa using replace_all hN c G (neighborsIn G S v) Subset.rfl (fun _ => 1) (by intros; rfl)

variable {R L d t : ℝ}

lemma unit_bound [Fintype V] [NeZero q] (hR : 0 ≤ R) (hN : N ⊆ S) (hu : u ∈ N)
    (hx : x ∈ paints G q S) :
    ∑ c, charge R (lists G S N x u) c ≤
    (1 + (if hasEdgeIn G N u then 1 + R else 0)) +
    (2 + R) * (1 / ((pal G S u x).card : ℝ)) := by
  by_cases hb : hasEdgeIn G N u
  · have e : (∑ c, charge R (lists G S N x u) c) = 1 + R := by
      simp [lists, hb, charge]
    rw [e, if_pos hb]
    have hh : 0 ≤ (2 + R) * (1 / ((pal G S u x).card : ℝ)) := by positivity
    linarith
  · simpa only [lists, if_neg hb, add_zero] using charge_sum hR (lists_ne hN hx hu)

/- For each neighbor u, the ratio bound on S with u removed controls the
mean reciprocal palette size by 1 / L. This is why we track all subsets. -/
lemma vertex_bound [Fintype V] [NeZero q] (hR : 0 ≤ R) (hL : 0 < L) (hN : N ⊆ S) (hu : u ∈ N)
    (ih : L * colorCount G q (S.erase u) ≤ colorCount G q S) :
    ∑ x ∈ paints G q S, ∑ c, charge R (lists G S N x u) c ≤
    (1 + (if hasEdgeIn G N u then 1 + R else 0)) * colorCount G q S +
    (2 + R) * (colorCount G q S / L) := by
  have e := inv_bound (notMem_erase u S) G q
  rw [insert_erase (hN hu)] at e
  have he := e.trans ((le_div_iff₀ hL).mpr (by rw [mul_comm]; exact ih) :
      ((paints G q (S.erase u)).card : ℝ) ≤ colorCount G q S / L)
  apply le_trans (sum_le_sum (fun _ hx => unit_bound hR hN hu hx))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm ((paints G q S).card : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))

lemma total_bound [Fintype V] [NeZero q] (hR : 0 ≤ R) (hL : 0 < L) (hN : N ⊆ S)
    (hd : (N.card : ℝ) ≤ d) (ht : ((N.filter (hasEdgeIn G N)).card : ℝ) ≤ t)
    (ih : ∀ u ∈ N, L * colorCount G q (S.erase u) ≤ colorCount G q S) :
    ∑ i ∈ N, ∑ x ∈ paints G q S, ∑ c, charge R (lists G S N x i) c ≤
    (d + (1 + R) * t + (2 + R) * d / L) * colorCount G q S := by
  have hm : 0 ≤ colorCount G q S := by unfold colorCount; positivity
  apply le_trans (sum_le_sum (fun i hi => vertex_bound hR hL hN hi (ih i hi)))
  rw [sum_add_distrib, ← sum_mul, sum_add_distrib, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ = ((N.card : ℝ) + (1 + R) * ((N.filter (hasEdgeIn G N)).card : ℝ) +
          (2 + R) * N.card / L) * colorCount G q S := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hm
      exact add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left ht (by positivity)))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hL.le)

lemma step [Fintype V] [NeZero q] (hR : 0 ≤ R) (hL : 0 < L) (hv : v ∉ S)
    (hd : ((neighborsIn G S v).card : ℝ) ≤ d)
    (ht : (((neighborsIn G S v).filter (hasEdgeIn G (neighborsIn G S v))).card : ℝ) ≤ t)
    (hcost : L * exp R + d + (2 + R) * d / L + (1 + R) * t ≤ (1 + R) * q)
    (ih : ∀ u ∈ neighborsIn G S v, L * colorCount G q (S.erase u) ≤ colorCount G q S) :
    L * colorCount G q S ≤ colorCount G q (insert v S) := by
  let N := neighborsIn G S v
  have hN : N ⊆ S := filter_subset _ _
  have hb := total_bound hR hL hN hd ht ih
  let p := fun i x c => charge R (lists G S N x i) (c : Fin q)
  have e : (∑ c, ∑ x ∈ paints G q S, ∑ i ∈ N, p i x c) =
      ∑ i ∈ N, ∑ x ∈ paints G q S, ∑ c, p i x c := by
    rw [sum_comm]
    simp_rw [sum_comm (s := univ) (t := N)]
    rw [sum_comm]
  rw [count_step G q hv]
  apply le_trans _ (sum_le_sum (fun c _ => sum_le_sum (fun x hx =>
    prod_lower hR N (lists G S N x) (fun _ hi => lists_ne hN hx hi) c)))
  change L * colorCount G q S ≤ ∑ c, ∑ x ∈ paints G q S, exp (-R) *
    (1 + R - ∑ i ∈ N, p i x c)
  simp_rw [← mul_sum, sum_sub_distrib]
  rw [e]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos R)]
  have hm : 0 ≤ colorCount G q S := by unfold colorCount; positivity
  change (∑ i ∈ N, ∑ x ∈ paints G q S, ∑ c, p i x c) ≤ _ at hb
  change L * colorCount G q S * exp R ≤ (q : ℝ) * (colorCount G q S * (1 + R)) - _
  linarith only [hb, mul_le_mul_of_nonneg_right hcost hm]

/-- The number of neighbors that belong to at least one triangle through v. -/
def triangleDegree [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ((neighborsIn G univ v).filter (hasEdgeIn G (neighborsIn G univ v))).card

lemma nb_mono {S W : Finset V} (h : S ⊆ W) (G : SimpleGraph V) (v : V) :
    neighborsIn G S v ⊆ neighborsIn G W v :=
  fun _ hu => mem_filter.mpr ⟨h (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩

lemma tri_le [Fintype V] (G : SimpleGraph V) (v : V) (S : Finset V) :
    ((neighborsIn G S v).filter (hasEdgeIn G (neighborsIn G S v))).card ≤ triangleDegree G v := by
  have sub := nb_mono (subset_univ S) G v
  apply card_le_card
  intro i hi
  obtain ⟨hi,j,hj,ha⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨sub hi, j, sub hj, ha⟩

/-- The extension estimate holds simultaneously for all induced subgraphs of W. -/
lemma growth [Fintype V] [NeZero q] {W : Finset V} (hR : 0 ≤ R) (hL : 0 < L)
    (hd : ∀ v, ((neighborsIn G univ v).card : ℝ) ≤ d)
    (ht : ∀ v ∈ W, (triangleDegree G v : ℝ) ≤ t)
    (hcost : L * exp R + d + (2 + R) * d / L + (1 + R) * t ≤ (1 + R) * q)
    (S : Finset V) (hs : S ⊆ W) (v : V) (hv : v ∈ W) (hvs : v ∉ S) :
    L * colorCount G q S ≤ colorCount G q (insert v S) := by
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    apply step hR hL hvs _ _ hcost
    · intro u hu
      have hu' := (mem_filter.mp hu).1
      have e := ih (S.erase u) (erase_ssubset hu') ((erase_subset u S).trans hs) u
        (hs hu') (notMem_erase u S)
      rwa [insert_erase hu'] at e
    · exact (Nat.cast_le.mpr (card_le_card (nb_mono (subset_univ S) G v))).trans (hd v)
    · exact (Nat.cast_le.mpr (tri_le G v S)).trans (ht v hv)

lemma paints_pos [Fintype V] [NeZero q] {W : Finset V} (hR : 0 ≤ R) (hL : 0 < L)
    (hd : ∀ v, ((neighborsIn G univ v).card : ℝ) ≤ d)
    (ht : ∀ v ∈ W, (triangleDegree G v : ℝ) ≤ t)
    (hcost : L * exp R + d + (2 + R) * d / L + (1 + R) * t ≤ (1 + R) * q)
    (S : Finset V) (hs : S ⊆ W) : 0 < colorCount G q S := by
  induction S using Finset.induction_on with
  | empty =>
    have e : (paints G q ∅).Nonempty := ⟨fun _ => 0, mem_paints.mpr (by simp)⟩
    exact Nat.cast_pos.mpr (card_pos.mpr e)
  | @insert v S hv ih =>
    obtain ⟨hv',hs'⟩ := insert_subset_iff.mp hs
    exact lt_of_lt_of_le (mul_pos hL (ih hs')) (growth hR hL hd ht hcost S hs' v hv' hv)

lemma extend_colors [Fintype V] [NeZero q] {H : Finset V} (hx : x ∈ paints G q Hᶜ) :
    G.Colorable (q + H.card) := by
  let e := H.equivFin
  let col : V → Fin (q + H.card) := fun i =>
    if h : i ∈ H then Fin.natAdd q (e ⟨i,h⟩) else Fin.castAdd H.card (x i)
  refine ⟨Coloring.mk col ?_⟩
  intro i j ha
  dsimp [col]
  split_ifs with hi hj hj
  · intro he
    have he' := e.injective (Fin.natAdd_injective _ _ he)
    exact ha.ne (congrArg Subtype.val he')
  · intro he
    have he' := congrArg Fin.val he
    simp only [Fin.val_natAdd, Fin.val_castAdd] at he'
    omega
  · intro he
    have he' := congrArg Fin.val he
    simp only [Fin.val_natAdd, Fin.val_castAdd] at he'
    omega
  · exact (Fin.castAdd_injective _ _).ne
      ((mem_paints.mp hx).2 i (mem_compl.mpr hi) j (mem_compl.mpr hj) ha)

lemma color_bound [Fintype V] [NeZero q] {H : Finset V} (hR : 0 ≤ R) (hL : 0 < L)
    (hd : ∀ v, ((neighborsIn G univ v).card : ℝ) ≤ d)
    (ht : ∀ v ∉ H, (triangleDegree G v : ℝ) ≤ t)
    (hcost : L * exp R + d + (2 + R) * d / L + (1 + R) * t ≤ (1 + R) * q) :
    G.Colorable (q + H.card) := by
  have h := paints_pos hR hL hd (W := Hᶜ) (fun v hv => ht v (mem_compl.mp hv)) hcost Hᶜ Subset.rfl
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp h)
  exact extend_colors hx

variable {n m : ℕ}

lemma bound_nb {G : SimpleGraph (Fin n)} (hd : degreeBound G m) :
    ∀ v, ((neighborsIn G univ v).card : ℝ) ≤ (m : ℝ) := by
  intro v
  have e : neighborsIn G univ v = G.neighborFinset v := by ext; simp [neighborsIn]
  rw [e, card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact_mod_cast hd v

/- Each neighbor i of v counted by triangleDegree has a witness j to the closed walk
v, j, i, v. We only need one such walk per ordered pair (v, i). -/
lemma trace_bound (G : SimpleGraph (Fin n)) :
    (∑ v, (triangleDegree G v : ℝ)) ≤ (cubedTrace G : ℝ) := by
  suffices h : (∑ v, (triangleDegree G v : ℤ)) ≤ cubedTrace G by exact_mod_cast h
  let A := G.adjMatrix ℤ
  have nn : ∀ i j, 0 ≤ A i j := by
    intro i j
    simp only [A, adjMatrix_apply]
    split <;> norm_num
  change (∑ v, (triangleDegree G v : ℤ)) ≤ (A ^ 3).trace
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, Matrix.trace]
  apply sum_le_sum
  intro v _
  let B := (neighborsIn G univ v).filter (hasEdgeIn G (neighborsIn G univ v))
  change (B.card : ℤ) ≤ (A * A * A) v v
  rw [Matrix.mul_apply]
  have nn2 : ∀ i, 0 ≤ (A * A) v i * A i v := by
    intro i
    apply mul_nonneg _ (nn i v)
    rw [Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_nonneg (nn _ _) (nn _ _)
  calc
    _ = ∑ _i ∈ B, (1 : ℤ) := by simp
    _ ≤ ∑ i ∈ B, (A * A) v i * A i v := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,j,hj,hij⟩ := mem_filter.mp hi
      have hvi := (mem_filter.mp hi).2
      have hvj := (mem_filter.mp hj).2
      have e1 : A i v = 1 := by simp [A,adjMatrix_apply,hvi.symm]
      have e2 : A v j = 1 := by simp [A,adjMatrix_apply,hvj]
      have e3 : A j i = 1 := by simp [A,adjMatrix_apply,hij.symm]
      rw [e1, mul_one, Matrix.mul_apply]
      have h := single_le_sum (f := fun k => A v k * A k i)
        (fun k _ => mul_nonneg (nn _ _) (nn _ _)) (mem_univ j)
      simpa only [e2,e3,mul_one] using h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => nn2 i

def heavy [Fintype V] (G : SimpleGraph V) (t : ℝ) :=
  univ.filter fun v => t < (triangleDegree G v : ℝ)

lemma light [Fintype V] {G : SimpleGraph V} (t : ℝ) :
    ∀ v ∉ heavy G t, (triangleDegree G v : ℝ) ≤ t := by
  simp [heavy]

lemma heavy_bound (G : SimpleGraph (Fin n)) (t : ℝ) :
    t * ((heavy G t).card : ℝ) ≤ (cubedTrace G : ℝ) := by
  calc
    _ = ∑ _v ∈ heavy G t, t := by simp [mul_comm]
    _ ≤ ∑ v ∈ heavy G t, (triangleDegree G v : ℝ) :=
      sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v, (triangleDegree G v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := trace_bound G

lemma no_tri {G : SimpleGraph (Fin n)} (h : cubedTrace G = 0) (v : Fin n) :
    (triangleDegree G v : ℝ) ≤ 0 := by
  have e := trace_bound G
  rw [h,Int.cast_zero] at e
  exact le_trans (single_le_sum (f := fun i => (triangleDegree G i : ℝ))
    (fun _ _ => by positivity) (mem_univ v)) e

/- Write log m = (1 + a) R. The factor exp (a R) eventually pays for both
the cubic polynomial in the extension estimate and rounding the color count. -/
lemma large_exp (a : ℝ) (ha : 0 < a) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ m : ℕ, D ≤ m →
      ∃ R : ℝ, 1 ≤ R ∧ log (m : ℝ) = (1 + a) * R ∧
        12 * R ^ 3 ≤ exp (a * R) ∧ (1 + a) / a ≤ exp (a * R) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1
    ((tendsto_exp_div_pow_atTop 3).eventually (eventually_ge_atTop (12 / a ^ 3)))
  let Z := max 1 (max (Y / a) (((1 + a) / a) / a))
  have ht : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨D,hD⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (Z * (1 + a))))
  refine ⟨max 2 D, le_max_left _ _, fun m hm => ?_⟩
  let R := log (m : ℝ) / (1 + a)
  have h1 : 0 < 1 + a := by positivity
  have hZ : Z ≤ R := (le_div_iff₀ h1).mpr (hD m ((le_max_right ..).trans hm))
  obtain ⟨hr,hy,hb⟩ := (show 1 ≤ R ∧ Y / a ≤ R ∧ ((1+a)/a)/a ≤ R from by
    simpa only [Z,max_le_iff] using hZ)
  have eq : log (m : ℝ) = (1 + a) * R := (mul_div_cancel₀ _ h1.ne').symm
  refine ⟨R, hr, eq, ?_, ?_⟩
  · have hy' : Y ≤ a * R := (div_le_iff₀' ha).mp hy
    have e := hY (a * R) hy'
    have hr0 : 0 < R := by linarith
    have b := (le_div_iff₀ (show 0 < (a * R) ^ 3 by positivity)).mp e
    calc
      _ = 12 / a ^ 3 * (a * R) ^ 3 := by field_simp
      _ ≤ _ := b
  · have h := (div_le_iff₀' ha).mp hb
    linarith [add_one_le_exp (a * R)]

lemma scalar_cost {a R M : ℝ} (ha : 0 < a) (hm : 0 < M)
    (hr : 1 ≤ R) (he : log M = (1 + a) * R)
    (hb : 12 * R ^ 3 ≤ exp (a * R)) (hc : (1 + a) / a ≤ exp (a * R)) :
    let L := 2 * (2 + R) * R
    L * exp R + M + (2 + R) * M / L ≤ (1 + R) * (M / R) ∧
      M / R + 1 ≤ (1 + 2 * a) * M / log M := by
  have hr0 : 0 < R := by linarith
  have e : M = exp R * exp (a * R) := by
    rw [← exp_add, ← exp_log hm, he]
    ring_nf
  have hL : 4 * (2 + R) * R ^ 2 ≤ exp (a * R) := by
    apply le_trans _ hb
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg R)]
  have he' : 4 * (2 + R) * R ^ 2 * exp R ≤ M := by
    rw [e, mul_comm (exp R)]
    exact mul_le_mul_of_nonneg_right hL (exp_pos _).le
  have hround : (1 + a) * R ≤ a * M := by
    rw [e]
    have e1 : 1 + a ≤ a * exp (a * R) := (div_le_iff₀' ha).mp hc
    have e2 : R ≤ exp R := by linarith [add_one_le_exp R]
    calc
      _ ≤ (a * exp (a * R)) * exp R :=
        mul_le_mul e1 e2 hr0.le (by positivity)
      _ = _ := by ring
  dsimp only
  constructor
  · have hhalf : 2 * (2 + R) * R * exp R ≤ M / (2 * R) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    apply le_trans (add_le_add (add_le_add hhalf le_rfl) le_rfl)
    field_simp
    linarith
  · rw [he]
    field_simp
    linarith

/- Use L = 2 (2 + R) R to make the reciprocal term equal to m / (2 R).
This leaves the other half of m / R for L exp R. Allow t additional colors
for the frozen neighbors and give each vertex of H its own color. -/
lemma eventual_color (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (n m : ℕ) (G : SimpleGraph (Fin n)), D ≤ m →
      degreeBound G m → ∀ (H : Finset (Fin n)) (t : ℝ), 0 ≤ t →
        (∀ v ∉ H, (triangleDegree G v : ℝ) ≤ t) →
          ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤
            (1 + ε) * m / log (m : ℝ) + t + H.card := by
  let a := ε / 2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨D,hD,hbig⟩ := large_exp a ha
  refine ⟨D,hD,?_⟩
  intro n m G hm hd H t ht hh
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨R,hr,he,hb,hc⟩ := hbig m hm
  obtain ⟨hcost,hround⟩ := scalar_cost ha hm0 hr he hb hc
  have hr0 : 0 < R := by linarith
  let L := 2 * (2 + R) * R
  have hL : 0 < L := by unfold L; positivity
  let k := ⌈(m : ℝ) / R + t⌉₊
  have hceil : (m : ℝ) / R + t ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hceil
  let _ : NeZero k := ⟨(Nat.cast_pos.mp hk).ne'⟩
  refine ⟨k + H.card, color_bound (q := k) hr0.le hL (bound_nb hd) hh ?_, ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ 1 + R))
    rw [mul_add]
    exact add_le_add hcost le_rfl
  · rw [Nat.cast_add]
    have hlt : (k : ℝ) < (m : ℝ) / R + t + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [show 2 * a = ε by unfold a; ring] at hround
    linarith only [hlt,hround]

lemma coarse {G : SimpleGraph (Fin n)} (hd : degreeBound G m) :
    G.Colorable (1 + 4 * m) := by
  let _ : NeZero (1 + 4 * m) := ⟨by omega⟩
  have h := bound_nb hd
  have ht : ∀ v ∉ (∅ : Finset (Fin n)), (triangleDegree G v : ℝ) ≤ (m : ℝ) := by
    intro v _
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (h v)
  have hc := color_bound (q := 1 + 4 * m) (H := ∅) (R := 0) (L := 1)
    le_rfl zero_lt_one h ht (by push_cast; rw [exp_zero]; linarith)
  simpa using hc

lemma first_part (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (n m : ℕ) (G : SimpleGraph (Fin n)), D ≤ m →
      degreeBound G m → cubedTrace G = 0 →
        ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ (1 + ε) * m / log (m : ℝ) := by
  obtain ⟨D,hD,h⟩ := eventual_color ε hε
  refine ⟨D,hD,?_⟩
  intro n m G hm hd htr
  simpa using h n m G hm hd ∅ 0 le_rfl (fun v _ => no_tri htr v)

lemma heavy_est {G : SimpleGraph (Fin n)} {f : ℝ} (hf : 0 < f)
    (hm : 0 < (m : ℝ))
    (htr : (cubedTrace G : ℝ) ≤ 6 * (m : ℝ) ^ 2 / f) :
    ((heavy G ((m : ℝ) / √f)).card : ℝ) ≤ 6 * ((m : ℝ) / √f) := by
  have hs := sqrt_pos.mpr hf
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) / √f by positivity)
  apply le_trans ((heavy_bound G _).trans htr)
  have hsq := sq_sqrt hf.le
  field_simp
  nlinarith

lemma big_est {M f : ℝ} (hm : 1 < M) (hf : 2 ≤ f) (hfm : f ≤ M ^ 2) :
    (1 + 1) * M / log M + M / √f + 6 * (M / √f) ≤ 18 * M / log f := by
  have hf0 : 0 < f := by linarith
  have hm0 : 0 < M := by linarith
  have hl := log_pos hm
  have hf' := log_pos (show 1 < f by linarith)
  have hs := sqrt_pos.mpr hf0
  have h1 : log f ≤ 2 * log M := by
    have h := log_le_log hf0 hfm
    rw [log_pow] at h
    norm_num at h
    exact h
  have h2 : log f ≤ 2 * √f := by
    linarith [log_sqrt hf0.le, log_le_self hs.le]
  have h3 : (1 + 1) * M / log M ≤ 4 * M / log f := by
    rw [div_le_div_iff₀ hl hf']
    nlinarith [mul_le_mul_of_nonneg_left h1 hm0.le]
  have h4 : M / √f ≤ 2 * M / log f := by
    rw [div_le_div_iff₀ hs hf']
    nlinarith [mul_le_mul_of_nonneg_left h2 hm0.le]
  simp only [div_eq_mul_inv] at h3 h4 ⊢
  linarith only [h3,h4]

/- Taking t = m / √f leaves at most 6t vertices above the threshold by the
trace bound. Since log f ≤ 2 √f, the combined cost of the two exceptions is
at most 14m / log f. The remaining colors cost at most 4m / log f for large m. -/
lemma second_part :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ), 2 ≤ m →
        degreeBound G m → 2 ≤ f → f ≤ (m : ℝ) ^ 2 →
        (cubedTrace G : ℝ) ≤ 6 * (m : ℝ) ^ 2 / f →
        ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ C * (m : ℝ) / log f := by
  obtain ⟨D,hD,h⟩ := eventual_color 1 zero_lt_one
  let C := max 18 (10 * log (D : ℝ))
  have hc : 18 ≤ C := le_max_left _ _
  refine ⟨C,by linarith,?_⟩
  intro n m G f hm hd hf hfm htr
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 < (m : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have hf0 : 0 < f := by linarith
  have hf' := log_pos (show 1 < f by linarith)
  by_cases hbig : D ≤ m
  · obtain ⟨k,hk,hk'⟩ := h n m G hbig hd (heavy G ((m : ℝ) / √f)) ((m : ℝ) / √f)
      (by positivity) (light _)
    refine ⟨k,hk,hk'.trans ?_⟩
    apply le_trans (add_le_add le_rfl (heavy_est hf0 hm0 htr))
    apply le_trans (big_est hm1 hf hfm)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hm0.le) hf'.le
  · refine ⟨1 + 4 * m, coarse hd, ?_⟩
    have hmd : (m : ℝ) ≤ D := by exact_mod_cast (le_of_not_ge hbig)
    have h1 := log_le_log hf0 hfm
    rw [log_pow] at h1
    norm_num at h1
    have h2 := log_le_log hm0 hmd
    have h3 : 10 * log (D : ℝ) ≤ C := le_max_right _ _
    have h4 : 5 * log f ≤ C := by linarith
    rw [le_div_iff₀ hf']
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h4 hm0.le]

end Count368

theorem OMA.solution : type_of% @OMA.S_mo_368061.main := by
  exact ⟨Count368.first_part, Count368.second_part⟩
