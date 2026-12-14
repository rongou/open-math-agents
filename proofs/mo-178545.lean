import OMAStatements.S_mo_178545
import Mathlib

-- Credit: @edjez
/-! An integer firing vector bounds every legal sequence. Normalizing it at its minimum
makes its total exactly attainable. On the path the discrete Green function gives the
sharp bound over all initial placements. -/

open Finset SimpleGraph OMA.S_mo_178545
open scoped Classical

namespace ChipDuration

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def lap (G : SimpleGraph V) (h : V → ℤ) (v : V) : ℤ :=
  ∑ u ∈ G.neighborFinset v, (h v - h u)

private noncomputable def state (G : SimpleGraph V) (h : V → ℤ) (v : V) : ℤ :=
  (G.degree v : ℤ) - 1 + lap G h v

private def dec (h : V → ℤ) (v u : V) := h u - (if u = v then 1 else 0)

omit [DecidableEq V] in
private lemma lap_sub (G : SimpleGraph V) (h g : V → ℤ) (v : V) :
    lap G (fun u => h u - g u) v = lap G h v - lap G g v := by
  simp only [lap, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

private lemma state_fire (G : SimpleGraph V) (h : V → ℤ) (v : V) :
    fire G (state G h) v = state G (dec h v) := by
  funext u
  have hind : lap G (fun i => if i = v then (1 : ℤ) else 0) u =
      (if u = v then (G.degree v : ℤ) else 0) - (if G.Adj v u then 1 else 0) := by
    simp only [lap, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq',
      mem_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree]
    by_cases he : u = v
    · subst u; simp
    · simp [he, G.adj_comm v u]
  have hdec : dec h v = fun i => h i - (if i = v then 1 else 0) := rfl
  simp only [state, fire, hdec, lap_sub, hind]
  ring

private lemma dec_sum (h : V → ℤ) (v : V) : ∑ u, dec h v u = (∑ u, h u) - 1 := by
  simp [dec, sum_sub_distrib]

private lemma dec_nonneg (G : SimpleGraph V) (h : V → ℤ) (hh : ∀ i, 0 ≤ h i)
    (v : V) (hv : (G.degree v : ℤ) ≤ state G h v) : ∀ i, 0 ≤ dec h v i := by
  have hpos : 0 < h v := by
    by_contra! hn
    have hz : h v = 0 := le_antisymm hn (hh v)
    have hle : lap G h v ≤ 0 := sum_nonpos fun i _ => by simp [hz, hh i]
    simp only [state] at hv; omega
  intro i
  by_cases hi : i = v
  · subst i; simp [dec]; omega
  · simp [dec, hi, hh]

private lemma play_bound (G : SimpleGraph V) {x y : V → ℤ} {l : ℕ} (p : Plays G x l y)
    (h : V → ℤ) (hh : ∀ i, 0 ≤ h i) (hx : x = state G h) : (l : ℤ) ≤ ∑ i, h i := by
  induction p generalizing h with
  | nil => simpa using sum_nonneg (s := univ) fun i _ => hh i
  | cons v legal tail ih =>
    subst_vars
    have hb := ih (dec h v) (dec_nonneg G h hh v legal) (state_fire G h v)
    rw [dec_sum] at hb
    push_cast; omega

omit [DecidableEq V] in
private lemma adjacent_max (G : SimpleGraph V) {h : V → ℤ} {v : V} (hm : ∀ i, h i ≤ h v)
    (hs : lap G h v ≤ 0) {u : V} (hu : G.Adj v u) : h v = h u := by
  have b := single_le_sum (f := fun i => h v - h i)
    (fun i (_ : i ∈ G.neighborFinset v) => sub_nonneg.mpr (hm i)) ((G.mem_neighborFinset v u).mpr hu)
  change (∑ i ∈ G.neighborFinset v, _) ≤ 0 at hs
  have := hm u; omega

omit [DecidableEq V] in
private lemma can_fire (G : SimpleGraph V) (hc : G.Connected) {h : V → ℤ}
    (hh : ∀ i, 0 ≤ h i) (hz : ∃ i, h i = 0) (hp : 0 < ∑ i, h i) :
    ∃ v, (G.degree v : ℤ) ≤ state G h v := by
  by_contra! hs
  obtain ⟨z,hz⟩ := hz
  obtain ⟨v, _, hv⟩ := exists_max_image univ h ⟨z, mem_univ z⟩
  have hv' (i) := hv i (mem_univ i)
  have prop {a b : V} (w : G.Walk a b) (ha : h a = h v) : h b = h v := by
    induction w with
    | nil => exact ha
    | @cons a b c hab _ ih =>
      apply ih
      have hle := hs a
      simp only [state] at hle
      have eq := adjacent_max G (v := a) (fun i => (hv' i).trans_eq ha.symm) (by omega) hab
      exact eq.symm.trans ha
  obtain ⟨w⟩ := hc.preconnected v z
  have hvz := prop w rfl
  have he (i) : h i = 0 := by have := hv' i; have := hh i; omega
  simp [he] at hp

private lemma attain (G : SimpleGraph V) (hc : G.Connected) (h : V → ℤ)
    (hh : ∀ i, 0 ≤ h i) (hz : ∃ i, h i = 0) :
    ∃ y, Plays G (state G h) (∑ i, h i).toNat y := by
  generalize hn : (∑ i, h i).toNat = n
  induction n generalizing h with
  | zero => exact ⟨_, Plays.nil _⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := can_fire G hc hh hz (by omega)
    have hd := dec_nonneg G h hh v hv
    obtain ⟨z,hz⟩ := hz
    have hdz : dec h v z = 0 := by
      have := hd z
      by_cases e : z = v
      · subst z; simp [dec,hz] at this
      · simp [dec,e,hz]
    obtain ⟨y,hy⟩ := ih (dec h v) hd ⟨z,hdz⟩ (by rw [dec_sum]; omega)
    exact ⟨y, .cons v hv (by rwa [state_fire])⟩

omit [Fintype V] [DecidableEq V] in
private lemma order_tree {G : SimpleGraph V} (hg : G.IsTree) : criticalOrder G = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  have unique (T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}) : T.val = G :=
    (isTree_iff_minimal_connected.mp hg).eq_of_le T.property.2.connected T.property.1
  exact ⟨⟨fun s t => Subtype.ext ((unique s).trans (unique t).symm)⟩, ⟨⟨G,le_rfl,hg⟩⟩⟩

private abbrev Vertex (k : ℕ) := Fin (k+2)
private abbrev star (k : ℕ) := starGraph (0 : Vertex k)
private abbrev path (k : ℕ) := pathGraph (k+2)

private def leaves {k : ℕ} (x : Vertex k → ℤ) (i : Vertex k) := if i = 0 then 0 else x i

private lemma leaves_sum {k : ℕ} (x : Vertex k → ℤ) : ∑ i, leaves x i = (∑ i, x i) - x 0 := by
  have he i : leaves x i = x i - (if i = 0 then x i else 0) := by by_cases h : i = 0 <;> simp [leaves,h]
  simp [he, sum_sub_distrib]

omit [DecidableEq V] in
private lemma state_eq (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → ℤ) (v : V) :
    state G h v = (G.degree v : ℤ) - 1 + ∑ u ∈ G.neighborFinset v, (h v - h u) := by
  unfold state lap; congr!

private lemma star_state {k : ℕ} (x : Vertex k → ℤ) (hm : ∑ i, x i = (k:ℤ)) :
    x = state (star k) (leaves x) := by
  funext i
  by_cases hi : i = 0
  · subst i
    have hdeg : (star k).degree 0 = k+1 := by rw [degree_starGraph_center]; simp
    have hs : (∑ u ∈ (star k).neighborFinset 0, (leaves x 0 - leaves x u)) = -(∑ u, leaves x u) := by
      rw [neighborFinset_eq_filter, sum_filter, ← sum_neg_distrib]
      apply sum_congr rfl; intro u _
      by_cases hu : u = 0 <;> simp [hu, leaves, Ne.symm, starGraph_adj]
    rw [state_eq, hdeg, hs, leaves_sum, hm]; omega
  · have hN : (star k).neighborFinset i = {0} := by
      ext j; simp [mem_neighborFinset, starGraph_adj, hi]; aesop
    rw [state_eq, degree_starGraph_of_ne_center hi, hN]
    simp [leaves, hi]

private lemma star_lengths (k : ℕ) : IsGreatest (lengths (star k) k) k := by
  have hv : (1 : Vertex k) ≠ 0 := by simp
  let x : Vertex k → ℤ := fun i => if i = 1 then (k : ℤ) else 0
  have hx (i) : 0 ≤ x i := by dsimp [x]; split <;> positivity
  have hm : ∑ i, x i = (k : ℤ) := by simp [x]
  have he := star_state x hm
  have ha := attain (star k) (connected_starGraph _) (leaves x)
    (fun i => by simp [leaves]; split_ifs <;> simp [hx]) ⟨0, by simp [leaves]⟩
  rw [← he, leaves_sum, hm] at ha
  have hz : x 0 = 0 := by simp [x, Ne.symm hv]
  rw [hz] at ha; simp only [sub_zero, Int.toNat_natCast] at ha
  obtain ⟨y,hy⟩ := ha
  refine ⟨⟨x,y,hx,hm,hy⟩, ?_⟩
  rintro l ⟨a,b,ha,hm,p⟩
  have hb := play_bound _ p (leaves a) (fun i => by dsimp [leaves]; split <;> simp [ha]) (star_state a hm)
  rw [leaves_sum,hm] at hb; have := ha 0; omega

private abbrev vertex (k t : ℕ) (ht : t < k+2) : Vertex k := ⟨t,ht⟩
private abbrev last (k : ℕ) : Vertex k := Fin.last (k+1)

private lemma first_neighbors (k : ℕ) : (path k).neighborFinset 0 = {vertex k 1 (by omega)} := by
  ext i; simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff, Fin.val_zero]; omega

private lemma last_neighbors (k : ℕ) : (path k).neighborFinset (last k) = {vertex k k (by omega)} := by
  ext i; simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff, Fin.val_last]; omega

private lemma mid_neighbors (k t : ℕ) (ht : t < k) :
    (path k).neighborFinset (vertex k (t+1) (by omega)) =
      {vertex k t (by omega), vertex k (t+2) (by omega)} := by
  ext i; simp only [mem_neighborFinset, pathGraph_adj, mem_insert, mem_singleton, Fin.ext_iff]; omega

private lemma path_tree (k : ℕ) : (path k).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨pathGraph_connected _, ?_⟩
  let edge (i : Fin (k+1)) : (path k).edgeSet :=
    ⟨s(i.castSucc, i.succ), by simp [pathGraph_adj]⟩
  have onto : Function.Surjective edge := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ a b =>
      change (path k).Adj a b at he
      rcases pathGraph_adj.mp he with hab | hba
      · let i : Fin (k+1) := ⟨a.val, by omega⟩
        have ha : i.castSucc = a := Fin.ext rfl
        have hb : i.succ = b := Fin.ext hab
        exact ⟨i, Subtype.ext (by simp [edge, ha, hb])⟩
      · let i : Fin (k+1) := ⟨b.val, by omega⟩
        have hb : i.castSucc = b := Fin.ext rfl
        have ha : i.succ = a := Fin.ext hba
        exact ⟨i, Subtype.ext (by simp [edge, ha, hb, Sym2.eq_swap])⟩
  have hu := Nat.card_le_card_of_surjective edge onto
  have hl := (pathGraph_connected (k+1)).card_vert_le_card_edgeSet_add_one
  change Nat.card (Vertex k) ≤ Nat.card (path k).edgeSet + 1 at hl
  simp only [Nat.card_fin] at hu hl ⊢
  omega

private def base (k : ℕ) (i : Vertex k) : ℤ := ((k+1-i.val).choose 2 : ℕ)
private def ramp {k : ℕ} (j i : Vertex k) : ℤ := (j.val - i.val : ℕ)
private def pile {k : ℕ} (j : Vertex k) (i : Vertex k) : ℤ := if i = j then k else 0

private lemma choose_step (a : ℕ) : ((a+1).choose 2 : ℤ) - (a.choose 2 : ℤ) = a := by
  rw [Nat.choose_succ_succ]; simp

private lemma base_step {k : ℕ} (t : ℕ) (ht : t ≤ k) :
    base k (vertex k t (by omega)) - base k (vertex k (t+1) (by omega)) = (k-t : ℕ) := by
  dsimp [base]; rw [show k + 1 - t = (k-t)+1 by omega, show k+1-(t+1)=k-t by omega]; exact choose_step _

private lemma ramp_step {k : ℕ} (j : Vertex k) (t : ℕ) (ht : t ≤ k) :
    ramp j (vertex k t (by omega)) - ramp j (vertex k (t+1) (by omega)) = if t < j.val then 1 else 0 := by
  dsimp [ramp]; split <;> omega

private lemma vertex_cases {k : ℕ} (i : Vertex k) :
    i = 0 ∨ i = last k ∨ ∃ t, ∃ ht : t < k, i = vertex k (t+1) (by omega) := by
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  by_cases hl : i.val = k+1
  · exact Or.inr (Or.inl (Fin.ext hl))
  · exact Or.inr (Or.inr ⟨i.val-1, by omega, Fin.ext (by dsimp; omega)⟩)

private def potential {k : ℕ} (x : Vertex k → ℤ) (i : Vertex k) : ℤ :=
  base k i - ∑ j, x j * ramp j i

private def beyond {k : ℕ} (x : Vertex k → ℤ) (t : ℕ) := ∑ j, if t < j.val then x j else 0

private lemma potential_step {k : ℕ} (x : Vertex k → ℤ) (t : ℕ) (ht : t ≤ k) :
    potential x (vertex k t (by omega)) - potential x (vertex k (t+1) (by omega)) =
      (k-t : ℕ) - beyond x t := by
  unfold potential
  have he : (∑ j, x j * ramp j (vertex k t (by omega))) -
      (∑ j, x j * ramp j (vertex k (t+1) (by omega))) = beyond x t := by
    rw [← sum_sub_distrib]; unfold beyond
    apply sum_congr rfl; intro j _
    rw [← mul_sub, ramp_step j t ht]; split <;> simp
  have := base_step t ht; omega

private lemma beyond_split {k : ℕ} (x : Vertex k → ℤ) (t : ℕ) (ht : t ≤ k) :
    beyond x t = x (vertex k (t+1) (by omega)) + beyond x (t+1) := by
  let v := vertex k (t+1) (by omega)
  have he (j : Vertex k) : (if t < j.val then x j else 0) =
      (if j = v then x j else 0) + (if t+1 < j.val then x j else 0) := by
    by_cases hj : j = v
    · subst j; simp [v]
    · have hn : j.val ≠ t+1 := fun h => hj (Fin.ext h)
      simp [hj, show (t < j.val) ↔ t+1 < j.val by omega]
  simp only [beyond, he, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rfl

private lemma beyond_zero {k : ℕ} (x : Vertex k → ℤ) : (∑ i, x i) = x 0 + beyond x 0 := by
  have he (j : Vertex k) : x j = (if j = 0 then x j else 0) + (if 0 < j.val then x j else 0) := by
    by_cases h : j = 0
    · subst j; simp
    · have hp : 0 < j.val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e)); simp [h,hp]
  calc ∑ i, x i = ∑ i, ((if i = 0 then x i else 0) + (if 0 < i.val then x i else 0)) := sum_congr rfl fun i _ => he i
       _ = _ := by simp [beyond,sum_add_distrib]

private lemma beyond_last {k : ℕ} (x : Vertex k → ℤ) : beyond x k = x (last k) := by
  rw [beyond_split x k le_rfl]
  have he (j : Vertex k) : ¬ k+1 < j.val := by omega
  simp [beyond,he]; rfl

private lemma first_state {k : ℕ} (h : Vertex k → ℤ) :
    state (path k) h 0 = h 0 - h (vertex k 1 (by omega)) := by
  rw [state_eq, ← card_neighborFinset_eq_degree, first_neighbors]; simp

private lemma last_state {k : ℕ} (h : Vertex k → ℤ) :
    state (path k) h (last k) = h (last k) - h (vertex k k (by omega)) := by
  rw [state_eq, ← card_neighborFinset_eq_degree, last_neighbors]; simp

private lemma mid_state {k : ℕ} (h : Vertex k → ℤ) (t : ℕ) (ht : t < k) :
    state (path k) h (vertex k (t+1) (by omega)) =
    1 - (h (vertex k t (by omega)) - h (vertex k (t+1) (by omega))) +
      (h (vertex k (t+1) (by omega)) - h (vertex k (t+2) (by omega))) := by
  rw [state_eq, ← card_neighborFinset_eq_degree, mid_neighbors k t ht]
  have hne : vertex k t (by omega) ≠ vertex k (t+2) (by omega) := by simp [Fin.ext_iff]
  simp [hne]; ring

private lemma path_state {k : ℕ} (x : Vertex k → ℤ) (hm : ∑ i, x i = (k : ℤ)) :
    x = state (path k) (potential x) := by
  funext i
  rcases vertex_cases i with rfl | rfl | ⟨t,ht,rfl⟩
  · rw [first_state]
    have e := potential_step x 0 (Nat.zero_le k)
    have hz := beyond_zero x
    change potential x 0 - potential x (vertex k 1 _) = _ at e
    simp only [Nat.sub_zero] at e; omega
  · rw [last_state]
    have e := potential_step x k le_rfl
    change potential x (vertex k k _) - potential x (last k) = _ at e
    rw [beyond_last, Nat.sub_self, Nat.cast_zero] at e; omega
  · rw [mid_state _ t ht, potential_step x t (by omega), potential_step x (t+1) (by omega)]
    have e := beyond_split x t (by omega); omega

omit [DecidableEq V] in
private lemma state_shift (G : SimpleGraph V) (h : V → ℤ) (c : ℤ) :
    state G (fun i => h i - c) = state G h := by
  funext i; simp [state,lap]

private def reflected {k : ℕ} (i : Vertex k) : ℤ := (i.val.choose 2 : ℕ)

private lemma reflect_sum (k : ℕ) : ∑ i : Vertex k, reflected i = ∑ i, base k i := by
  rw [← Equiv.sum_comp (Fin.revPerm (n := k+2)) reflected]
  apply sum_congr rfl; intro i _
  dsimp [Fin.revPerm, Fin.rev,reflected,base]
  congr 2; omega

private lemma base_sum (k : ℕ) : (∑ i, base k i) = ((k+2).choose 3 : ℤ) := by
  rw [← reflect_sum]
  have f (m : ℕ) : (∑ i ∈ range m, (i.choose 2 : ℤ)) = (m.choose 3 : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.choose_succ_succ]; push_cast; ring
  exact (Fin.sum_univ_eq_sum_range (fun i => (i.choose 2 : ℤ)) (k+2)).trans (f _)

private lemma base_reflect (k : ℕ) (i : Vertex k) :
    base k i + (k : ℤ) * i.val = reflected i + base k 0 := by
  obtain ⟨t,ht⟩ := i
  induction t with
  | zero => simp [reflected]
  | succ t ih =>
    have ht' : t < k+2 := by omega
    have he := base_step t (k := k) (by omega)
    have hc := choose_step t
    have prev := ih ht'
    change base k (vertex k t ht') + (k : ℤ) * t = (t.choose 2 : ℤ) + base k 0 at prev
    change base k (vertex k (t+1) ht) + (k : ℤ) * (t+1 : ℕ) = ((t+1).choose 2 : ℤ) + base k 0
    have hd : ((k-t : ℕ) : ℤ) = k - (t : ℤ) := by omega
    rw [hd] at he; push_cast; linarith

/-- A pile at `j`, compared to its height at `r`, is bounded by one of the two endpoint profiles. -/
private lemma pile_bound (k : ℕ) (j r : Vertex k) :
    (∑ i, (base k i - base k r + (k : ℤ) * (ramp j r - ramp j i))) ≤ ∑ i, base k i := by
  by_cases hj : j.val ≤ r.val
  · apply sum_le_sum; intro i _
    have h0 : ramp j r = 0 := by simp [ramp,Nat.sub_eq_zero_of_le hj]
    have h1 : 0 ≤ ramp j i := by dsimp [ramp]; positivity
    have h2 : 0 ≤ base k r := by dsimp [base]; positivity
    rw [h0]; nlinarith [mul_nonneg (Int.natCast_nonneg k) h1]
  · rw [← reflect_sum]
    apply sum_le_sum; intro i _
    have hdiff : ramp j r - ramp j i ≤ (i.val : ℤ) - r.val := by dsimp [ramp]; omega
    have hbound := mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg k)
    have hr : 0 ≤ reflected r := by dsimp [reflected]; positivity
    linarith [base_reflect k i,base_reflect k r]

private lemma normalized_bound {k : ℕ} (hk : 0 < k) (x : Vertex k → ℤ)
    (hx : ∀ j, 0 ≤ x j) (hm : ∑ j, x j = (k : ℤ)) (r : Vertex k) :
    (∑ i, (potential x i - potential x r)) ≤ ∑ i, base k i := by
  let q (j i : Vertex k) := base k i - base k r + (k : ℤ) * (ramp j r - ramp j i)
  have weighted (i : Vertex k) :
      (k : ℤ) * (potential x i - potential x r) = ∑ j, x j * q j i := by
    unfold potential q
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hm]
    have he (j : Vertex k) : x j * ((k : ℤ) * (ramp j r - ramp j i)) =
        k * (x j * ramp j r) - k * (x j * ramp j i) := by ring
    simp_rw [he, sum_sub_distrib, ← mul_sum]; ring
  have hb : (k : ℤ) * (∑ i, (potential x i - potential x r)) ≤ k * ∑ i, base k i := calc
    _ = ∑ i, ∑ j, x j * q j i := by rw [mul_sum]; exact sum_congr rfl fun i _ => weighted i
    _ = ∑ j, x j * ∑ i, q j i := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ j, x j * ∑ i, base k i := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pile_bound k j r) (hx j)
    _ = _ := by rw [← sum_mul,hm]
  exact le_of_mul_le_mul_left hb (by exact_mod_cast hk)

private lemma path_lengths (k : ℕ) : IsGreatest (lengths (path k) k) ((k+2).choose 3) := by
  have hp (i : Vertex k) : 0 ≤ pile 0 i := by dsimp [pile]; split <;> positivity
  have hm : ∑ i : Vertex k, pile 0 i = (k:ℤ) := by simp [pile]
  have he : potential (pile (0 : Vertex k)) = base k := by
    funext i; simp [potential,pile,ite_mul,ramp]
  have hs := path_state (pile (0 : Vertex k)) hm
  rw [he] at hs
  have hz : base k (last k) = 0 := by simp [base,last]
  obtain ⟨y,hy⟩ := attain (path k) (pathGraph_connected _) (base k) (fun i => Int.natCast_nonneg _) ⟨_,hz⟩
  rw [← hs,base_sum,Int.toNat_natCast] at hy
  refine ⟨⟨_,y,hp,hm,hy⟩, ?_⟩
  rintro l ⟨x,y,hx,hm,p⟩
  obtain ⟨r,_,hr⟩ := exists_min_image univ (potential x) ⟨0,mem_univ 0⟩
  have hs' := (path_state x hm).trans (state_shift _ _ (potential x r)).symm
  have hb := play_bound _ p _ (fun i => sub_nonneg.mpr (hr i (mem_univ i))) hs'
  cases k with
  | zero =>
    have xe (i) : x i = 0 := (sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).mp hm i (mem_univ i)
    have be (i : Vertex 0) : base 0 i = 0 := by fin_cases i <;> decide
    simp [potential,xe,be] at hb; omega
  | succ k =>
    have hu := normalized_bound (Nat.zero_lt_succ k) x hx hm r
    rw [base_sum] at hu; exact_mod_cast hb.trans hu

end ChipDuration

theorem OMA.solution : type_of% @OMA.S_mo_178545.main := by
  intro k
  exact ⟨ChipDuration.order_tree (ChipDuration.path_tree k), ChipDuration.order_tree (isTree_starGraph _),
    ChipDuration.path_lengths k, ChipDuration.star_lengths k⟩
