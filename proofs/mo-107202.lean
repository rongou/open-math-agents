import OMAStatements.S_mo_107202
open OMA.S_mo_107202
open BigOperators
namespace OMA.Proof107202

lemma complement_preconnected {V : Type} (G : SimpleGraph V)
    (h : ¬ G.Preconnected) : Gᶜ.Preconnected := by
  classical
  have hedge : ∀ {u v}, ¬ G.Reachable u v → Gᶜ.Adj u v := by
    intro u v huv
    have hne : u ≠ v := fun e => huv (e ▸ SimpleGraph.Reachable.refl u)
    exact ⟨hne, fun e => huv e.reachable⟩
  have hex : ∃ w z, ¬ G.Reachable w z := by
    unfold SimpleGraph.Preconnected at h
    push Not at h
    exact h
  obtain ⟨w, z, hwz⟩ := hex
  intro u v
  by_cases huv : G.Reachable u v
  · have ht : ∃ t, ¬ G.Reachable u t := by
      by_cases huw : G.Reachable u w
      · exact ⟨z, fun huz => hwz (huw.symm.trans huz)⟩
      · exact ⟨w, huw⟩
    obtain ⟨t, hut⟩ := ht
    exact (hedge hut).reachable.trans
      (hedge (fun htv => hut (huv.trans htv.symm))).reachable
  · exact (hedge huv).reachable

abbrev Bulk {n : ℕ} (k : ℕ) := {i : Fin n // k ≤ i.val}

def bulkGraph {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Bulk (n := n) k) :=
  G.comap Subtype.val

noncomputable def flip {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : Bool := by
  classical
  exact if (bulkGraph k G).Preconnected then false else true

def switch {V : Type} (b : Bool) (G : SimpleGraph V) : SimpleGraph V :=
  if b then Gᶜ else G

lemma switch_connected {n k : ℕ} (G : SimpleGraph (Fin n)) :
    (switch (flip k G) (bulkGraph k G)).Preconnected := by
  classical
  by_cases h : (bulkGraph k G).Preconnected
  · simpa [switch, flip, h] using h
  · simp [switch, flip, h, complement_preconnected _ h]

def repair {n : ℕ} (k : ℕ) (b : Bool) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj i j :=
    if i.val < k then
      if j.val < k then False else j.val = k ∨ G.Adj i j
    else if j.val < k then i.val = k ∨ G.Adj i j
    else (switch b G).Adj i j
  symm := by
    constructor
    intro i j
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp [hi, hj, G.adj_comm i j, (switch b G).adj_comm i j]
  loopless := by
    constructor
    intro i
    by_cases hi : i.val < k <;> simp [hi]

lemma repair_connected {n k : ℕ} (hn : k < n) (G : SimpleGraph (Fin n)) :
    (repair k (flip k G) G).Connected := by
  let r : Fin n := ⟨k, hn⟩
  let f : switch (flip k G) (bulkGraph k G) →g repair k (flip k G) G :=
    ⟨Subtype.val, by
      intro i j h
      change (if i.val.val < k then _ else _)
      simp only [not_lt.mpr i.property, not_lt.mpr j.property, if_false]
      revert h
      generalize flip k G = b
      cases b
      · intro h
        exact h
      · intro h
        exact ⟨fun e => h.1 (Subtype.ext e), h.2⟩⟩
  have hr : ∀ i, (repair k (flip k G) G).Reachable i r := by
    intro i
    by_cases hi : i.val < k
    · apply SimpleGraph.Adj.reachable
      change (if i.val < k then _ else _)
      simp [hi, r]
    · exact (switch_connected G ⟨i, Nat.le_of_not_gt hi⟩
          ⟨r, Nat.le_refl k⟩).map f
  let _ : Nonempty (Fin n) := ⟨r⟩
  exact ⟨fun i j => (hr i).trans (hr j).symm⟩

noncomputable def record {n : ℕ} (k : ℕ) (hn : k < n)
    (G : SimpleGraph (Fin n)) : Fin k → Fin (k+1) → Bool := by
  classical
  exact fun i j => decide (G.Adj (i.castLE (by omega)) (j.castLE (by omega)))

lemma repair_injective {n k : ℕ} (hn : k < n) :
    Function.Injective (fun G : SimpleGraph (Fin n) =>
      (flip k G, record k hn G, repair k (flip k G) G)) := by
  classical
  intro G H h
  have hb : flip k G = flip k H := congrArg Prod.fst h
  have hr : record k hn G = record k hn H := congrArg (fun x => x.2.1) h
  have he : repair k (flip k G) G = repair k (flip k G) H := by
    simpa only [← hb] using congrArg (fun x => x.2.2) h
  have hsmall (i j : Fin n) (hi : i.val < k) : G.Adj i j ↔ H.Adj i j := by
    by_cases hj : j.val ≤ k
    · have hv := congrFun (congrFun hr ⟨i.val, hi⟩) ⟨j.val, by omega⟩
      change decide (G.Adj i j) = decide (H.Adj i j) at hv
      simpa only [decide_eq_decide] using hv
    · have ha := iff_of_eq (congrArg (fun Q : SimpleGraph (Fin n) => Q.Adj i j) he)
      simpa only [repair, hi, if_true, show ¬ j.val < k by omega, if_false,
        show j.val ≠ k by omega, false_or] using ha
  ext i j
  by_cases hi : i.val < k
  · exact hsmall i j hi
  by_cases hj : j.val < k
  · simpa only [G.adj_comm j i, H.adj_comm j i] using hsmall j i hj
  by_cases hij : i = j
  · subst j
    simp
  have ha := iff_of_eq (congrArg (fun Q : SimpleGraph (Fin n) => Q.Adj i j) he)
  simp only [repair, hi, hj, if_false] at ha
  revert ha
  generalize flip k G = b
  cases b <;> simp [switch, SimpleGraph.compl_adj, hij] <;> tauto

lemma plane_dist (x y : ℝ) :
    dist (EuclideanSpace.single (0 : Fin 2) x) (EuclideanSpace.single (0 : Fin 2) y) = |x-y| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

end OMA.Proof107202
namespace OMA.Proof107202

def cheap {n : ℕ} (k : ℕ) (s r : Fin n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧
    ((i.val < k ↔ j.val < k) ∨ (i = s ∧ j = r) ∨ (j = s ∧ i = r))
  symm := by
    constructor
    intro i j h
    exact ⟨Ne.symm h.1, by tauto⟩
  loopless := by
    constructor
    intro i
    simp

lemma cheap_connected {n k : ℕ} {s r : Fin n}
    (hs : s.val < k) (hr : k ≤ r.val) : (cheap k s r).Connected := by
  have hedge : (cheap k s r).Adj s r := by
    refine ⟨?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    intro h
    subst r
    omega
  have hall : ∀ i, (cheap k s r).Reachable i r := by
    intro i
    by_cases hi : i.val < k
    · have hreach : (cheap k s r).Reachable i s := by
        by_cases e : i = s
        · subst i
          exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (G := cheap k s r)
            ⟨e, Or.inl (iff_of_true hi hs)⟩
      exact hreach.trans hedge.reachable
    · by_cases e : i = r
      · subst i
        exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (G := cheap k s r)
          ⟨e, Or.inl (iff_of_false hi (not_lt.mpr hr))⟩
  let _ : Nonempty (Fin n) := ⟨r⟩
  exact ⟨fun i j => (hall i).trans (hall j).symm⟩

noncomputable def coord {n : ℕ} (k : ℕ) (d : ℝ) (i : Fin n) : ℝ :=
  (if i.val < k then 0 else 1) + (i.val : ℝ) * d

noncomputable def points {n : ℕ} (k : ℕ) (d : ℝ) (i : Fin n) : Plane :=
  EuclideanSpace.single 0 (coord k d i)

lemma coord_strict {n k : ℕ} {d : ℝ} (hd : 0 < d) :
    StrictMono (coord (n := n) k d) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hreal : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij'
  have hm := mul_lt_mul_of_pos_right hreal hd
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · simpa [coord, hi, hj] using hm
  · simp only [coord, hi, hj, if_true, if_false]
    linarith
  · omega
  · simpa [coord, hi, hj] using hm

lemma points_dist {n k : ℕ} {d : ℝ} (hd : 0 < d) {i j : Fin n} (h : i < j) :
    dist (points k d i) (points k d j) = coord k d j - coord k d i := by
  rw [points, points, plane_dist, abs_of_neg (sub_neg.mpr (coord_strict hd h))]
  ring

lemma cheap_weight {n k : ℕ} {d : ℝ} (hd : 0 < d) {s r : Fin n}
    (hs : s.val < k) (hr : k ≤ r.val)
    {B : SimpleGraph (Fin n)} (hB : B ≤ cheap k s r) :
    weight (points k d) B ≤ (n : ℝ)^3 * d + 1 := by
  classical
  have hnon : 0 ≤ (n : ℝ) * d := by positivity
  have hsum : ∀ i j : Fin n,
      (if i < j ∧ B.Adj i j then dist (points k d i) (points k d j) else 0)
      ≤ (n : ℝ) * d + if i = s ∧ j = r then 1 else 0 := by
    intro i j
    split_ifs with h he he
    · obtain ⟨hij, hb⟩ := h
      rw [points_dist hd hij]
      obtain ⟨rfl, rfl⟩ := he
      simp only [coord, hs, not_lt.mpr hr, if_true, if_false]
      have hnr : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
      have hm := mul_le_mul_of_nonneg_right hnr hd.le
      have hns : 0 ≤ (i.val : ℝ) * d := by positivity
      linarith
    · obtain ⟨hij, hb⟩ := h
      have hij' : i.val < j.val := hij
      rw [points_dist hd hij]
      have hsame : i.val < k ↔ j.val < k := by
        rcases (hB hb).2 with hsame | hsr | hrs
        · exact hsame
        · exact (he hsr).elim
        · obtain ⟨rfl, rfl⟩ := hrs
          omega
      have hnj : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
      have hm := mul_le_mul_of_nonneg_right hnj hd.le
      have hni : 0 ≤ (i.val : ℝ) * d := by positivity
      by_cases hj : j.val < k
      · have hi := hsame.mpr hj
        simp only [coord, hi, hj, if_true, add_zero]
        linarith
      · have hi := mt hsame.mp hj
        simp only [coord, hi, hj, if_false, add_zero]
        linarith
    · linarith
    · simpa using hnon
  unfold weight
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ) * d + if i = s ∧ j = r then 1 else 0) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsum i j
    _ = _ := by
      have hinner (i : Fin n) :
          (∑ j : Fin n, if i = s ∧ j = r then (1 : ℝ) else 0) =
              if i = s then 1 else 0 := by
        by_cases h : i = s <;> simp [h]
      simp only [Finset.sum_add_distrib, hinner, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [show (∑ i : Fin n, if i = s then (1 : ℝ) else 0) = 1 by simp]
      ring

lemma exists_adj_of_reachable {V : Type} {G : SimpleGraph V} {i r : V}
    (h : G.Reachable i r) (hne : i ≠ r) : ∃ j, G.Adj i j := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact (hne rfl).elim
  | cons h _ => exact ⟨_, h⟩

lemma expensive_weight {n k : ℕ} (hn : k < n) {d : ℝ} (hd : 0 < d)
    {T : SimpleGraph (Fin n)} (ht : T.Connected)
    (hsmall : ∀ i j : Fin n, i.val < k → j.val < k → ¬ T.Adj i j) :
    (k : ℝ) ≤ weight (points k d) T := by
  classical
  let r : Fin n := ⟨k, hn⟩
  have hrow : ∀ i : Fin n,
      (if i.val < k then (1 : ℝ) else 0) ≤
        ∑ j : Fin n, if i < j ∧ T.Adj i j then dist (points k d i) (points k d j) else 0 := by
    intro i
    have hnon : ∀ j : Fin n,
        0 ≤ if i < j ∧ T.Adj i j then dist (points k d i) (points k d j) else 0 := by
      intro j
      split_ifs <;> positivity
    by_cases hi : i.val < k
    · have hir : i ≠ r := by
        intro e
        subst i
        exact (Nat.lt_irrefl k) hi
      obtain ⟨j, hej⟩ := exists_adj_of_reachable (ht.preconnected i r) hir
      have hj : ¬ j.val < k := fun hj => hsmall i j hi hj hej
      have hij : i < j := show i.val < j.val by omega
      have hle := Finset.single_le_sum (f := fun j : Fin n =>
        if i < j ∧ T.Adj i j then dist (points k d i) (points k d j) else 0)
        (fun j _ => hnon j) (Finset.mem_univ j)
      have hdij : 1 ≤ dist (points k d i) (points k d j) := by
        rw [points_dist hd hij]
        have hreal : (i.val : ℝ) ≤ (j.val : ℝ) := by
          exact_mod_cast (show i.val ≤ j.val from hij.le)
        have hm := mul_le_mul_of_nonneg_right hreal hd.le
        simp only [coord, hi, hj, if_true, if_false]
        linarith
      simpa only [hi, if_true] using hdij.trans
        (by simpa only [hij, hej, and_self, if_true] using hle)
    · simpa only [hi, if_false] using Finset.sum_nonneg (fun j _ => hnon j)
  unfold weight
  calc
    _ = ∑ i : Fin n, if i.val < k then (1 : ℝ) else 0 := by
      symm
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      let e : {i : Fin n // i ∈ Finset.univ.filter (fun i : Fin n => i.val < k)} ≃ Fin k :=
        { toFun := fun i => ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
          invFun := fun i => ⟨i.castLE (by omega), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, i.isLt⟩⟩
          left_inv := fun i => Subtype.ext (Fin.ext rfl)
          right_inv := fun i => Fin.ext rfl }
      simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e
    _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i

end OMA.Proof107202
open OMA.Proof107202

theorem OMA.solution : type_of% @OMA.S_mo_107202.main := by
  classical
  intro a ha
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * a)
  have hkpos : 0 < k := by
    by_contra! h
    have e : k = 0 := by omega
    subst k
    norm_num at hk
    linarith
  refine ⟨Nat.card (Bool × (Fin k → Fin (k+1) → Bool)), k+1, Nat.card_pos, ?_⟩
  intro n hn
  have hn' : k < n := by omega
  let d : ℝ := 1 / ((n : ℝ)^3 + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hbudget : (n : ℝ)^3 * d ≤ 1 := by
    dsimp [d]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨points k d, ?_, ?_, ?_⟩
  · intro i j h
    apply (coord_strict hd).injective
    simpa [points] using congrArg (fun x : Plane => x 0) h
  · intro i
    simp [points]
  let s : Fin n := ⟨0, by omega⟩
  let r : Fin n := ⟨k, hn'⟩
  have hs : s.val < k := hkpos
  have hr : k ≤ r.val := le_rfl
  obtain ⟨B, hB, hBt⟩ := (cheap_connected hs hr).exists_isTree_le
  have hcheap : weight (points k d) B ≤ 2 := by
    have h := cheap_weight hd hs hr hB
    linarith
  have hcost (G : SimpleGraph (Fin n)) :
      expensive a (points k d) (repair k (flip k G) G) := by
    refine ⟨repair_connected hn' G, B, hBt, ?_⟩
    intro T hTG hT
    calc
      _ ≤ a * 2 := mul_le_mul_of_nonneg_left hcheap ha.le
      _ < (k : ℝ) := by linarith
      _ ≤ _ := expensive_weight hn' hd hT.connected (by
        intro i j hi hj e
        have h := hTG e
        simpa only [repair, hi, hj, if_true] using h)
  let f : SimpleGraph (Fin n) →
      (Bool × (Fin k → Fin (k+1) → Bool)) ×
        {G : SimpleGraph (Fin n) // expensive a (points k d) G} :=
    fun G => ((flip k G, record k hn' G), ⟨repair k (flip k G) G, hcost G⟩)
  have hf : Function.Injective f := by
    intro G H h
    apply repair_injective hn'
    exact congrArg (fun x => (x.1.1, x.1.2, x.2.val)) h
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hf
