import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R1

-- Reduction opg-3-flow-conjecture.R2.H2.R1.H2.R2 of step opg-3-flow-conjecture.R2.H2.R1.H2
-- Credit: @Eloitor

namespace OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R2

open Finset OMA.S_opg_3_flow_conjecture

/-!
# A reduction to two rooted extension problems for Tutte’s 3-flow conjecture

Use signed cut vectors. For each edge, the entry of a set is the indicator
of its head minus the indicator of its tail, modulo three. On disjoint
sets, two nonzero entries for the same edge must be opposites.

The two extension problems below concern a single shore. The external
vertices can all be identified to a root. Only the values on the edges
incident with that root are prescribed, subject to balance there.

We induct on the number of vertices plus the number of active columns.
Contraction and gluing remove small interior cuts and parallel edges.
Pairing two edges at an interior vertex reduces its degree by two,
and a remaining degree-two vertex can be suppressed. The remaining
interior vertices all have degree five.

The final hypothesis in each problem gives a test for a minimal obstruction.
For each interior edge i there must be a balanced assignment with exactly
that zero. Direct every other interior edge from its +1 end to its -1 end
after multiplying by the assignment. The two endpoints of i must be
separated in both directions by cuts with no outgoing interior arc.
The proof of blocked_cut constructs the separating cuts.

For background on flow extension see Jiaao Li, Flow Extensions and Group
Connectivity with Applications, arXiv:2005.00297.
-/

variable {V E : Type} [Fintype E] [DecidableEq V]

lemma dot_agree (r f g : E → ZMod 3) (h : ∀ i, r i ≠ 0 → f i = g i) :
    r ⬝ᵥ f = r ⬝ᵥ g := by
  apply sum_congr rfl
  intro i _
  by_cases hi : r i = 0
  · simp [hi]
  · rw [h i hi]

lemma two_units (s : ZMod 3) : ∃ a b : ZMod 3, a ≠ 0 ∧ b ≠ 0 ∧ a + b = s := by
  revert s
  decide

lemma prescribe_two (r f : E → ZMod 3) (a b : E) (hab : a ≠ b)
    (ha : r a ≠ 0) (hb : r b ≠ 0) (hf : ∀ i, f i ≠ 0) :
    ∃ g : E → ZMod 3, (∀ i, g i ≠ 0) ∧ r ⬝ᵥ g = 0 ∧
      ∀ i, i ≠ a → i ≠ b → g i = f i := by
  classical
  let T := (univ.erase a).erase b
  obtain ⟨x,y,hx,hy,hxy⟩ := two_units (-(∑ i ∈ T, r i * f i))
  let g := fun i => if i = a then x / r a else if i = b then y / r b else f i
  have he : ∀ i, i ≠ a → i ≠ b → g i = f i := by
    intro i h k
    simp [g, h, k]
  refine ⟨g, ?_, ?_, he⟩
  · intro i
    unfold g
    split_ifs
    · exact div_ne_zero hx ha
    · exact div_ne_zero hy hb
    · exact hf i
  · unfold dotProduct
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
    have ht : ∑ i ∈ T, r i * g i = ∑ i ∈ T, r i * f i := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨h, k⟩ := mem_erase.mp hi
      rw [he i (mem_erase.mp k).1 h]
    rw [ht, ← add_assoc]
    have hga : r a * g a = x := by simp [g, mul_div_cancel₀ _ ha]
    have hgb : r b * g b = y := by simp [g, hab.symm, mul_div_cancel₀ _ hb]
    rw [hga, hgb, hxy, neg_add_cancel]

lemma cut_lower [Fintype V] (t h : E → V) (hc : EdgeConnected t h 4)
    (S : Finset V) (hne : S.Nonempty) (hp : S ≠ univ) :
    4 ≤ (univ.filter fun e => ¬ (t e ∈ S ↔ h e ∈ S)).card := by
  apply le_of_not_gt
  intro hsmall
  obtain ⟨u,hu⟩ := hne
  apply hp
  refine eq_univ_of_forall fun v => ?_
  have path := hc _ hsmall u v
  induction path with
  | refl => exact hu
  | tail _ step ih =>
    obtain ⟨e, he, hed⟩ := step
    have hm : t e ∈ S ↔ h e ∈ S := by
      exact of_not_not fun hne => he (mem_filter.mpr ⟨mem_univ _, hne⟩)
    rcases hed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hm.mp ih
    · exact hm.mpr ih

omit [Fintype E] in
lemma disjoint_zero (A : Finset V) (b : Finset V → E → ZMod 3)
    (add : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → b (S ∪ T) = b S + b T)
    (opp : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ e, b S e ≠ 0 → b T e ≠ 0 →
      b S e + b T e = 0)
    {R U T : Finset V} (hr : R ⊆ A) (hu : U ⊆ R) (ht : T ⊆ A) (hd : Disjoint R T)
    {e : E} (hz : b R e = 0) (hn : b U e ≠ 0) : b T e = 0 := by
  by_contra h
  have hsub : R \ U ⊆ A := sdiff_subset.trans hr
  have eq := congrFun (add U (hu.trans hr) (R \ U) hsub disjoint_sdiff_self_left.symm) e
  rw [union_sdiff_of_subset hu, Pi.add_apply, hz] at eq
  have hk : b (R \ U) e ≠ 0 := by
    intro he
    rw [he, add_zero] at eq
    exact hn eq.symm
  have h1 := opp U (hu.trans hr) T ht (Disjoint.mono_left hu hd) e hn h
  have h2 := opp (R \ U) hsub T ht (Disjoint.mono_left sdiff_subset hd) e hk h
  have hz3 : ∀ a b c : ZMod 3, 0 = a + b → a + c = 0 → b + c = 0 → a = 0 := by decide
  exact hn (hz3 _ _ _ eq h1 h2)

lemma patch_shore (A : Finset V) (b : Finset V → E → ZMod 3)
    (add : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → b (S ∪ T) = b S + b T)
    (opp : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ e, b S e ≠ 0 → b T e ≠ 0 →
      b S e + b T e = 0)
    {R : Finset V} (hr : R ⊆ A) (f g : E → ZMod 3)
    (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0) (he : ∀ i, b R i ≠ 0 → g i = f i)
    (out : ∀ x ∈ A, x ∉ R → b {x} ⬝ᵥ f = 0) (ins : ∀ x ∈ R, b {x} ⬝ᵥ g = 0) :
    ∃ k : E → ZMod 3, (∀ i, k i ≠ 0) ∧ (∀ i, b A i ≠ 0 → k i = f i) ∧
        ∀ x ∈ A, b {x} ⬝ᵥ k = 0 := by
  classical
  let k := fun i => if ∃ x ∈ R, b {x} i ≠ 0 then g i else f i
  refine ⟨k, fun i => by unfold k; split <;> [exact hg i; exact hf i], ?_, ?_⟩
  · intro i hi
    unfold k
    split
    · next hu =>
        obtain ⟨x,hx,hb⟩ := hu
        apply he
        intro hz
        have h0 := disjoint_zero A b add opp hr (singleton_subset_iff.mpr hx)
          (show A \ R ⊆ A from sdiff_subset) disjoint_sdiff_self_left.symm hz hb
        have h1 := congrFun (add R hr (A \ R) sdiff_subset disjoint_sdiff_self_left.symm) i
        rw [union_sdiff_of_subset hr, Pi.add_apply, hz, h0, add_zero] at h1
        exact hi h1
    · rfl
  · intro x hx
    by_cases h : x ∈ R
    · refine (dot_agree _ k g ?_).trans (ins x h)
      intro i hi
      exact if_pos ⟨x,h,hi⟩
    · refine (dot_agree _ k f ?_).trans (out x hx h)
      intro i hi
      unfold k
      split
      · next hu =>
          obtain ⟨y,hy,hb⟩ := hu
          apply he
          intro hz
          exact hi (disjoint_zero A b add opp hr (singleton_subset_iff.mpr hy)
            (singleton_subset_iff.mpr hx) (disjoint_singleton_right.mpr h) hz hb)
      · rfl

lemma balance_degree_two (r g : E → ZMod 3) (a : E) (ha : r a ≠ 0)
    (hd : (univ.filter fun i => r i ≠ 0).card = 2) (ng : ∀ i, g i ≠ 0) :
    ∃ k : E → ZMod 3, (∀ i, k i ≠ 0) ∧ r ⬝ᵥ k = 0 ∧ ∀ i, i ≠ a → k i = g i := by
  classical
  let T := univ.filter fun i => r i ≠ 0
  have ht : a ∈ T := mem_filter.mpr ⟨mem_univ _,ha⟩
  have hcard : (T.erase a).card = 1 := by rw [card_erase_of_mem ht,show T.card = 2 from hd]
  obtain ⟨j,hj⟩ := card_eq_one.mp hcard
  have hjt : j ∈ T.erase a := by rw [hj]; simp
  obtain ⟨hne,h⟩ := mem_erase.mp hjt
  have hn := (mem_filter.mp h).2
  let k := fun i => if i = a then -(r j * g j) / r a else g i
  refine ⟨k,?_,?_,fun i hi => if_neg hi⟩
  · intro i
    unfold k
    split
    · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn (ng j))) ha
    · exact ng i
  · have eq : r ⬝ᵥ k = ∑ i ∈ T, r i * k i := by
      unfold dotProduct T
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : r i = 0 <;> simp [hi]
    rw [eq,← add_sum_erase _ _ ht,hj,sum_singleton]
    simp [k,hne,mul_div_cancel₀ _ ha]

/- A column shared by two vertices vanishes on the outside boundary.
Changing its value transfers a prescribed amount between those vertices. -/
omit [Fintype E] in
lemma shared_column (A : Finset V) (b : Finset V → E → ZMod 3)
    (add : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → b (S ∪ T) = b S + b T)
    (opp : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ e, b S e ≠ 0 → b T e ≠ 0 →
      b S e + b T e = 0)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    {i : E} (xi : b {x} i ≠ 0) (yi : b {y} i ≠ 0) :
    b A i = 0 ∧ ∀ z ∈ A, b {z} i = (if z = x then b {x} i else 0) -
      (if z = y then b {x} i else 0) := by
  have xs := singleton_subset_iff.mpr hx
  have ys := singleton_subset_iff.mpr hy
  have hd : Disjoint ({x} : Finset V) {y} := by simp [hxy]
  have o := opp _ xs _ ys hd i xi yi
  have h0 : b {x,y} i = 0 := by simpa [o] using congrFun (add _ xs _ ys hd) i
  have pair : ({x,y} : Finset V) ⊆ A := insert_subset hx ys
  constructor
  · have h1 := disjoint_zero A b add opp pair (show ({x} : Finset V) ⊆ {x,y} by simp)
      (show A \ {x,y} ⊆ A from sdiff_subset) disjoint_sdiff_self_left.symm h0 xi
    have h := congrFun (add _ pair _ (show A \ {x,y} ⊆ A from sdiff_subset)
      disjoint_sdiff_self_left.symm) i
    rwa [union_sdiff_of_subset pair,Pi.add_apply,h0,h1,add_zero] at h
  · intro z hz
    by_cases zx : z = x
    · subst z
      simp [hxy]
    by_cases zy : z = y
    · subst z
      simp [zx,eq_neg_of_add_eq_zero_right o]
    simp only [if_neg zx,if_neg zy,sub_zero]
    exact disjoint_zero A b add opp pair (by simp) (singleton_subset_iff.mpr hz)
      (by simp [zx,zy]) h0 xi

/- A balanced labelling except for a missing edge can be repaired if
a directed path joins its ends within the shore. Grow a largest set reachable by sending
one unit, using only edges internal to the set. This avoids choosing paths. -/
set_option maxHeartbeats 1500000 in
lemma blocked_cut [DecidableEq E] (A : Finset V) (b : Finset V → E → ZMod 3)
    (add : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → b (S ∪ T) = b S + b T)
    (opp : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ e, b S e ≠ 0 → b T e ≠ 0 →
      b S e + b T e = 0)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    {i : E} (xi : b {x} i ≠ 0) (yi : b {y} i ≠ 0)
    (g : E → ZMod 3) (gi : g i = 0) (ng : ∀ e, e ≠ i → g e ≠ 0)
    (bg : ∀ v ∈ A, b {v} ⬝ᵥ g = 0)
    (bad : ¬ ∃ l : E → ZMod 3, (∀ e, l e ≠ 0) ∧ (∀ e, b A e ≠ 0 → l e = g e) ∧
        ∀ v ∈ A, b {v} ⬝ᵥ l = 0) :
    ∃ S ⊆ A, x ∈ S ∧ y ∉ S ∧ ∀ u ∈ S, ∀ v ∈ A \ S, ∀ e,
      b {v} e ≠ 0 → b {u} e * g e ≠ 1 := by
  classical
  let δ := fun z w : V => if z = w then (1 : ZMod 3) else 0
  let good := fun S : Finset V => x ∈ S ∧ ∀ u ∈ S, ∃ l : E → ZMod 3,
    l i = 0 ∧ (∀ e, e ≠ i → l e ≠ 0) ∧ (∀ e, b A e ≠ 0 → l e = g e) ∧
    (∀ v ∈ A \ S, ∀ e, b {v} e ≠ 0 → l e = g e) ∧
    ∀ z ∈ A, b {z} ⬝ᵥ l = δ z x - δ z u
  have start : good {x} := by
    refine ⟨mem_singleton_self _,?_⟩
    intro u hu
    obtain rfl := mem_singleton.mp hu
    exact ⟨g,gi,ng,fun _ _ => rfl,fun _ _ _ _ => rfl,fun z hz => by rw [bg z hz,sub_self]⟩
  obtain ⟨S,hs,largest⟩ := exists_max_image (A.powerset.filter good) card
    ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),start⟩⟩
  obtain ⟨sub,goodS⟩ := mem_filter.mp hs
  have sa := mem_powerset.mp sub
  refine ⟨S,sa,goodS.1,?_,?_⟩
  · intro ys
    obtain ⟨l,li,nl,el,_,bl⟩ := goodS.2 y ys
    obtain ⟨ai,col⟩ := shared_column A b add opp hx hy hxy xi yi
    let d := (-1 : ZMod 3) / b {x} i
    have dx : b {x} i * d = -1 := mul_div_cancel₀ _ xi
    apply bad
    refine ⟨l + Pi.single i d,?_,?_,?_⟩
    · intro e
      by_cases h : e = i
      · subst e
        simpa [li] using (show d ≠ 0 from div_ne_zero (neg_ne_zero.mpr one_ne_zero) xi)
      · simpa [Pi.single_eq_of_ne h] using nl e h
    · intro e he
      have h : e ≠ i := by rintro rfl; contradiction
      simp [Pi.single_eq_of_ne h,el e he]
    · intro z hz
      rw [dotProduct_add,dotProduct_single,bl z hz,col z hz,sub_mul,ite_mul,ite_mul,dx]
      unfold δ
      split_ifs <;> ring
  · intro u hu v hv e ve ue
    obtain ⟨va,vs⟩ := mem_sdiff.mp hv
    have uv : u ≠ v := by rintro rfl; contradiction
    have bu : b {u} e ≠ 0 := by intro h; simp [h] at ue
    have ei : e ≠ i := by rintro rfl; simp [gi] at ue
    obtain ⟨ae,col⟩ := shared_column A b add opp (sa hu) va uv bu ve
    have larger : good (insert v S) := by
      refine ⟨mem_insert_of_mem goodS.1,?_⟩
      intro w hw
      rcases mem_insert.mp hw with heq | hw
      · subst w
        obtain ⟨l,li,nl,el,fl,bl⟩ := goodS.2 u hu
        have le := fl _ (mem_sdiff.mpr ⟨va,vs⟩) e ve
        refine ⟨l + Pi.single e (g e),by simp [Pi.single_eq_of_ne ei.symm,li],?_,?_,?_,?_⟩
        · intro j ji
          by_cases h : j = e
          · subst j
            have double : ∀ a : ZMod 3, a ≠ 0 → a + a ≠ 0 := by decide
            simpa [le] using double _ (ng e ei)
          · simpa [Pi.single_eq_of_ne h] using nl j ji
        · intro j hj
          have h : j ≠ e := by rintro rfl; contradiction
          simp [Pi.single_eq_of_ne h,el j hj]
        · intro z hz j hj
          obtain ⟨za,zn⟩ := mem_sdiff.mp hz
          have zu : z ≠ u := fun h => zn (h.symm ▸ mem_insert_of_mem hu)
          have zv := (not_or.mp (mt mem_insert.mpr zn)).1
          have h : j ≠ e := by
            rintro rfl
            exact hj (by simp [col z za,zu,zv])
          have lz := fl z (mem_sdiff.mpr ⟨za,(not_or.mp (mt mem_insert.mpr zn)).2⟩) j hj
          simp [Pi.single_eq_of_ne h,lz]
        · intro z hz
          rw [dotProduct_add,dotProduct_single,bl z hz,col z hz,sub_mul,ite_mul,ite_mul,ue]
          unfold δ
          split_ifs <;> ring
      · obtain ⟨l,li,nl,el,fl,bl⟩ := goodS.2 w hw
        refine ⟨l,li,nl,el,?_,bl⟩
        intro z hz
        obtain ⟨za,zn⟩ := mem_sdiff.mp hz
        exact fl z (mem_sdiff.mpr ⟨za,(not_or.mp (mt mem_insert.mpr zn)).2⟩)
    have hle := largest (insert v S)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset va sa),larger⟩)
    rw [card_insert_of_notMem vs] at hle
    omega

/-- Four prescribed edges at the root. -/
def H1 : Prop :=
  ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E] (A : Finset V) (b : Finset V → E → ZMod 3),
    let cut := fun S => univ.filter fun e => b S e ≠ 0
    (∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → b (S ∪ T) = b S + b T) →
    (∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ e, b S e ≠ 0 → b T e ≠ 0 → b S e + b T e = 0) →
    (cut A).card = 4 →
    (∀ x ∈ A, (cut {x}).card = 5) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (cut {x} ∩ cut {y}).card ≤ 1) →
    (∀ S ⊂ A, 1 < S.card → 6 ≤ (cut S).card) →
    ∀ f : E → ZMod 3, (∀ e, f e ≠ 0) → b A ⬝ᵥ f = 0 →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ i ∈ cut {x} ∩ cut {y},
        ∃ g : E → ZMod 3, g i = 0 ∧ (∀ e, e ≠ i → g e ≠ 0) ∧
          (∀ e, b A e ≠ 0 → g e = f e) ∧ (∀ v ∈ A, b {v} ⬝ᵥ g = 0) ∧
          let blocked := fun p q => ∃ S ⊆ A, p ∈ S ∧ q ∉ S ∧
            ∀ u ∈ S, ∀ v ∈ A \ S, ∀ e, b {v} e ≠ 0 → b {u} e * g e ≠ 1
          blocked x y ∧ blocked y x) →
      ∃ g : E → ZMod 3, (∀ e, g e ≠ 0) ∧ (∀ e, b A e ≠ 0 → g e = f e) ∧
        ∀ x ∈ A, b {x} ⬝ᵥ g = 0

/-- Five prescribed edges at the root. -/
def H2 : Prop :=
  ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E] (A : Finset V) (b : Finset V → E → ZMod 3),
    let cut := fun S => univ.filter fun e => b S e ≠ 0
    (∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → b (S ∪ T) = b S + b T) →
    (∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ e, b S e ≠ 0 → b T e ≠ 0 → b S e + b T e = 0) →
    (cut A).card = 5 →
    (∀ x ∈ A, (cut {x}).card = 5) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (cut {x} ∩ cut {y}).card ≤ 1) →
    (∀ S ⊂ A, 1 < S.card → 6 ≤ (cut S).card) →
    ∀ f : E → ZMod 3, (∀ e, f e ≠ 0) → b A ⬝ᵥ f = 0 →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ i ∈ cut {x} ∩ cut {y},
        ∃ g : E → ZMod 3, g i = 0 ∧ (∀ e, e ≠ i → g e ≠ 0) ∧
          (∀ e, b A e ≠ 0 → g e = f e) ∧ (∀ v ∈ A, b {v} ⬝ᵥ g = 0) ∧
          let blocked := fun p q => ∃ S ⊆ A, p ∈ S ∧ q ∉ S ∧
            ∀ u ∈ S, ∀ v ∈ A \ S, ∀ e, b {v} e ≠ 0 → b {u} e * g e ≠ 1
          blocked x y ∧ blocked y x) →
      ∃ g : E → ZMod 3, (∀ e, g e ≠ 0) ∧ (∀ e, b A e ≠ 0 → g e = f e) ∧
        ∀ x ∈ A, b {x} ⬝ᵥ g = 0

section

set_option maxHeartbeats 8000000 in
lemma extension [DecidableEq E] (h4 : H1) (h5 : H2)
    (A : Finset V) (b : Finset V → E → ZMod 3)
    (add : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → b (S ∪ T) = b S + b T)
    (opp : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ e, b S e ≠ 0 → b T e ≠ 0 →
      b S e + b T e = 0)
    (upper : (univ.filter fun e => b A e ≠ 0).card ≤ 5)
    (lower : ∀ S ⊆ A, S.Nonempty → 4 ≤ (univ.filter fun e => b S e ≠ 0).card)
    (f : E → ZMod 3) (nz : ∀ i, f i ≠ 0) (bal : b A ⬝ᵥ f = 0) :
    ∃ g : E → ZMod 3, (∀ e, g e ≠ 0) ∧ (∀ e, b A e ≠ 0 → g e = f e) ∧
        ∀ x ∈ A, b {x} ⬝ᵥ g = 0 := by
  classical
  let cut := fun (c : Finset V → E → ZMod 3) (S : Finset V) =>
    univ.filter fun i => c S i ≠ 0
  let live := fun (C : Finset V) (c : Finset V → E → ZMod 3) =>
    univ.filter fun i => ∃ S ⊆ C, c S i ≠ 0
  let size := fun C c => (C : Finset V).card + (live C c).card
  have mem (c : Finset V → E → ZMod 3) (S : Finset V) (i : E) :
      i ∈ cut c S ↔ c S i ≠ 0 := by simp [cut]
  generalize heq : size A b = n
  induction n using Nat.strong_induction_on generalizing A b f with
  | h n ih =>
  change (cut b A).card ≤ 5 at upper
  change ∀ S ⊆ A, S.Nonempty → 4 ≤ (cut b S).card at lower
  by_cases big : 1 < A.card
  case neg =>
    refine ⟨f,nz,fun _ _ => rfl,fun x hx => ?_⟩
    have eq : ({x} : Finset V) = A := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr hx) (by simpa using le_of_not_gt big)
    rw [eq, bal]
  have low := lower A Subset.rfl (card_pos.mp (by omega))
  -- Contract any block R to its representative x. A cut in the smaller
  -- graph pulls back to a cut containing either all or none of R.
  have contract (c : Finset V → E → ZMod 3)
      (ca : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → c (S ∪ T) = c S + c T)
      (co : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ e, c S e ≠ 0 → c T e ≠ 0 →
        c S e + c T e = 0)
      (cl : live A c ⊆ live A b) (cb : c A = b A)
      (R : Finset V) (hr : R ⊆ A) (hr2 : 1 < R.card)
      (safe : ∀ S ⊆ A, S.Nonempty → (R ⊆ S ∨ Disjoint R S) → 4 ≤ (cut c S).card) :
      ∃ g : E → ZMod 3, (∀ i, g i ≠ 0) ∧ (∀ i, b A i ≠ 0 → g i = f i) ∧
        c R ⬝ᵥ g = 0 ∧ ∀ y ∈ A, y ∉ R → c {y} ⬝ᵥ g = 0 := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hr2
    let C := insert x (A \ R)
    let p := fun S : Finset V => if x ∈ S then S ∪ R else S
    have hc : C ⊂ A := by
      refine ⟨insert_subset (hr hx) sdiff_subset,fun h => ?_⟩
      have := h (hr hy)
      simp [C, hxy.symm, hy] at this
    have sub (S : Finset V) (hs : S ⊆ C) : p S ⊆ A := by
      unfold p
      split
      · exact union_subset (hs.trans hc.1) hr
      · exact hs.trans hc.1
    have dis (S : Finset V) (hs : S ⊆ C) (h : x ∉ S) : Disjoint R S := by
      apply disjoint_left.mpr
      intro i hi his
      have := hs his
      simp only [C,mem_insert,mem_sdiff] at this
      rcases this with rfl | k
      · exact h his
      · exact k.2 hi
    have pu (S T : Finset V) : p (S ∪ T) = p S ∪ p T := by
      ext z
      simp only [p,mem_union]
      split_ifs <;> simp only [mem_union] <;> tauto
    have pd (S : Finset V) (hs : S ⊆ C) (T : Finset V) (ht : T ⊆ C)
        (hd : Disjoint S T) : Disjoint (p S) (p T) := by
      unfold p
      split_ifs with h k
      · exact (disjoint_left.mp hd h k).elim
      · exact disjoint_union_left.mpr ⟨hd,dis T ht k⟩
      · exact disjoint_union_right.mpr ⟨hd,(dis S hs h).symm⟩
      · exact hd
    have pc : p C = A := by
      unfold p
      rw [if_pos (mem_insert_self _ _)]
      refine Subset.antisymm (union_subset hc.1 hr) ?_
      intro i hi
      by_cases h : i ∈ R
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hi,h⟩))
    let d := fun S => c (p S)
    have hda : d C = b A := by simp only [d,pc,cb]
    have hdl : live C d ⊆ live A b := by
      intro i hi
      obtain ⟨S,hs,h⟩ := (mem_filter.mp hi).2
      exact cl (mem_filter.mpr ⟨mem_univ _,p S,sub S hs,h⟩)
    have lt : size C d < n := by
      rw [← heq]
      exact Nat.add_lt_add_of_lt_of_le (card_lt_card hc) (card_le_card hdl)
    have hdadd : ∀ S ⊆ C, ∀ T ⊆ C, Disjoint S T → d (S ∪ T) = d S + d T := by
      intro S hs T ht hd
      unfold d
      rw [pu,ca _ (sub S hs) _ (sub T ht) (pd S hs T ht hd)]
    have hdlo : ∀ S ⊆ C, S.Nonempty → 4 ≤ (cut d S).card := by
      intro S hs h
      apply safe (p S) (sub S hs)
      · unfold p
        split
        · exact h.mono subset_union_left
        · exact h
      · unfold p
        split
        · exact Or.inl subset_union_right
        · next h => exact Or.inr (dis S hs h)
    obtain ⟨g,ng,eg,bg⟩ := ih _ lt C d hdadd
      (fun S hs T ht hd => co _ (sub S hs) _ (sub T ht) (pd S hs T ht hd))
      (by rw [hda]; exact upper) hdlo f nz (by rw [hda]; exact bal) rfl
    rw [hda] at eg
    refine ⟨g,ng,eg,?_,?_⟩
    · have h := bg x (mem_insert_self _ _)
      have px : p {x} = R := by simp [p,hx]
      simpa only [d,px] using h
    · intro z hz hzr
      have h := bg z (mem_insert_of_mem (mem_sdiff.mpr ⟨hz,hzr⟩))
      have px : p {z} = {z} := by simp [p,show x ≠ z by rintro rfl; contradiction]
      simpa only [d,px] using h
  -- An interior small cut gives two strictly smaller extension problems.
  by_cases robust : ∀ S ⊂ A, 1 < S.card → 6 ≤ (cut b S).card
  case neg =>
    push Not at robust
    obtain ⟨R,hr,hr2,small⟩ := robust
    obtain ⟨g,ng,eg,zg,og⟩ := contract b add opp Subset.rfl rfl R hr.1 hr2
      (fun S hs h _ => lower S hs h)
    have ll : live R b ⊆ live A b := by
      intro i hi
      obtain ⟨S,hs,h⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,S,hs.trans hr.1,h⟩
    have lt : size R b < n := by
      rw [← heq]
      exact Nat.add_lt_add_of_lt_of_le (card_lt_card hr) (card_le_card ll)
    obtain ⟨k,nk,ek,ik⟩ := ih _ lt R b
      (fun S hs T ht => add S (hs.trans hr.1) T (ht.trans hr.1))
      (fun S hs T ht => opp S (hs.trans hr.1) T (ht.trans hr.1))
      (show (cut b R).card ≤ 5 by omega) (fun S hs => lower S (hs.trans hr.1)) g ng zg rfl
    obtain ⟨l,nl,el,il⟩ := patch_shore A b add opp hr.1 g k ng nk ek og ik
    exact ⟨l,nl,fun i hi => (el i hi).trans (eg i hi),il⟩
  -- To undo the contraction of a pair it suffices to balance one
  -- endpoint using their common edges. The second then balances too.
  have undo (c : Finset V → E → ZMod 3)
      (ca : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → c (S ∪ T) = c S + c T)
      (co : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ e, c S e ≠ 0 → c T e ≠ 0 →
        c S e + c T e = 0)
      (cl : live A c ⊆ live A b) (cb : c A = b A)
      (x y : V) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
      (safe : ∀ S ⊆ A, S.Nonempty → S ≠ {x} → 4 ≤ (cut c S).card)
      (fix : ∀ g : E → ZMod 3, (∀ i, g i ≠ 0) →
        ∃ k : E → ZMod 3, (∀ i, k i ≠ 0) ∧ c {x} ⬝ᵥ k = 0 ∧
          ∀ i, i ∉ cut c {x} ∩ cut c {y} → k i = g i) :
      ∃ g : E → ZMod 3, (∀ i, g i ≠ 0) ∧ (∀ i, b A i ≠ 0 → g i = f i) ∧
        ∀ z ∈ A, c {z} ⬝ᵥ g = 0 := by
    have hr : ({x,y} : Finset V) ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
    obtain ⟨g,ng,eg,zg,og⟩ := contract c ca co cl cb {x,y} hr (by simp [hne])
      (by
        intro S hs hn h
        apply safe S hs hn
        rintro rfl
        rcases h with h | h
        · exact hne.symm (mem_singleton.mp (h (by simp)))
        · exact disjoint_left.mp h (mem_insert_self _ _) (mem_singleton_self _))
    obtain ⟨k,nk,zk,ek⟩ := fix g ng
    have hs := singleton_subset_iff.mpr hx
    have ht := singleton_subset_iff.mpr hy
    have hd : Disjoint ({x} : Finset V) {y} := by simp [hne]
    have pair : c {x,y} = c {x} + c {y} := by
      simpa using ca _ hs _ ht hd
    have eq : ∀ i, c {x,y} i ≠ 0 → k i = g i := by
      intro i hi
      apply ek
      intro h
      rw [pair,Pi.add_apply] at hi
      exact hi (co _ hs _ ht hd i ((mem _ _ _).mp (mem_inter.mp h).1)
        ((mem _ _ _).mp (mem_inter.mp h).2))
    have bk := (dot_agree _ k g eq).trans zg
    rw [pair,add_dotProduct,zk,zero_add] at bk
    have ik : ∀ z ∈ ({x,y} : Finset V), c {z} ⬝ᵥ k = 0 := by
      simp only [mem_insert,mem_singleton]
      rintro z (rfl | rfl)
      · exact zk
      · exact bk
    obtain ⟨l,nl,el,il⟩ := patch_shore A c ca co hr g k ng nk eq og ik
    rw [cb] at el
    exact ⟨l,nl,fun i hi => (el i hi).trans (eg i hi),il⟩
  by_cases simple : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (cut b {x} ∩ cut b {y}).card ≤ 1
  case neg =>
    push Not at simple
    obtain ⟨x,hx,y,hy,hxy,hm⟩ := simple
    apply undo b add opp Subset.rfl rfl x y hx hy hxy (fun S hs h _ => lower S hs h)
    intro g ng
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hm
    obtain ⟨k,nk,zk,ek⟩ := prescribe_two (b {x}) g i j hij
      ((mem _ _ _).mp (mem_inter.mp hi).1) ((mem _ _ _).mp (mem_inter.mp hj).1) ng
    refine ⟨k,nk,zk,fun e he => ek e ?_ ?_⟩
    · rintro rfl
      contradiction
    · rintro rfl
      contradiction
  by_cases regular : ∀ x ∈ A, (cut b {x}).card = 5
  · -- Every internal edge must be the unique zero of a balanced
    -- assignment. Otherwise a contraction already provides an extension.
    by_contra bad
    have holes : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ i ∈ cut b {x} ∩ cut b {y},
        ∃ g : E → ZMod 3, g i = 0 ∧ (∀ e, e ≠ i → g e ≠ 0) ∧
          (∀ e, b A e ≠ 0 → g e = f e) ∧ (∀ v ∈ A, b {v} ⬝ᵥ g = 0) ∧
          let blocked := fun p q => ∃ S ⊆ A, p ∈ S ∧ q ∉ S ∧
            ∀ u ∈ S, ∀ v ∈ A \ S, ∀ e, b {v} e ≠ 0 → b {u} e * g e ≠ 1
          blocked x y ∧ blocked y x := by
      intro x hx y hy xy i hi
      obtain ⟨xi,yi⟩ := mem_inter.mp hi
      rw [mem] at xi yi
      obtain ⟨ai,col⟩ := shared_column A b add opp hx hy xy xi yi
      obtain ⟨l,nl,el,zl,ol⟩ := contract b add opp Subset.rfl rfl {x,y}
        (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [xy])
        (fun S hs h _ => lower S hs h)
      have hd : Disjoint ({x} : Finset V) {y} := by simp [xy]
      have pair : b {x,y} = b {x} + b {y} := by
        simpa using add _ (singleton_subset_iff.mpr hx) _ (singleton_subset_iff.mpr hy) hd
      rw [pair,add_dotProduct] at zl
      let d := -(b {x} ⬝ᵥ l) / b {x} i
      have dx : b {x} i * d = -(b {x} ⬝ᵥ l) := mul_div_cancel₀ _ xi
      let g := l + Pi.single i d
      have eq (e : E) (he : e ≠ i) : g e = l e := by simp [g,Pi.single_eq_of_ne he]
      have ng (e : E) (he : e ≠ i) : g e ≠ 0 := by rw [eq _ he]; exact nl e
      have eg (e : E) (he : b A e ≠ 0) : g e = f e :=
        (eq e (by rintro rfl; contradiction)).trans (el e he)
      have bg (z : V) (hz : z ∈ A) : b {z} ⬝ᵥ g = 0 := by
        unfold g
        rw [dotProduct_add,dotProduct_single,col z hz,sub_mul,ite_mul,ite_mul,dx]
        by_cases zx : z = x
        · subst z
          simp [xy]
        by_cases zy : z = y
        · subst z
          simpa [zx,add_comm] using zl
        · simp [zx,zy,ol z hz (by simp [zx,zy])]
      have gi : g i = 0 := by
        by_contra hn
        exact bad ⟨g,fun e => if h : e = i then h.symm ▸ hn else ng e h,eg,bg⟩
      have stuck : ¬ ∃ m : E → ZMod 3, (∀ e, m e ≠ 0) ∧ (∀ e, b A e ≠ 0 → m e = g e) ∧
          ∀ v ∈ A, b {v} ⬝ᵥ m = 0 := by
        rintro ⟨m,nm,em,bm⟩
        exact bad ⟨m,nm,fun e he => (em e he).trans (eg e he),bm⟩
      exact ⟨g,gi,ng,eg,bg,blocked_cut A b add opp hx hy xy xi yi g gi ng bg stuck,
        blocked_cut A b add opp hy hx xy.symm yi xi g gi ng bg stuck⟩
    apply bad
    rcases (show (cut b A).card = 4 ∨ (cut b A).card = 5 by omega) with hb | hb
    · exact h4 V E A b add opp hb regular simple robust f nz bal holes
    · exact h5 V E A b add opp hb regular simple robust f nz bal holes
  push Not at regular
  obtain ⟨x,hx,hdeg⟩ := regular
  have xs : ({x} : Finset V) ⊆ A := singleton_subset_iff.mpr hx
  have dx := lower _ xs (singleton_nonempty x)
  -- At least three of the edges at x are internal. In particular two
  -- can be paired while leaving an internal edge for suppression.
  let U := cut b {x} \ cut b A
  let T := A \ {x}
  have ts : T ⊆ A := sdiff_subset
  have xt : x ∉ T := by simp [T]
  have td : Disjoint ({x} : Finset V) T := disjoint_sdiff_self_left.symm
  have ta : b A = b {x} + b T := by
    have := add _ xs _ ts td
    rwa [union_sdiff_of_subset xs] at this
  have tcard : T.card + 1 = A.card := by
    simpa [T] using card_sdiff_add_card_eq_card xs
  have tl := lower T ts (card_pos.mp (by omega))
  have inter : U ⊆ cut b T := by
    intro i hi
    obtain ⟨hi,ha⟩ := mem_sdiff.mp hi
    have hz : b A i = 0 := not_ne_iff.mp (mt (mem _ _ _).mpr ha)
    rw [ta,Pi.add_apply] at hz
    apply (mem _ _ _).mpr
    intro h
    rw [h,add_zero] at hz
    exact (mem _ _ _).mp hi hz
  have tc : cut b T ⊆ (cut b A \ cut b {x}) ∪ U := by
    intro i hi
    have hn := (mem _ _ _).mp hi
    by_cases h : i ∈ cut b {x}
    · apply mem_union_right
      refine mem_sdiff.mpr ⟨h,?_⟩
      rw [mem,ta,Pi.add_apply,opp _ xs _ ts td i ((mem _ _ _).mp h) hn]
      simp
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨?_,h⟩
      rw [mem,ta,Pi.add_apply,not_ne_iff.mp (mt (mem _ _ _).mpr h),zero_add]
      exact hn
  have count : (cut b T).card + (cut b {x}).card ≤ (cut b A).card + 2 * U.card := by
    have h := (card_le_card tc).trans (card_union_le _ _)
    have h1 := card_sdiff_add_card_inter (cut b A) (cut b {x})
    rw [inter_comm] at h1
    have h2 : U.card + (cut b {x} ∩ cut b A).card = (cut b {x}).card :=
      card_sdiff_add_card_inter _ _
    omega
  have t2 : 1 < T.card := by
    by_contra ht
    obtain ⟨y,hy⟩ := card_eq_one.mp (show T.card = 1 by omega)
    have hxy : x ≠ y := by rintro rfl; apply xt; simp [hy]
    have hsub : U ⊆ cut b {x} ∩ cut b {y} := by
      rw [← hy]
      exact subset_inter sdiff_subset inter
    have h := (card_le_card hsub).trans (simple x hx y (ts (by simp [hy])) hxy)
    omega
  have t6 := robust T ⟨ts,fun h => xt (h hx)⟩ t2
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp (show 2 < U.card by omega)
  have get (e : E) (he : e ∈ U) : b {x} e ≠ 0 ∧ b A e = 0 := by
    simpa [U, cut] using he
  obtain ⟨xi,ai⟩ := get i hi
  obtain ⟨xj,aj⟩ := get j hj
  -- An internal column is supported on exactly two vertices. Identify
  -- its second endpoint and hence its signed entry on every cut.
  have rows (S : Finset V) (hs : S ⊆ A) (e : E) :
      b S e = ∑ z ∈ S, b {z} e := by
    induction S using Finset.induction_on with
    | empty =>
      have h := congrFun (add ∅ hs ∅ hs (by simp)) e
      simp only [union_idempotent,Pi.add_apply] at h
      rw [sum_empty]
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    | @insert z S hz ih =>
      have hsub := (insert_subset_iff.mp hs).2
      have h := congrFun (add {z} (singleton_subset_iff.mpr (hs (mem_insert_self _ _)))
        S hsub (disjoint_singleton_left.mpr hz)) e
      rw [singleton_union,Pi.add_apply] at h
      rw [h,ih hsub,sum_insert hz]
  have endpoint (e : E) (he : e ∈ U) :
      ∃ y ∈ A, x ≠ y ∧ b {y} e ≠ 0 ∧
        ∀ S ⊆ A, b S e = (if x ∈ S then b {x} e else 0) -
          (if y ∈ S then b {x} e else 0) := by
    have hn := (mem _ _ _).mp (inter he)
    rw [rows _ ts] at hn
    obtain ⟨y,hy,ye⟩ := exists_ne_zero_of_sum_ne_zero hn
    have ya := ts hy
    have xy : x ≠ y := by rintro rfl; contradiction
    have col := (shared_column A b add opp hx ya xy (get e he).1 ye).2
    refine ⟨y,ya,xy,ye,fun S hs => ?_⟩
    rw [rows _ hs]
    calc
      _ = ∑ z ∈ S, ((if z = x then b {x} e else 0) -
          (if z = y then b {x} e else 0)) := sum_congr rfl fun z hz => col z (hs hz)
      _ = _ := by rw [sum_sub_distrib]; simp
  obtain ⟨y,hy,hxy,yi,bi⟩ := endpoint i hi
  obtain ⟨z,hz,hxz,zj,bj⟩ := endpoint j hj
  obtain ⟨w,hw,hxw,wk,_⟩ := endpoint k hk
  let u := -b {x} i / b {x} j
  have un : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr xi) xj
  have ux : u * b {x} j = -b {x} i := div_mul_cancel₀ _ xj
  -- Pair i and j at x. Retain i as the new edge and zero out column j.
  let c := fun S : Finset V => fun e =>
    if e = i then b S i + u * b S j else if e = j then 0 else b S e
  have ca : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → c (S ∪ T) = c S + c T := by
    intro S hs R hr hd
    ext e
    simp only [c,add S hs R hr hd,Pi.add_apply]
    split_ifs <;> ring
  have ci (S : Finset V) (hs : S ⊆ A) :
      c S i = (if z ∈ S then b {x} i else 0) - (if y ∈ S then b {x} i else 0) := by
    simp only [c,if_true]
    rw [bi S hs,bj S hs,mul_sub,mul_ite,mul_ite,ux,mul_zero]
    split_ifs <;> ring
  have co : ∀ S ⊆ A, ∀ R ⊆ A, Disjoint S R → ∀ e, c S e ≠ 0 → c R e ≠ 0 →
      c S e + c R e = 0 := by
    intro S hs R hr hd e
    by_cases h : e = i
    · subst e
      rw [ci S hs,ci R hr]
      have h1 : y ∈ S → y ∉ R := fun h => disjoint_left.mp hd h
      have h2 : z ∈ S → z ∉ R := fun h => disjoint_left.mp hd h
      split_ifs <;> simp
      all_goals
        exfalso
        first
        | exact h1 (by assumption) (by assumption)
        | exact h2 (by assumption) (by assumption)
    by_cases h' : e = j
    · subst e
      simp [c,hij.symm]
    · simpa only [c,if_neg h,if_neg h'] using opp S hs R hr hd e
  have cb : c A = b A := by
    ext e
    by_cases h : e = j
    · subst e
      simp [c,hij.symm,aj]
    · by_cases hi : e = i
      · subst e
        simp [c,aj]
      · simp [c,hi,h]
  have same (S : Finset V) (e : E) (ei : e ≠ i) (ej : e ≠ j) : c S e = b S e := by
    simp [c,ei,ej]
  have cl : live A c ⊂ live A b := by
    have jn : j ∉ live A c := by simp [live,c,hij.symm]
    have jm : j ∈ live A b := mem_filter.mpr ⟨mem_univ _,{x},xs,xj⟩
    refine ⟨?_,fun h => jn (h jm)⟩
    intro e he
    by_cases ei : e = i
    · subst e
      exact mem_filter.mpr ⟨mem_univ _,{x},xs,xi⟩
    have ej : e ≠ j := by rintro rfl; contradiction
    obtain ⟨S,hs,h⟩ := (mem_filter.mp he).2
    rw [same _ _ ei ej] at h
    exact mem_filter.mpr ⟨mem_univ _,S,hs,h⟩
  have xc : cut c {x} = cut b {x} \ {i,j} := by
    ext e
    by_cases ei : e = i
    · subst e
      simp [cut,c,ux]
    by_cases ej : e = j
    · subst e
      simp [cut,c,hij.symm]
    · simp [cut,c,ei,ej]
  have xcdeg : (cut c {x}).card + 2 = (cut b {x}).card := by
    have sub : ({i,j} : Finset E) ⊆ cut b {x} :=
      insert_subset ((mem _ _ _).mpr xi) (singleton_subset_iff.mpr ((mem _ _ _).mpr xj))
    rw [xc]
    simpa [hij] using card_sdiff_add_card_eq_card sub
  have safe : ∀ S ⊆ A, S.Nonempty → S ≠ {x} → 4 ≤ (cut c S).card := by
    intro S hs hn hne
    by_cases h : S = A
    · subst S
      unfold cut
      rw [cb]
      exact low
    by_cases large : 1 < S.card
    · have h6 := robust S ⟨hs,fun hback => h (Subset.antisymm hs hback)⟩ large
      have sub : cut b S \ {i,j} ⊆ cut c S := by
        intro e he
        obtain ⟨hm,he⟩ := mem_sdiff.mp he
        simp only [mem_insert,mem_singleton,not_or] at he
        rwa [mem,same S _ he.1 he.2,← mem b S e]
      have hle := card_le_card sub
      have hsum : (cut b S).card ≤ (cut b S \ {i,j}).card + 2 := by
        simpa [hij] using card_le_card_sdiff_add_card (s := cut b S) (t := ({i,j} : Finset E))
      omega
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 from
      le_antisymm (le_of_not_gt large) (card_pos.mpr hn))
    have hv := singleton_subset_iff.mp hs
    have vx : x ≠ v := by rintro rfl; contradiction
    have old := lower _ hs hn
    by_cases vj : b {v} j = 0
    · refine old.trans (card_le_card ?_)
      intro e he
      have h := (mem _ _ _).mp he
      apply (mem _ _ _).mpr
      by_cases ei : e = i
      · subst e
        simpa [c,vj] using h
      by_cases ej : e = j
      · subst e
        contradiction
      rwa [same _ _ ei ej]
    have vi : b {v} i = 0 := by
      by_contra hv'
      have htwo : 1 < (cut b {x} ∩ cut b {v}).card :=
        one_lt_card.mpr ⟨i,mem_inter.mpr ⟨(mem _ _ _).mpr xi,(mem _ _ _).mpr hv'⟩,
          j,mem_inter.mpr ⟨(mem _ _ _).mpr xj,(mem _ _ _).mpr vj⟩,hij⟩
      exact (simple x hx v hv vx).not_gt htwo
    have mi : i ∈ cut c {v} := (mem _ _ _).mpr (by simpa [c,vi] using mul_ne_zero un vj)
    have mj : j ∈ cut b {v} := (mem _ _ _).mpr vj
    have sub : (cut b {v}).erase j ⊆ (cut c {v}).erase i := by
      intro e he
      obtain ⟨ej,hm⟩ := mem_erase.mp he
      have ei : e ≠ i := by rintro rfl; exact (mem _ _ _).mp hm vi
      exact mem_erase.mpr ⟨ei,(mem _ _ _).mpr (by rw [same _ _ ei ej]; exact (mem _ _ _).mp hm)⟩
    have hle := card_le_card sub
    rw [card_erase_of_mem mj,card_erase_of_mem mi] at hle
    omega
  have solved : ∃ g : E → ZMod 3, (∀ e, g e ≠ 0) ∧ (∀ e, b A e ≠ 0 → g e = f e) ∧
        ∀ v ∈ A, c {v} ⬝ᵥ g = 0 := by
    by_cases small : (cut b {x}).card = 4
    · -- Suppress the remaining degree-two vertex by contraction.
      apply undo c ca co cl.1 cb x w hx hw hxw safe
      intro g ng
      have ck : k ∈ cut c {x} ∩ cut c {w} := by
        rw [mem_inter,mem,mem,same _ _ hik.symm hjk.symm,same _ _ hik.symm hjk.symm]
        exact ⟨(get k hk).1,wk⟩
      obtain ⟨l,nl,zl,el⟩ := balance_degree_two (c {x}) g k
        ((mem _ _ _).mp (mem_inter.mp ck).1) (show (cut c {x}).card = 2 by omega) ng
      exact ⟨l,nl,zl,fun e he => el e (by rintro rfl; contradiction)⟩
    · have lt : size A c < n := by
        rw [← heq]
        exact Nat.add_lt_add_left (card_lt_card cl) _
      have clo : ∀ S ⊆ A, S.Nonempty → 4 ≤ (cut c S).card := by
        intro S hs hn
        by_cases h : S = {x}
        · rw [h]
          omega
        · exact safe S hs hn h
      obtain ⟨g,ng,eg,bg⟩ := ih _ lt A c ca co (by rw [cb]; exact upper) clo f nz
        (by rw [cb]; exact bal) rfl
      rw [cb] at eg
      exact ⟨g,ng,eg,bg⟩
  -- Lift the paired edge back to its two original columns.
  obtain ⟨g,ng,eg,bg⟩ := solved
  let l := fun e => if e = j then u * g i else g e
  refine ⟨l,?_,?_,?_⟩
  · intro e
    unfold l
    split
    · exact mul_ne_zero un (ng i)
    · exact ng e
  · intro e he
    have ej : e ≠ j := by rintro rfl; contradiction
    exact (if_neg ej).trans (eg _ he)
  · intro v hv
    refine Eq.trans ?_ (bg v hv)
    unfold dotProduct
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),
        ← add_sum_erase univ (fun e => c {v} e * g e) (mem_univ i),
        ← add_sum_erase (univ.erase i) (fun e => c {v} e * g e) (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),
        ← add_assoc,← add_assoc]
    congr 1
    · simp [c,l,hij,hij.symm]
      ring
    · apply sum_congr rfl
      intro e he
      obtain ⟨ej,hm⟩ := mem_erase.mp he
      rw [same _ _ (mem_erase.mp hm).1 ej]
      simp [l,ej]

end

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2_H2_R1.H2 := by
  intro h4 h5 V E _ _ _ t h connected notsix
  classical
  unfold EdgeConnected at notsix
  push Not at notsix
  obtain ⟨D,hd,u,v,hv⟩ := notsix
  let R := univ.filter fun z => Relation.ReflTransGen (AdjAvoiding t h D) u z
  have ur : u ∈ R := mem_filter.mpr ⟨mem_univ _,.refl⟩
  have vr : v ∉ R := fun h => hv (mem_filter.mp h).2
  have small : (univ.filter fun e => ¬ (t e ∈ R ↔ h e ∈ R)) ⊆ D := by
    intro e he
    by_contra hn
    apply (mem_filter.mp he).2
    constructor
    · intro a
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.tail ⟨e,hn,Or.inl ⟨rfl,rfl⟩⟩⟩
    · intro a
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.tail ⟨e,hn,Or.inr ⟨rfl,rfl⟩⟩⟩
  let b := fun (S : Finset V) (e : E) =>
    (if h e ∈ S then (1 : ZMod 3) else 0) - (if t e ∈ S then 1 else 0)
  have cut_eq (S : Finset V) : (univ.filter fun e => b S e ≠ 0) =
      (univ.filter fun e => ¬ (t e ∈ S ↔ h e ∈ S)) := by
    ext e
    by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [b,ht,hh]
  have add (S T : Finset V) (d : Disjoint S T) : b (S ∪ T) = b S + b T := by
    ext e
    have ind (z : V) : (if z ∈ S ∪ T then (1 : ZMod 3) else 0) =
        (if z ∈ S then 1 else 0) + (if z ∈ T then 1 else 0) := by
      by_cases hs : z ∈ S
      · simp [hs,disjoint_left.mp d hs]
      · simp [hs]
    simp only [b,Pi.add_apply,ind]
    ring
  have opp (S T : Finset V) (d : Disjoint S T) (e : E)
      (hs : b S e ≠ 0) (ht : b T e ≠ 0) : b S e + b T e = 0 := by
    change (b S + b T) e = 0
    rw [← add S T d]
    have hn (U : Finset V) (hU : b U e ≠ 0) : t e ∈ U ∨ h e ∈ U := by
      by_contra! hne
      exact hU (by simp [b,hne.1,hne.2])
    rcases hn S hs with s | s <;> rcases hn T ht with r | r
    · exact (disjoint_left.mp d s r).elim
    · simp [b,s,r]
    · simp [b,s,r]
    · exact (disjoint_left.mp d s r).elim
  have lo (A : Finset V) (ha : A ≠ univ) (S : Finset V) (hs : S ⊆ A) (hn : S.Nonempty) :
      4 ≤ (univ.filter fun e => b S e ≠ 0).card := by
    rw [cut_eq]
    exact cut_lower t h connected S hn (by
      rintro rfl
      exact ha (Subset.antisymm (subset_univ _) hs))
  have rp : R ≠ univ := by intro hh; exact vr (hh.symm ▸ mem_univ v)
  have bg := lo R rp R Subset.rfl ⟨u,ur⟩
  have sm : (univ.filter fun e => b R e ≠ 0).card ≤ 5 := by
    rw [cut_eq]
    exact (card_le_card small).trans (by omega)
  -- Start with any balanced boundary assignment, extend on R, then
  -- solve on its complement with the same crossing values.
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 4) bg)
  obtain ⟨f,nf,bf,_⟩ := prescribe_two (b R) (fun _ => 1) i j hij
    (mem_filter.mp hi).2 (mem_filter.mp hj).2 (fun _ => one_ne_zero)
  obtain ⟨g,ng,eg,zg⟩ := extension h4 h5 R b (fun S _ T _ => add S T) (fun S _ T _ => opp S T)
    sm (lo R rp) f nf bf
  have gr := (dot_agree _ _ _ eg).trans bf
  let T := univ \ R
  have tp : T ≠ univ := by
    intro ht
    have hut : u ∈ T := ht.symm ▸ mem_univ u
    exact (mem_sdiff.mp hut).2 ur
  have neg : b T = -b R := by
    ext e
    by_cases hh : h e ∈ R <;> by_cases ht : t e ∈ R <;> simp [b,T,hh,ht]
  have ts : (univ.filter fun e => b T e ≠ 0).card ≤ 5 := by simpa [neg] using sm
  obtain ⟨k,nk,ek,zk⟩ := extension h4 h5 T b (fun S _ U _ => add S U) (fun S _ U _ => opp S U)
    ts (lo T tp) g ng (by rw [neg,neg_dotProduct,gr,neg_zero])
  obtain ⟨l,nl,_,zl⟩ := patch_shore univ b (fun S _ U _ => add S U) (fun S _ U _ => opp S U)
    (subset_univ T) g k ng nk ek (fun x hx hn => zg x (by simpa [T] using hn)) zk
  refine ⟨l,nl,fun x => ?_⟩
  have hx := zl x (mem_univ x)
  apply sub_eq_zero.mp
  simpa only [dotProduct,b,mem_singleton,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
    sum_filter] using hx

end OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R2
