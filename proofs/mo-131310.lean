import OMAStatements.S_mo_131310

open Filter Finset SimpleGraph Real
open scoped Classical Topology BigOperators

namespace OMA.Cut
open OMA.S_mo_131310

section FiniteProbability
variable {ι : Type*} [Fintype ι]

lemma weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (D : Finset ι) :
    0 ≤ BondTransfer.weight p D := by
  unfold BondTransfer.weight
  exact prod_nonneg fun i _ => by split_ifs <;> linarith

lemma expectation (f g : ι → ℝ) :
    (∑ D : Finset ι, ∏ i : ι, if i ∈ D then f i else g i) = ∏ i : ι, (f i + g i) := by
  rw [Finset.prod_add]
  simp only [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro D _
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff]

noncomputable def mask {α : Type*} (A : Finset α) (a : ℝ) (i : α) : ℝ := if i ∈ A then a else 1
noncomputable def hits {α : Type*} (A D : Finset α) : ℕ := (D ∩ A).card

lemma prod_mask {α : Type*} (A D : Finset α) (a : ℝ) :
    (∏ i ∈ D, mask A a i) = a^hits A D := by
  simp [mask, Finset.prod_ite_mem, hits]

lemma moment (p : ℝ) (w : ι → ℝ) :
    (∑ D : Finset ι, BondTransfer.weight p D * (∏ i ∈ D, w i)) =
      ∏ i : ι, (p * w i + (1-p)) := by
  rw [← expectation]
  apply sum_congr rfl
  intro D _
  unfold BondTransfer.weight
  have h : (∏ i : ι, mask D (w i) i) = ∏ i ∈ D, w i := by simp [mask, Finset.prod_ite_mem]
  rw [← h, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ D <;> simp [mask, hi]

lemma total (p : ℝ) : BondTransfer.prob p (fun _ : Finset ι => True) = 1 := by
  have hm := moment (ι := ι) p (fun _ => 1)
  simpa [BondTransfer.prob] using hm

lemma prob_le {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (P : Finset ι → Prop) :
    BondTransfer.prob p P ≤ 1 := by
  rw [← total (ι := ι) p]
  unfold BondTransfer.prob
  apply sum_le_sum
  intro D _
  by_cases h : P D <;> simp [h, weight_nonneg hp hq D]

lemma prob_compl (p : ℝ) (P : Finset ι → Prop) :
    1 - BondTransfer.prob p P = BondTransfer.prob p (fun D => ¬ P D) := by
  rw [sub_eq_iff_eq_add, ← total (ι := ι) p]
  unfold BondTransfer.prob
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro D _
  by_cases h : P D <;> simp [h]

lemma union_bound {α : Type*} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (P : Finset ι → Prop)
    (I : Finset α) (Q : α → Finset ι → Prop) (h : ∀ D, P D → ∃ i ∈ I, Q i D) :
    BondTransfer.prob p P ≤ ∑ i ∈ I, BondTransfer.prob p (Q i) := by
  unfold BondTransfer.prob
  rw [sum_comm]
  apply sum_le_sum
  intro D _
  by_cases hD : P D
  · obtain ⟨i, hi, hq'⟩ := h D hD
    simpa [hD, hq'] using (single_le_sum (f := fun j => if Q j D then BondTransfer.weight p D else 0)
      (fun j _ => by split_ifs; exacts [weight_nonneg hp hq D, le_rfl]) hi)
  · simpa [hD] using (sum_nonneg (s := I) (f := fun j => if Q j D then BondTransfer.weight p D else 0)
      (fun j _ => by split_ifs; exacts [weight_nonneg hp hq D, le_rfl]))

lemma prob_or_le {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (P Q R : Finset ι → Prop)
    (h : ∀ D, P D → Q D ∨ R D) :
    BondTransfer.prob p P ≤ BondTransfer.prob p Q + BondTransfer.prob p R := by
  unfold BondTransfer.prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro D _
  have hw := weight_nonneg hp hq D
  by_cases hd : P D
  · rcases h D hd with h' | h' <;> by_cases hQ : Q D <;> by_cases hR : R D <;> simp_all
  · by_cases hQ : Q D <;> by_cases hR : R D <;> simp [hd,hQ,hR,hw]

lemma mgf {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (P : Finset ι → Prop) (b : ℝ) (hb : 0 < b)
    (h : ∀ D, P D → b ≤ ∏ i ∈ D, w i) :
    BondTransfer.prob p P ≤ rexp (∑ i, p*(w i-1)) / b := by
  apply (le_div_iff₀ hb).2
  calc
    _ ≤ ∑ D : Finset ι, BondTransfer.weight p D * (∏ i ∈ D, w i) := by
      unfold BondTransfer.prob
      rw [sum_mul]
      apply sum_le_sum
      intro D _
      have hpos := weight_nonneg hp hq D
      by_cases hd : P D
      · rw [if_pos hd]
        exact mul_le_mul_of_nonneg_left (h D hd) hpos
      · rw [if_neg hd, zero_mul]
        exact mul_nonneg hpos (prod_nonneg fun i _ => hw i)
    _ = _ := moment p w
    _ ≤ ∏ i : ι, rexp (p*(w i-1)) := by
      apply Finset.prod_le_prod
      · intro i _
        exact add_nonneg (mul_nonneg hp (hw i)) (sub_nonneg.mpr hq)
      · intro i _
        linarith [Real.add_one_le_exp (p*(w i-1))]
    _ = _ := (Real.exp_sum _ _).symm

lemma three_mgf {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (A B C : Finset ι) (k : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (P : Finset ι → Prop)
    (h : ∀ D, P D → hits A D < hits B D ∧ k ≤ hits C D) :
    BondTransfer.prob p P ≤ rexp (p * (-(A.card:ℝ)/2 + B.card + 2*x*C.card)) / (1+x)^k := by
  let w i := mask A (1/2) i * mask B 2 i * mask C (1+x) i
  have hw (i : ι) : 0 ≤ w i := by dsimp [w, mask]; split_ifs <;> positivity
  have hm := mgf hp hq w hw P ((1+x)^k) (by positivity) (by
    intro D hD
    obtain ⟨hAB, hC⟩ := h D hD
    simp only [w, Finset.prod_mul_distrib, prod_mask]
    have hpw : 1 ≤ (1/2:ℝ)^hits A D * 2^hits B D := by
      rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (show 0 < (2:ℝ)^hits A D by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hAB.le
    calc
      _ ≤ (1+x)^hits C D := pow_le_pow_right₀ (by linarith) hC
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hpw)
  refine hm.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
  calc
    _ ≤ ∑ i : ι, p * ((if i ∈ A then -(1/2:ℝ) else 0) + (if i ∈ B then 1 else 0) + (if i ∈ C then 2*x else 0)) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ hp
      dsimp [w, mask]
      split_ifs <;> linarith
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      ring

lemma tail {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (A : Finset ι) (P : Finset ι → Prop) (d z : ℝ)
    (h : ∀ D, P D → z ≤ d * hits A D) :
    BondTransfer.prob p P ≤ rexp ((A.card : ℝ)*p*(rexp d-1)-z) := by
  rw [Real.exp_sub]
  apply (mgf hp hq (mask A (rexp d)) (by intro i; unfold mask; split_ifs <;> positivity) P (rexp z) (Real.exp_pos _) (by
    intro D hD
    rw [prod_mask, ← Real.exp_nat_mul, Real.exp_le_exp]
    simpa [mul_comm] using h D hD)).trans
  gcongr
  apply le_of_eq
  rw [← Finset.mul_sum]
  have hh (i : ι) : mask A (rexp d) i-1 = if i ∈ A then rexp d-1 else 0 := by unfold mask; split_ifs <;> simp
  simp only [hh, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

lemma dev_bound {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (A : Finset ι) (n : ℕ)
    (ha : A.card + 1 = n) (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) (hen : 1 ≤ (n:ℝ)*(ε/4)) :
    BondTransfer.prob p (fun D => ¬ |(hits A D : ℝ) - (n:ℝ)*p| < ε*((n:ℝ)*p)) ≤
      2 * rexp (-(ε^2/8)*((n:ℝ)*p)) := by
  let d := ε / 4
  let l := (n:ℝ)*p
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := by dsimp [d]; linarith
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have ha' : (A.card : ℝ)+1 = n := by exact_mod_cast ha
  have hsmall : p ≤ d*l := by
    dsimp [l,d]
    nlinarith only [mul_le_mul_of_nonneg_right hen hp]
  have hbig : (A.card : ℝ)*p ≤ l := by dsimp [l]; nlinarith
  have hupper : rexp d - 1 ≤ d+d^2 := by
    have h := Real.exp_le_two_add_div_two_sub hd.le (by linarith)
    have hb : (2+d)/(2-d) ≤ 1+d+d^2 := by
      apply (div_le_iff₀ (show 0 < 2-d by linarith)).2
      nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 1-d by linarith)]
    linarith [h.trans hb]
  have hlower : rexp (-d) - 1 ≤ -d+d^2 := by
    rw [Real.exp_neg]
    have hid : (rexp d)⁻¹ ≤ (1+d)⁻¹ := inv_anti₀ (by positivity : 0 < 1+d) (by linarith [Real.add_one_le_exp d])
    have hh : (1+d)⁻¹ ≤ 1-d+d^2 := by
      rw [← one_div]
      apply (div_le_iff₀ (show 0 < 1+d by positivity)).2
      nlinarith [pow_nonneg hd.le 3]
    linarith [hid.trans hh]
  let P (D : Finset ι) := (1+ε)*l ≤ (hits A D : ℝ)
  let Q (D : Finset ι) := (hits A D : ℝ) ≤ (1-ε)*l
  have hP := tail hp hq A P d (d*((1+ε)*l)) (fun D hD => mul_le_mul_of_nonneg_left hD hd.le)
  have hQ := tail hp hq A Q (-d) (-d*((1-ε)*l)) (fun D hD => mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr hd.le))
  have hbP : BondTransfer.prob p P ≤ rexp (-(ε^2/8)*l) := by
    apply hP.trans
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hupper (show 0 ≤ (A.card : ℝ)*p by positivity)
    have h2 := mul_le_mul_of_nonneg_right hbig (show 0 ≤ d+d^2 by positivity)
    have h3 := h1.trans h2
    have h4 : 0 ≤ ε^2*l := by positivity
    dsimp [d] at h3 ⊢
    linarith only [h3,h4]
  have hbQ : BondTransfer.prob p Q ≤ rexp (-(ε^2/8)*l) := by
    apply hQ.trans
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hlower (show 0 ≤ (A.card : ℝ)*p by positivity)
    have h2 := mul_le_mul_of_nonneg_right hbig (sq_nonneg d)
    have h3 := mul_le_mul_of_nonneg_left hsmall hd.le
    have h4 : (A.card : ℝ)*p = l-p := by dsimp [l]; nlinarith
    rw [h4] at h1 h2 ⊢
    dsimp [d] at h1 h2 h3 ⊢
    linarith only [h1,h2,h3]
  refine (prob_or_le hp hq _ P Q ?_).trans ?_
  · intro D hD
    change ¬ |(hits A D : ℝ)-l| < ε*l at hD
    rw [abs_lt, not_and_or] at hD
    change (1+ε)*l ≤ (hits A D : ℝ) ∨ (hits A D : ℝ) ≤ (1-ε)*l
    rcases hD with hD | hD
    · right; linarith
    · left; linarith
  · linarith [add_le_add hbP hbQ]
end FiniteProbability

section Graph
variable {V : Type*} [Fintype V]

noncomputable def links (S T : Set V) : Finset (Sym2 V) :=
  ((⊤ : SimpleGraph V).between S T).edgeSet.toFinite.toFinset

lemma mem_links (S T : Set V) (a b : V) :
    s(a,b) ∈ links S T ↔ a ≠ b ∧ (a ∈ S ∧ b ∈ T ∨ a ∈ T ∧ b ∈ S) := by
  simp [links, SimpleGraph.between_adj]

lemma links_comm (S T : Set V) : links S T = links T S := by
  simp [links, SimpleGraph.between_comm (s := S) (t := T)]

lemma links_card (S T : Set V) (hd : Disjoint S T) :
    (links S T).card = S.ncard * T.ncard := by
  let P := S.toFinite.toFinset ×ˢ T.toFinite.toFinset
  have hi : Set.InjOn (fun ab : V × V => s(ab.1, ab.2)) (↑P : Set (V × V)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    simp [P] at hab hcd
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (Set.disjoint_left.mp hd hab.1 hcd.2).elim
  have hEq : links S T = P.image (fun ab : V × V => s(ab.1,ab.2)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [mem_links, Finset.mem_image]
      constructor
      · rintro ⟨_, h | h⟩
        · exact ⟨(a,b), by simpa [P] using h, rfl⟩
        · exact ⟨(b,a), by simpa [P, and_comm] using h, Sym2.eq_swap⟩
      · rintro ⟨⟨x,y⟩, hxy, he⟩
        simp [P] at hxy
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨fun h => Set.disjoint_left.mp hd hxy.1 (by simpa only [show x = y from h] using hxy.2), Or.inl hxy⟩
        · exact ⟨fun h => Set.disjoint_left.mp hd hxy.1 (by simpa only [show y = x from h] using hxy.2), Or.inr hxy.symm⟩
  rw [hEq, Finset.card_image_of_injOn hi, Finset.card_product]
  rw [Set.ncard_eq_toFinset_card S S.toFinite, Set.ncard_eq_toFinset_card T T.toFinite]

lemma links_card_le (S T : Set V) : (links S T).card ≤ S.ncard * T.ncard := by
  let P := S.toFinite.toFinset ×ˢ T.toFinite.toFinset
  calc
    _ ≤ (P.image (fun ab : V × V => s(ab.1,ab.2))).card := by
      apply card_le_card
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        rcases ((mem_links S T a b).mp he).2 with h | h
        · exact mem_image.mpr ⟨(a,b), by simpa [P] using h, rfl⟩
        · exact mem_image.mpr ⟨(b,a), by simpa [P, and_comm] using h, Sym2.eq_swap⟩
    _ ≤ P.card := card_image_le
    _ = _ := by rw [Finset.card_product, Set.ncard_eq_toFinset_card S S.toFinite, Set.ncard_eq_toFinset_card T T.toFinite]

lemma card_compl (A : Set V) : A.ncard + Aᶜ.ncard = Fintype.card V := by
  have h : Disjoint A Aᶜ := by rw [Set.disjoint_left]; exact fun _ ha hc => hc ha
  rw [← Set.ncard_union_eq h, Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]

lemma hits_split (A B C : Set V) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (D : Finset (Sym2 V)) :
    hits (links (A ∪ B) C) D = hits (links A C) D + hits (links B C) D := by
  letI : DecidableEq (Sym2 V) := Classical.decEq _
  have h : links (A ∪ B) C = links A C ∪ links B C := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => simp only [mem_links, Finset.mem_union, Set.mem_union]; tauto
  have hd : Disjoint (links A C) (links B C) := by
    rw [Finset.disjoint_left]
    intro e he hf
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ha := ((mem_links A C a b).mp he).2
      have hb := ((mem_links B C a b).mp hf).2
      have h1 := Set.disjoint_left.mp hAB
      have h2 := Set.disjoint_left.mp hAC
      have h3 := Set.disjoint_left.mp hBC
      grind
  simp only [h, hits, inter_union_distrib_left]
  exact card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)
end Graph

lemma star_degree {n : ℕ} (D : Finset (Sym2 (Fin n))) (u : Fin n) :
    hits (links {u} Set.univ) D = (TerminalModel.graph D).degree u := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  unfold hits
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [SimpleGraph.mem_incidenceFinset]
    simp only [Finset.mem_inter, mem_links, Set.mem_singleton_iff, Set.mem_univ, and_true,
      true_and, SimpleGraph.incidenceSet, Set.mem_ofPred_eq,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff, TerminalModel.graph, SimpleGraph.fromEdgeSet_adj,
      Finset.mem_coe]
    tauto

lemma star_card {n : ℕ} (u : Fin n) : (links {u} Set.univ).card + 1 = n := by
  have h : links {u} Set.univ = links {u} ({u} : Set (Fin n))ᶜ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => simp only [mem_links, Set.mem_singleton_iff, Set.mem_univ, Set.mem_compl_iff]; grind
  have h' := card_compl ({u} : Set (Fin n))
  rw [h, links_card _ _ (by simp)]
  simp only [Set.ncard_singleton, one_mul]
  simp only [Set.ncard_singleton, Fintype.card_fin] at h'
  omega

lemma smaller {n : ℕ} (D : Finset (Sym2 (Fin n))) (S : Set (Fin n)) (u : Fin n) (hu : u ∈ S)
    (h : hits (links S Sᶜ) D < (TerminalModel.graph D).degree u) :
    hits (links (S \ {u}) Sᶜ) D < hits (links (S \ {u}) {u}) D := by
  let T := S \ {u}
  have hA : links {u} Set.univ = links (T ∪ Sᶜ) {u} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [mem_links, T, Set.mem_singleton_iff, Set.mem_univ, Set.mem_union, Set.mem_sdiff,
        Set.mem_compl_iff, and_true, true_and]
      grind
  have hB : ({u} : Set (Fin n)) ∪ T = S := by ext x; simp [T]; grind
  have hd1 : Disjoint T Sᶜ := by rw [Set.disjoint_left]; simp [T]; grind
  have hd2 : Disjoint T {u} := by rw [Set.disjoint_left]; simp [T]
  have hd3 : Disjoint ({u} : Set (Fin n)) Sᶜ := by rw [Set.disjoint_left]; simp [hu]
  have hsplit := hits_split {u} T Sᶜ hd2.symm hd3 hd1 D
  rw [hB] at hsplit
  rw [← star_degree, hA, hits_split T Sᶜ {u} hd1 hd2 hd3.symm, links_comm Sᶜ {u}, hsplit] at h
  change hits (links T Sᶜ) D < hits (links T {u}) D
  omega

lemma component_cut {n : ℕ} (D F : Finset (Sym2 (Fin n))) (u : Fin n) :
    let H := (TerminalModel.graph D).deleteEdges (↑F : Set _)
    let S := (H.connectedComponentMk u).supp
    hits (links S Sᶜ) D ≤ F.card := by
  letI : DecidableEq (Sym2 (Fin n)) := Classical.decEq _
  dsimp only
  let H := (TerminalModel.graph D).deleteEdges (↑F : Set _)
  let S := (H.connectedComponentMk u).supp
  change hits (links S Sᶜ) D ≤ F.card
  apply card_le_card
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨hd, he⟩ := mem_inter.mp he
    obtain ⟨hab, hab'⟩ := (mem_links S Sᶜ a b).mp he
    by_contra hf
    have hh : H.Adj a b := by
      rw [show H = (TerminalModel.graph D).deleteEdges (↑F : Set _) from rfl, SimpleGraph.deleteEdges_adj]
      exact ⟨⟨hd, hab⟩, hf⟩
    rcases hab' with h | h
    · have ha : H.Reachable a u := by simpa [S, ConnectedComponent.mem_supp_iff] using h.1
      exact h.2 (by simpa [S, ConnectedComponent.mem_supp_iff] using hh.reachable.symm.trans ha)
    · have hb : H.Reachable b u := by simpa [S, ConnectedComponent.mem_supp_iff] using h.2
      exact h.1 (by simpa [S, ConnectedComponent.mem_supp_iff] using hh.reachable.trans hb)

lemma small_component {n : ℕ} (G : SimpleGraph (Fin n)) (s t : Fin n) (h : ¬ G.Reachable s t) :
    2 * (G.connectedComponentMk s).supp.ncard ≤ n ∨ 2 * (G.connectedComponentMk t).supp.ncard ≤ n := by
  let S := (G.connectedComponentMk s).supp
  let T := (G.connectedComponentMk t).supp
  change 2*S.ncard ≤ n ∨ 2*T.ncard ≤ n
  have hsub : T ⊆ Sᶜ := by
    intro x hx hx'
    apply h
    have hs : G.connectedComponentMk s = G.connectedComponentMk x := by simpa [S, ConnectedComponent.mem_supp_iff, eq_comm] using hx'
    have ht : G.connectedComponentMk t = G.connectedComponentMk x := by simpa [T, ConnectedComponent.mem_supp_iff, eq_comm] using hx
    exact ConnectedComponent.exact (hs.trans ht.symm)
  have hle := Set.ncard_le_ncard hsub
  have hc := card_compl S
  rw [Fintype.card_fin] at hc
  omega

lemma internal_edges {n : ℕ} (D : Finset (Sym2 (Fin n))) (S : Set (Fin n))
    (H : SimpleGraph (Fin n)) (hle : H ≤ TerminalModel.graph D) (hc : (H.induce S).Connected) :
    S.ncard ≤ hits (links S S) D + 1 := by
  letI : DecidableEq (Sym2 (Fin n)) := Classical.decEq _
  have hk := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard,
    ← Set.toFinset_card] at hk
  change S.ncard ≤ (H.induce S).edgeFinset.card + 1 at hk
  refine hk.trans (Nat.add_le_add_right ?_ _)
  let f := Sym2.map (Subtype.val : S → Fin n)
  have hfi : Function.Injective f := Sym2.map.injective Subtype.val_injective
  rw [← Finset.card_image_of_injective _ hfi]
  apply card_le_card
  intro e he
  rcases mem_image.mp he with ⟨v, hv, rfl⟩
  induction v using Sym2.inductionOn with
  | _ a b =>
    have hab' : s(a,b) ∈ (H.induce S).edgeSet := SimpleGraph.mem_edgeFinset.mp hv
    rw [SimpleGraph.mem_edgeSet] at hab'
    have hab : H.Adj a.val b.val := hab'
    have hg : (TerminalModel.graph D).Adj a.val b.val := hle hab
    exact mem_inter.mpr ⟨hg.1, (mem_links S S _ _).2 ⟨hab.ne, Or.inl ⟨a.property,b.property⟩⟩⟩

lemma isolate {n : ℕ} (G : SimpleGraph (Fin n)) (s t : Fin n) (hst : s ≠ t) :
    ∃ F : Finset (Sym2 (Fin n)), F ⊆ G.edgeFinset ∧ F.card = min (G.degree s) (G.degree t) ∧
      ¬ (G.deleteEdges (↑F : Set _)).Reachable s t := by
  have hi (u v : Fin n) (h : u ≠ v) : ¬ (G.deleteEdges (↑(G.incidenceFinset u) : Set _)).Reachable u v := by
    rw [coe_incidenceFinset]
    intro hr
    obtain ⟨w, hw⟩ := hr.nonempty_neighborSet_left h
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj] at hw
    exact hw.2 (by simp [SimpleGraph.incidenceSet, hw.1, Sym2.mem_iff])
  by_cases hh : G.degree s ≤ G.degree t
  · exact ⟨G.incidenceFinset s, G.incidenceFinset_subset s, by simp [min_eq_left hh], hi s t hst⟩
  · exact ⟨G.incidenceFinset t, G.incidenceFinset_subset t, by simp [min_eq_right (le_of_not_ge hh)], fun h => hi t s hst.symm h.symm⟩

def bad {n : ℕ} (u : Fin n) (U : Finset (Fin n)) (D : Finset (Sym2 (Fin n))) : Prop :=
  let T : Set (Fin n) := ↑U
  let S := insert u T
  u ∉ U ∧ 2*(U.card+1) ≤ n ∧ U.card ≤ hits (links S S) D ∧ hits (links T Sᶜ) D < hits (links T {u}) D

def rootBad {n : ℕ} (u : Fin n) (D : Finset (Sym2 (Fin n))) : Prop :=
  ∃ U : Finset (Fin n), 0 < U.card ∧ bad u U D

lemma bad_of_small {n : ℕ} (D : Finset (Sym2 (Fin n))) (S : Set (Fin n)) (u : Fin n) (hu : u ∈ S)
    (hs : 2*S.ncard ≤ n) (hi : S.ncard ≤ hits (links S S) D + 1)
    (hc : hits (links S Sᶜ) D < (TerminalModel.graph D).degree u) : rootBad u D := by
  let T := S \ {u}
  let U := T.toFinite.toFinset
  have he : (↑U : Set (Fin n)) = T := by simp [U]
  have hnot : u ∉ U := by simp [U, T]
  have hIns : insert u T = S := by ext x; simp [T]; grind
  have hCard : S.ncard = U.card + 1 := by
    rw [← hIns, Set.ncard_insert_of_notMem (show u ∉ T by simp [T]), Set.ncard_eq_toFinset_card T T.toFinite]
  have hh := smaller D S u hu hc
  have hp : 0 < U.card := by
    by_contra hn
    have h0 : U = ∅ := card_eq_zero.mp (by omega)
    have hT : T = ∅ := by rw [← he, h0, coe_empty]
    have hlink : links T {u} = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b => simp [hT, mem_links]
    change hits _ D < hits (links T {u}) D at hh
    rw [hlink] at hh
    simp [hits] at hh
  refine ⟨U, hp, hnot, by omega, ?_⟩
  rw [he, hIns]
  exact ⟨by omega, hh⟩

lemma exact_or_bad {n : ℕ} (D : Finset (Sym2 (Fin n))) (s t : Fin n)
    (h : ¬ TerminalModel.exact (TerminalModel.graph D) s t) : rootBad s D ∨ rootBad t D := by
  unfold TerminalModel.exact at h
  push Not at h
  obtain ⟨F, hr, hlt⟩ := h
  let G := TerminalModel.graph D
  let H := G.deleteEdges (↑F : Set _)
  have hh (u : Fin n) (hs : 2*(H.connectedComponentMk u).supp.ncard ≤ n) (hd : F.card < G.degree u) : rootBad u D := by
    let C := H.connectedComponentMk u
    have hu : u ∈ C.supp := by simp [C, ConnectedComponent.mem_supp_iff]
    have hi := internal_edges D C.supp H (G.deleteEdges_le _) C.connected_toSimpleGraph
    exact bad_of_small D C.supp u hu hs hi ((component_cut D F u).trans_lt hd)
  rcases small_component H s t hr with hs | ht
  · exact Or.inl (hh s hs (hlt.trans_le (min_le_left _ _)))
  · exact Or.inr (hh t ht (hlt.trans_le (min_le_right _ _)))

lemma choose_bound (n k : ℕ) (hk : 0 < k) : (n.choose k : ℝ) ≤ (rexp 1 * n / k)^k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hn : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ)^k := by
    exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k : n.choose k * k.factorial ≤ n^k)
  have hh := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul] at hh
  have hh' : (k : ℝ)^k / (k.factorial : ℝ) ≤ rexp 1 ^ k := by simpa using hh
  calc
    _ ≤ (n : ℝ)^k / (k.factorial : ℝ) := (le_div_iff₀ hfac).2 hn
    _ = ((n : ℝ) / k)^k * ((k : ℝ)^k / (k.factorial : ℝ)) := by rw [div_pow]; field_simp
    _ ≤ ((n : ℝ) / k)^k * rexp 1 ^ k := mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

lemma numeric_cut (n k a b c : ℕ) (hn : 16 ≤ n) (hk : 0 < k) (hh : 2*(k+1) ≤ n)
    (ha : a = k*(n-(k+1))) (hb : b = k) (hc : c ≤ (k+1)*(k+1))
    (p : ℝ) (hp : 0 ≤ p) :
    rexp (p * (-(a:ℝ)/2 + b + 2*((n:ℝ)/(64*k))*c)) / (1+(n:ℝ)/(64*k))^k ≤
      (64*(k:ℝ)/n * rexp (-(n:ℝ)*p/16))^k := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh' : 2*((k:ℝ)+1) ≤ n := by exact_mod_cast hh
  have har : (a:ℝ) = (k:ℝ)*((n:ℝ)-((k:ℝ)+1)) := by
    rw [ha, Nat.cast_mul, Nat.cast_sub (by omega : k+1 ≤ n), Nat.cast_add, Nat.cast_one]
  have hbr : (b:ℝ) = k := by exact_mod_cast hb
  have hcr : (c:ℝ) ≤ ((k:ℝ)+1)*((k:ℝ)+1) := by exact_mod_cast hc
  let x : ℝ := (n:ℝ)/(64*k)
  have hx : 0 < x := by dsimp [x]; positivity
  have hCa : (c:ℝ) ≤ 4*(k:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ 3*(k:ℝ)+1 by positivity)]
  have hCx : 2*x*(4*(k:ℝ)^2) = (n:ℝ)*k/8 := by dsimp [x]; field_simp; ring
  have hs : p * (-(a:ℝ)/2 + b + 2*x*c) ≤ (k:ℝ)* (-(n:ℝ)*p/16) := by
    rw [show (k:ℝ)* (-(n:ℝ)*p/16) = p * (-(n:ℝ)*k/16) by ring]
    apply mul_le_mul_of_nonneg_left _ hp
    have h1 : (n:ℝ)*k/2 ≤ a := by rw [har]; nlinarith [mul_nonneg hkr.le (show 0 ≤ (n:ℝ)/2-((k:ℝ)+1) by linarith)]
    have h2 := mul_le_mul_of_nonneg_left hCa (show 0 ≤ 2*x by positivity)
    rw [hCx] at h2
    nlinarith [mul_nonneg hkr.le (sub_nonneg.mpr hn')]
  change rexp (p * (-(a:ℝ)/2 + b + 2*x*c)) / (1+x)^k ≤ _
  calc
    _ ≤ rexp ((k:ℝ)* (-(n:ℝ)*p/16)) / (1+x)^k := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hs) (by positivity)
    _ = (rexp (-(n:ℝ)*p/16) / (1+x))^k := by rw [Real.exp_nat_mul, div_pow]
    _ ≤ (rexp (-(n:ℝ)*p/16) / x)^k := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hx (by linarith)
    _ = _ := by congr 1; dsimp [x]; field_simp

lemma per_set {n : ℕ} (hn : 16 ≤ n) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (u : Fin n) (U : Finset (Fin n)) (hk : 0 < U.card) :
    BondTransfer.prob p (bad u U) ≤ (64*(U.card:ℝ)/n * rexp (-(n:ℝ)*p/16))^U.card := by
  let T : Set (Fin n) := ↑U
  let S := insert u T
  let A := links T Sᶜ
  let B := links T {u}
  let C := links S S
  by_cases hh : u ∉ U ∧ 2*(U.card+1) ≤ n
  · have hT : T.ncard = U.card := by simp [T]
    have hS : S.ncard = U.card+1 := by rw [Set.ncard_insert_of_notMem (show u ∉ T from hh.1), hT]
    have hSc : Sᶜ.ncard = n-(U.card+1) := by have h := card_compl S; rw [hS,Fintype.card_fin] at h; omega
    have ha : A.card = U.card*(n-(U.card+1)) := by
      rw [links_card T Sᶜ, hT, hSc]
      exact Set.disjoint_left.mpr (fun a ha hb => hb (Set.mem_insert_of_mem u ha))
    have hb : B.card = U.card := by
      rw [links_card T {u}, hT, Set.ncard_singleton, mul_one]
      rw [Set.disjoint_left]
      simpa [T] using hh.1
    have hc : C.card ≤ (U.card+1)*(U.card+1) := by simpa only [hS] using links_card_le S S
    exact (three_mgf hp hq A B C U.card ((n:ℝ)/(64*U.card)) (by positivity) (bad u U)
      (fun D hD => ⟨hD.2.2.2, hD.2.2.1⟩)).trans (numeric_cut n _ _ _ _ hn hk hh.2 ha hb hc p hp)
  · have hz : BondTransfer.prob p (bad u U) = 0 := by
      unfold BondTransfer.prob
      have hD (D : Finset (Sym2 (Fin n))) : ¬ bad u U D := fun h => hh ⟨h.1,h.2.1⟩
      simp [hD]
    rw [hz]
    positivity

noncomputable def qval (l : ℝ) : ℝ := 64 * rexp 1 * rexp (-l/16)

lemma geom_aux (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/2) (n : ℕ) :
    (∑ k ∈ Ico 1 (n+1), q^k) ≤ 2*q := by
  have h := geom_sum_Ico_mul_neg q (show 1 ≤ n+1 by omega)
  rw [pow_one] at h
  have hh := sum_nonneg (s := Ico 1 (n+1)) (f := fun k => q^k) (fun k _ => pow_nonneg hq _)
  nlinarith [mul_nonneg hh (show 0 ≤ 1/2-q by linarith), pow_nonneg hq (n+1)]

lemma root_bound {n : ℕ} (hn : 16 ≤ n) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (u : Fin n) (hsmall : qval ((n:ℝ)*p) ≤ 1/2) :
    BondTransfer.prob p (rootBad u) ≤ 2*qval ((n:ℝ)*p) := by
  let Q (k : ℕ) (D : Finset (Sym2 (Fin n))) := ∃ U ∈ powersetCard k (univ : Finset (Fin n)), bad u U D
  have h := union_bound hp hq (rootBad u) (Ico 1 (n+1)) Q (by
    intro D hD
    obtain ⟨U, hU, hb⟩ := hD
    have hc : U.card ≤ n := by simpa using card_le_univ U
    exact ⟨U.card, mem_Ico.mpr (by omega), U, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, hb⟩)
  refine h.trans ((sum_le_sum (fun k hk => ?_)).trans (geom_aux _ (by unfold qval; positivity) hsmall n))
  have hk' : 0 < k := by have := (mem_Ico.mp hk).1; omega
  let a := 64*(k:ℝ)/n * rexp (-(n:ℝ)*p/16)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  calc
    BondTransfer.prob p (Q k) ≤ ∑ U ∈ powersetCard k (univ : Finset (Fin n)), BondTransfer.prob p (bad u U) :=
      union_bound hp hq _ _ _ (fun D hd => hd)
    _ ≤ ∑ U ∈ powersetCard k (univ : Finset (Fin n)), a^k := by
      apply sum_le_sum
      intro U hU
      have hU' := (mem_powersetCard.mp hU).2
      simpa only [hU', a] using per_set hn hp hq u U (hU' ▸ hk')
    _ = (n.choose k : ℝ)*a^k := by simp [card_powersetCard]
    _ ≤ (rexp 1*n/k)^k * a^k := mul_le_mul_of_nonneg_right (choose_bound n k hk') (pow_nonneg ha _)
    _ = qval ((n:ℝ)*p)^k := by
      rw [← mul_pow]
      congr 1
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hk'' : (k:ℝ) ≠ 0 := by exact_mod_cast hk'.ne'
      dsimp [a,qval]
      field_simp

lemma failure_bound {n : ℕ} (hn : 16 ≤ n) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (s t : Fin n) (hst : s ≠ t) (ε e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (heε : e ≤ ε)
    (hen : 1 ≤ (n:ℝ)*(e/4)) (hsmall : qval ((n:ℝ)*p) ≤ 1/2) :
    BondTransfer.prob p (fun D => ¬ CutFinite.success s t ε ((n:ℝ)*p) D) ≤
      4*qval ((n:ℝ)*p) + 4*rexp (-(e^2/8)*((n:ℝ)*p)) := by
  let l := (n:ℝ)*p
  let Q (u : Fin n) (D : Finset (Sym2 (Fin n))) := ¬ |((TerminalModel.graph D).degree u : ℝ)-l| < e*l
  have hQ (u : Fin n) : BondTransfer.prob p (Q u) ≤ 2*rexp (-(e^2/8)*l) := by
    simpa only [star_degree] using dev_bound hp hq (links {u} Set.univ) n (star_card u) e he he1 hen
  have hh : BondTransfer.prob p (fun D => ¬ CutFinite.success s t ε l D) ≤
      BondTransfer.prob p (fun D => rootBad s D ∨ rootBad t D) +
      BondTransfer.prob p (fun D => Q s D ∨ Q t D) := by
    apply prob_or_le hp hq
    intro D hD
    by_cases hc : TerminalModel.exact (TerminalModel.graph D) s t
    · right
      by_contra hb
      have hs : |((TerminalModel.graph D).degree s : ℝ)-l| < e*l := by by_contra h; exact hb (Or.inl h)
      have ht : |((TerminalModel.graph D).degree t : ℝ)-l| < e*l := by by_contra h; exact hb (Or.inr h)
      have hs' := hs.trans_le (mul_le_mul_of_nonneg_right heε (show 0 ≤ l by dsimp [l]; positivity))
      have ht' := ht.trans_le (mul_le_mul_of_nonneg_right heε (show 0 ≤ l by dsimp [l]; positivity))
      apply hD
      refine ⟨hc, isolate (TerminalModel.graph D) s t hst, ?_⟩
      by_cases hm : (TerminalModel.graph D).degree s ≤ (TerminalModel.graph D).degree t
      · simpa [min_eq_left hm] using hs'
      · simpa [min_eq_right (le_of_not_ge hm)] using ht'
    · exact Or.inl (exact_or_bad D s t hc)
  have h1 := (prob_or_le hp hq _ (rootBad s) (rootBad t) (fun _ h => h)).trans
    (add_le_add (root_bound hn hp hq s hsmall) (root_bound hn hp hq t hsmall))
  have h2 := (prob_or_le hp hq _ (Q s) (Q t) (fun _ h => h)).trans (add_le_add (hQ s) (hQ t))
  linarith only [hh, h1, h2]

lemma exp_small {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun m => rexp (-c*f m)) atTop (𝓝 0) := by
  have hh : Tendsto (fun m => c*f m) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hf.eventually_ge_atTop (b/c)] with m hm
    simpa [mul_comm] using (div_le_iff₀ hc).1 hm
  simpa [Function.comp_def, neg_mul] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hh

lemma general (p : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hl : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop atTop) (ε : ℝ) (he : 0 < ε) :
    Tendsto (cutProbability p ε) atTop (𝓝 1) := by
  let e := min ε 1
  have he0 : 0 < e := lt_min he zero_lt_one
  let l (m : ℕ) := ((m+2:ℕ):ℝ)*p (m+2)
  have hs : Tendsto (fun m : ℕ => m+2) atTop atTop := tendsto_atTop_mono (fun m => by change m ≤ m+2; omega) tendsto_id
  have hl' : Tendsto l atTop atTop := hl.comp hs
  have hp' : ∀ᶠ m in atTop, 0 ≤ p (m+2) ∧ p (m+2) ≤ 1 := hs.eventually hp
  have hn' : Tendsto (fun m : ℕ => ((m+2:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs
  have hq : Tendsto (fun m => qval (l m)) atTop (𝓝 0) := by
    have h := (exp_small hl' (1/16) (by norm_num)).const_mul (64 * rexp 1)
    have hh (x : ℝ) : -x/16 = -(1/16)*x := by ring
    simpa [qval, hh] using h
  have hz : Tendsto (fun m => rexp (-(e^2/8)*l m)) atTop (𝓝 0) := exp_small hl' _ (by positivity)
  have ht : Tendsto (fun m => 1 - (4*qval (l m) + 4*rexp (-(e^2/8)*l m))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((hq.const_mul 4).add (hz.const_mul 4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [hp', eventually_ge_atTop (16:ℕ), hn'.eventually_ge_atTop (1/(e/4)),
      hq.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with m hm hn hne hq'
    have hnen : 1 ≤ ((m+2:ℕ):ℝ)*(e/4) := (div_le_iff₀ (by positivity)).1 hne
    have hd : (0 : Fin (m+2)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have h := failure_bound (n := m+2) (by omega) hm.1 hm.2 0 1 hd ε e he0 (min_le_right _ _) (min_le_left _ _) hnen hq'.le
    rw [← prob_compl] at h
    change 1 - cutProbability p ε m ≤ _ at h
    linarith only [h]
  · filter_upwards [hp'] with m hm
    exact prob_le hm.1 hm.2 _

lemma regime (r : ℕ) (hr : 0 < r) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ CutLimit.log_prob r n ∧ CutLimit.log_prob r n ≤ 1) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*CutLimit.log_prob r n) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp ht
  have hzero : Tendsto (CutLimit.log_prob r) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (Real.log (n:ℝ))^r/(n:ℝ)) atTop (𝓝 0)
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp ht
  constructor
  · filter_upwards [hzero.eventually_lt_const (show (0:ℝ)<1 by norm_num), hlog.eventually_ge_atTop 0] with n hn hl
    exact ⟨div_nonneg (pow_nonneg hl _) (Nat.cast_nonneg _), hn.le⟩
  · have hpow : Tendsto (fun n : ℕ => (Real.log (n:ℝ))^r) atTop atTop := (tendsto_pow_atTop (Nat.ne_of_gt hr)).comp hlog
    apply hpow.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    symm
    dsimp [CutLimit.log_prob]
    field_simp
end OMA.Cut

theorem OMA.solution : type_of% @OMA.S_mo_131310.main := by
  refine ⟨OMA.Cut.general, ?_⟩
  intro r hr ε hε
  exact OMA.Cut.general _ (OMA.Cut.regime r hr).1 (OMA.Cut.regime r hr).2 ε hε