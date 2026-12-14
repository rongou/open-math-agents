import OMAReductions.R_arxiv_2303_12046_R1
import Mathlib

-- Step arxiv-2303.12046.R1.H1: hypothesis H1 of reduction arxiv-2303.12046.R1
-- Credit: @sobrien032
-- Found by GPT-6.3-Astra (gpt-6.3-astra, Codex CLI), Dec 12, 2026.


open OMA.S_arxiv_2303_12046

namespace PairLevels

open SimpleGraph Finset Filter
open scoped Classical
noncomputable section

/- Weighted averages on finite sets and the union of two independent layers -/
section
variable {α β : Type}

private def avg (E : Finset α) (q : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ X ∈ E.powerset, (q ^ X.card * (1-q) ^ (E.card - X.card)) * f X

private def risk (E : Finset α) (q : ℝ) (P : Finset α → Prop) : ℝ :=
  avg E q fun X => if P X then 0 else 1

private lemma avg_insert [DecidableEq α] {a : α} {E : Finset α} (ha : a ∉ E) (q : ℝ) (f : Finset α → ℝ) :
    avg (insert a E) q f =
      (1-q) * avg E q f + q * avg E q (fun X => f (insert a X)) := by
  unfold avg
  rw [Finset.sum_powerset_insert ha, card_insert_of_notMem ha, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro X hX
    have le := card_le_card (mem_powerset.mp hX)
    rw [show E.card+1-X.card = E.card-X.card+1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro X hX
    have hn : a ∉ X := fun h => ha (mem_powerset.mp hX h)
    rw [card_insert_of_notMem hn, Nat.add_sub_add_right, pow_succ]
    ring

private lemma avg_const (E : Finset α) (q b : ℝ) : avg E q (fun _ => b) = b := by
  induction E using Finset.induction_on with
  | empty => simp [avg]
  | @insert a E ha ih =>
    rw [avg_insert ha]
    simp only [ih]
    ring

private lemma avg_add (E : Finset α) (q : ℝ) (f g : Finset α → ℝ) :
    avg E q (fun X => f X + g X) = avg E q f + avg E q g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

private lemma avg_mul (E : Finset α) (q b : ℝ) (f : Finset α → ℝ) :
    avg E q (fun X => b * f X) = b * avg E q f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

private lemma avg_le {E : Finset α} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {f g : Finset α → ℝ} (h : ∀ X, f X ≤ g X) : avg E q f ≤ avg E q g := by
  have h1 := sub_nonneg.mpr hq'
  exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X) (by positivity)

private lemma risk_nonneg (E : Finset α) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (P : Finset α → Prop) : 0 ≤ risk E q P := by
  rw [← avg_const E q 0, risk]
  apply avg_le hq hq'
  intro X
  split <;> norm_num

private lemma risk_le_one (E : Finset α) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (P : Finset α → Prop) : risk E q P ≤ 1 := by
  rw [← avg_const E q 1, risk]
  apply avg_le hq hq'
  intro X
  split <;> norm_num

private lemma risk_impl {E : Finset α} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {P Q : Finset α → Prop} (h : ∀ X, P X → Q X) : risk E q Q ≤ risk E q P := by
  apply avg_le hq hq'
  intro X
  by_cases hP : P X
  · simp [hP,h X hP]
  · simp only [if_neg hP]
    split <;> norm_num

private lemma risk_pair {E : Finset α} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {P Q R : Finset α → Prop} (h : ∀ X, P X → Q X → R X) :
    risk E q R ≤ risk E q P + risk E q Q := by
  unfold risk
  rw [← avg_add]
  apply avg_le hq hq'
  intro X
  split_ifs <;> norm_num1
  all_goals grind

private lemma risk_all {E : Finset α} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (s : Finset β) (P : β → Finset α → Prop) {b : ℝ}
    (h : ∀ i ∈ s, risk E q (P i) ≤ b) :
    risk E q (fun X => ∀ i ∈ s, P i X) ≤ s.card * b := by
  induction s using Finset.induction_on with
  | empty => simp [risk,avg]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (risk_pair (P := fun X => ∀ i ∈ s, P i X) (Q := P a) hq hq'
      (fun X hs hc => by simpa [hc] using hs)).trans ?_
    exact add_le_add (ih fun i hi => h i (mem_insert_of_mem hi)) (h a (mem_insert_self _ _))

private lemma avg_union [DecidableEq α] (E : Finset α) (q : ℝ) (f : Finset α → ℝ) :
    avg E q (fun X => avg E q (fun Y => f (X ∪ Y))) = avg E (1-(1-q)^2) f := by
  induction E using Finset.induction_on generalizing f with
  | empty => simp [avg]
  | @insert a E ha ih =>
    rw [avg_insert ha, avg_insert ha (1-(1-q)^2)]
    simp_rw [avg_insert ha q, Finset.union_insert, Finset.insert_union, Finset.insert_idem]
    simp_rw [avg_add, avg_mul]
    rw [ih f, ih (fun Z => f (insert a Z))]
    ring

private lemma avg_contains {E T : Finset α} (h : T ⊆ E) (q : ℝ) :
    avg E q (fun X => if T ⊆ X then 1 else 0) = q^T.card := by
  induction E using Finset.induction_on generalizing T with
  | empty =>
    have : T = ∅ := Finset.subset_empty.mp h
    simp [this, avg]
  | @insert a E ha ih =>
    rw [avg_insert ha]
    by_cases ht : a ∈ T
    · have ht' : T.erase a ⊆ E := by
        intro x hx
        exact (mem_insert.mp (h (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      have z : avg E q (fun X => if T ⊆ X then 1 else 0) = 0 := by
        apply sum_eq_zero
        intro X hX
        have hn : ¬ T ⊆ X := fun hs => ha (mem_powerset.mp hX (hs ht))
        simp [hn]
      have he (X : Finset α) : T ⊆ insert a X ↔ T.erase a ⊆ X := by
        constructor
        · intro h x hx
          exact (mem_insert.mp (h (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
        · intro h x hx
          by_cases he : x=a
          · exact mem_insert.mpr (.inl he)
          · exact mem_insert_of_mem (h (mem_erase.mpr ⟨he,hx⟩))
      simp_rw [z, he, ih ht']
      rw [← card_erase_add_one ht, pow_succ]
      ring
    · have ht' : T ⊆ E := fun x hx =>
        (mem_insert.mp (h hx)).resolve_left (fun eq => ht (eq ▸ hx))
      have he (X : Finset α) : T ⊆ insert a X ↔ T ⊆ X := by
        refine ⟨fun hh x hx => (mem_insert.mp (hh hx)).resolve_left (fun e => ht (e ▸ hx)),?_⟩
        exact fun h x hx => mem_insert_of_mem (h hx)
      simp_rw [he, ih ht']
      ring

/- A generating function for the number of successful trials -/
private lemma avg_moment {E : Finset α} (q : ℝ) {b : ℕ} (s : Finset β) (f : β → Finset α)
    (hsub : ∀ i ∈ s, f i ⊆ E)
    (hcard : ∀ i ∈ s, (f i).card = b)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    avg E q (fun X => (1/2:ℝ) ^ (s.filter fun i => f i ⊆ X).card) =
      (1-q^b/2)^s.card := by
  let a : ℝ := -(1/2)
  have expn (X : Finset α) :
      (1/2:ℝ) ^ (s.filter fun i => f i ⊆ X).card =
        ∑ t ∈ s.powerset, a^t.card * (if t.biUnion f ⊆ X then 1 else 0) := by
    calc
      _ = ∏ i ∈ s, (1 + a * (if f i ⊆ X then 1 else 0)) := by
        have hi (i : β) : (1 + a * (if f i ⊆ X then 1 else 0)) =
            (if f i ⊆ X then (1/2:ℝ) else 1) := by
          split <;> norm_num [a]
        simp_rw [hi]
        rw [prod_ite]
        simp
      _ = _ := by
        rw [Finset.prod_one_add]
        apply sum_congr rfl
        intro t _
        have hiff : (∀ i ∈ t, f i ⊆ X) ↔ t.biUnion f ⊆ X := by
          simp [Finset.subset_iff]
          grind
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole]
        simp only [hiff]
  simp_rw [expn]
  calc
    _ = ∑ t ∈ s.powerset, a^t.card * avg E q
          (fun X => if t.biUnion f ⊆ X then 1 else 0) := by
      unfold avg
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro X _
      ring
    _ = ∑ t ∈ s.powerset, ∏ _i ∈ t, (a * q^b) := by
      apply sum_congr rfl
      intro t ht
      have hts := mem_powerset.mp ht
      have hu : t.biUnion f ⊆ E := by
        intro x hx
        obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
        exact hsub i (hts hi) hx
      have hd : (↑t : Set β).PairwiseDisjoint f :=
        fun i hi j hj hij => hdis i (hts hi) j (hts hj) hij
      have hc : (t.biUnion f).card = b*t.card := by
        rw [card_biUnion hd]
        calc
          _ = ∑ _i ∈ t, b := sum_congr rfl (fun i hi => hcard i (hts hi))
          _ = _ := by simp [Nat.mul_comm]
      rw [avg_contains hu, hc, pow_mul, prod_const, mul_pow]
    _ = _ := by
      rw [← Finset.prod_one_add, Finset.prod_const]
      congr 1
      unfold a
      ring

private lemma moment_bound {E : Finset α} {q r : ℝ} {d b : ℕ}
    (hq : 0 ≤ q) (h1 : q ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hd : 2 * r^d ≤ 1) (hdec : 1-q^b/2 ≤ r^2)
    (s : Finset β) (f : β → Finset α) (hsub : ∀ i ∈ s, f i ⊆ E)
    (hcard : ∀ i ∈ s, (f i).card = b)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    risk E q (fun X => s.card ≤ d * (s.filter fun i => f i ⊆ X).card) ≤ r^s.card := by
  let m (X : Finset α) := (s.filter fun i => f i ⊆ X).card
  have pos : 0 < r^s.card := by positivity
  apply le_of_mul_le_mul_left _ pos
  unfold risk
  rw [← avg_mul]
  calc
    _ ≤ avg E q (fun X => (1/2:ℝ)^(m X)) := by
      apply avg_le hq h1
      intro X
      split
      · rw [mul_zero]
        positivity
      · rename_i hm
        have lt : d * m X ≤ s.card := (Nat.lt_of_not_ge hm).le
        rw [mul_one]
        apply (pow_le_pow_of_le_one hr.le hr1 lt).trans
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith : r^d ≤ 1/2) _
    _ = (1 - q^b / 2)^s.card := avg_moment q s f hsub hcard hdis
    _ ≤ (r^2)^s.card := by
      have hb := pow_le_one₀ hq h1 (n := b)
      exact pow_le_pow_left₀ (by linarith) hdec _
    _ = _ := by rw [sq, mul_pow]

end

/- Conversion between powerset weights and the probability in the statement -/
private def allEdges (n : ℕ) := (⊤ : SimpleGraph (Fin n)).edgeFinset

private def draw {n : ℕ} (X : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑X)

private lemma draw_union {n : ℕ} (X Y : Finset (Sym2 (Fin n))) : draw (X ∪ Y) = draw X ⊔ draw Y := by
  simp only [draw, Finset.coe_union, SimpleGraph.fromEdgeSet_union]

private lemma prob_risk (n : ℕ) (p : ℝ) (S : Set (SimpleGraph (Fin n))) :
    prob n p S = 1 - risk (allEdges n) p (fun X => draw X ∈ S) := by
  have eq : prob n p S = avg (allEdges n) p (fun X => if draw X ∈ S then 1 else 0) := by
    unfold prob avg
    rw [sum_filter]
    refine sum_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_ ?_
    · exact fun G _ => mem_powerset.mpr (edgeFinset_mono le_top)
    · exact fun G _ H _ e => edgeFinset_inj.mp e
    · intro X hX
      refine ⟨draw X, mem_univ _, ?_⟩
      ext e
      rw [mem_edgeFinset, draw, SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨fun h => h.1, fun he => ⟨he, not_isDiag_of_mem_edgeFinset (G := ⊤)
        (mem_powerset.mp hX he)⟩⟩
    · intro G _
      have hg : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
      have hc : (allEdges n).card = n.choose 2 := by
        simp only [allEdges, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      have he : draw G.edgeFinset = G := by simp [draw]
      simp only [hg, hc, he]
      split <;> simp
  rw [eq, eq_sub_iff_add_eq, risk, ← avg_add]
  convert avg_const (allEdges n) p 1 using 2
  ext X
  split <;> norm_num

private lemma risk_union {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (P : SimpleGraph (Fin n) → Prop) (Red : Finset (Sym2 (Fin n)) → Prop) {a b : ℝ}
    (hr : risk (allEdges n) q Red ≤ a)
    (hb : ∀ X, Red X → risk (allEdges n) q (fun Y => P (draw X ⊔ draw Y)) ≤ b)
    (hb0 : 0 ≤ b) :
    risk (allEdges n) (1-(1-q)^2) (fun X => P (draw X)) ≤ a+b := by
  unfold risk at *
  rw [← avg_union]
  simp_rw [draw_union]
  apply le_trans _ (add_le_add_left hr b)
  rw [show b = avg (allEdges n) q (fun _ => b) from (avg_const _ _ _).symm, ← avg_add]
  apply avg_le hq hq1
  intro X
  split
  · rename_i h
    simpa using hb X h
  · exact le_trans (risk_le_one (allEdges n) hq hq1 (fun Y => P (draw X ⊔ draw Y))) (le_add_of_nonneg_right hb0)

/- Large rectangles with a row of positive density -/
section
variable {n : ℕ}

private def degreeTo (R : Fin n → Fin n → Prop) (x : Fin n) (B : Finset (Fin n)) :=
  (B.filter (R x)).card

private def Rich (d : ℕ) (R : Fin n → Fin n → Prop) (A B : Finset (Fin n)) :=
  ∃ x ∈ A, B.card ≤ d * degreeTo R x B

private def Cut (d a : ℕ) (P : Finset (Fin n) → Finset (Fin n) → Prop)
    (R : Fin n → Fin n → Prop) :=
  ∀ A B, P A B → a ≤ A.card → a ≤ B.card → Rich d R A B

private def Calibrated (q r : ℝ) (d : ℕ) :=
  0 ≤ q ∧ q ≤ 1 ∧ 0 < r ∧ r < 1 ∧ 2 * r^d ≤ 1 ∧ 1-q^2/2 ≤ r^2 ∧ 4 ≤ d

private def Trials (A B : Finset (Fin n)) (b : ℕ)
    (R : Finset (Sym2 (Fin n)) → Fin n → Fin n → Prop) :=
  ∃ f : Fin n × Fin n → Finset (Sym2 (Fin n)),
    (∀ i ∈ A ×ˢ B, f i ⊆ allEdges n) ∧
    (∀ i ∈ A ×ˢ B, (f i).card = b) ∧
    (∀ i ∈ A ×ˢ B, ∀ j ∈ A ×ˢ B, i ≠ j → Disjoint (f i) (f j)) ∧
    (∀ X, ∀ i ∈ A ×ˢ B, f i ⊆ X → R X i.1 i.2)

private lemma risk_rich {q r : ℝ} {d b : ℕ} (hc : Calibrated q r d) (hb : b ≤ 2)
    {A B : Finset (Fin n)} {R : Finset (Sym2 (Fin n)) → Fin n → Fin n → Prop}
    (h : Trials A B b R) (ha : 0 < A.card) :
    risk (allEdges n) q (fun X => Rich d (R X) A B) ≤ r^(A.card * B.card) := by
  obtain ⟨hq,h1,hr,hr1,hd,hdec,_⟩ := hc
  obtain ⟨f,hsub,hcard,hdis,hf⟩ := h
  have he : 1-q^b/2 ≤ r^2 := by
    linarith [pow_le_pow_of_le_one hq h1 hb]
  have hh := moment_bound hq h1 hr hr1.le hd he (A ×ˢ B) f hsub hcard hdis
  rw [← card_product]
  apply le_trans _ hh
  apply risk_impl hq h1
  intro X hx
  unfold Rich
  by_contra! hn
  apply (not_lt_of_ge hx)
  rw [card_product, Finset.card_filter, Finset.sum_product, mul_sum]
  calc
    _ ≤ ∑ i ∈ A, d * degreeTo (R X) i B := by
      apply sum_le_sum
      intro i hi
      unfold degreeTo
      rw [Finset.card_filter]
      refine Nat.mul_le_mul_left _ (sum_le_sum fun j hj => ?_)
      split
      · rename_i h
        rw [if_pos (hf X (i,j) (mem_product.mpr ⟨hi,hj⟩) h)]
      · exact Nat.zero_le _
    _ < ∑ _i ∈ A, B.card := sum_lt_sum_of_nonempty (card_pos.mp ha) hn
    _ = _ := by simp

private lemma cut_power {r : ℝ} {d h : ℕ} (hr : 0 < r) (hr1 : r ≤ 1) (hd : 2 * r^d ≤ 1)
    (h4 : 4 ≤ d) (_hh : 1 ≤ h) (hn : n ≤ h*h) :
    (2:ℝ)^n * (2^n * r^((d*h)*(d*h))) ≤ r^h := by
  have hd2 : d*2+1 ≤ d*d := by nlinarith
  have bound : d*n + d*n + h ≤ (d*h)*(d*h) := by
    calc
      _ ≤ d*(h*h)+d*(h*h)+h := by gcongr
      _ ≤ (d*2+1)*(h*h) := by nlinarith [Nat.le_mul_self h]
      _ ≤ (d*d)*(h*h) := by gcongr
      _ = _ := by ring
  have c := pow_le_pow_of_le_one hr.le hr1 bound
  have le : 2^n * (r^d)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hd
  have e := mul_le_mul_of_nonneg_left c (show 0 ≤ (2:ℝ)^n * 2^n by positivity)
  rw [← mul_assoc]
  apply e.trans
  rw [pow_add, pow_add, pow_mul]
  calc
    _ = (2^n * (r^d)^n) * (2^n * (r^d)^n) * r^h := by ring
    _ ≤ 1*1*r^h := by gcongr
    _ = _ := by ring

private lemma risk_cut {q r : ℝ} {d b h : ℕ} (hc : Calibrated q r d) (hb : b ≤ 2)
    (hh : 1 ≤ h) (hn : n ≤ h*h)
    {P : Finset (Fin n) → Finset (Fin n) → Prop}
    {R : Finset (Sym2 (Fin n)) → Fin n → Fin n → Prop}
    (ht : ∀ A B, P A B → Trials A B b R) :
    risk (allEdges n) q (fun X => Cut d (d*h) P (R X)) ≤ r^h := by
  have ⟨hq,h1,hr,hr1,hd,_,h4⟩ := hc
  let Z := (Finset.univ : Finset (Fin n)).powerset
  let w := r^((d*h)*(d*h))
  let Q (A B : Finset (Fin n)) (X : Finset (Sym2 (Fin n))) :=
    P A B → d*h ≤ A.card → d*h ≤ B.card → Rich d (R X) A B
  have eq : (fun X => Cut d (d*h) P (R X)) = (fun X => ∀ A ∈ Z, ∀ B ∈ Z, Q A B X) := by
    funext X
    simp [Cut, Z, Q]
  rw [eq]
  have cz : (Z.card : ℝ) = 2^n := by simp [Z]
  apply le_trans _ (cut_power hr hr1.le hd h4 hh hn)
  rw [← cz]
  apply risk_all hq h1 Z (fun A X => ∀ B ∈ Z, Q A B X)
  intro A _
  apply risk_all hq h1 Z (Q A)
  intro B _
  by_cases cond : P A B ∧ d*h ≤ A.card ∧ d*h ≤ B.card
  · have ha : 0 < A.card := lt_of_lt_of_le (Nat.mul_pos (by omega) hh) cond.2.1
    apply (risk_impl hq h1 (P := fun X => Rich d (R X) A B)
      (fun _ ok _ _ _ => ok)).trans
    apply (risk_rich hc hb (ht A B cond.1) ha).trans
    exact pow_le_pow_of_le_one hr.le hr1.le (Nat.mul_le_mul cond.2.1 cond.2.2)
  · have qt : Q A B = fun _ => True := by
      funext X
      apply propext
      exact iff_true_intro (fun e f g => (cond ⟨e,f,g⟩).elim)
    rw [qt]
    simp only [risk, if_true, avg_const]
    positivity

private lemma trials_swap {A B : Finset (Fin n)} {b : ℕ}
    {R : Finset (Sym2 (Fin n)) → Fin n → Fin n → Prop}
    (h : Trials A B b R) : Trials B A b (fun X i j => R X j i) := by
  obtain ⟨f,hs,hc,hd,he⟩ := h
  have hswap {i : Fin n × Fin n} (hi : i ∈ B ×ˢ A) : i.swap ∈ A ×ˢ B :=
    mem_product.mpr (mem_product.mp hi).symm
  refine ⟨fun i => f i.swap,fun i hi => hs _ (hswap hi),fun i hi => hc _ (hswap hi),
    fun i hi j hj hij => hd _ (hswap hi) _ (hswap hj) (fun h' => hij ?_),
    fun X i hi => he X _ (hswap hi)⟩
  simpa using congrArg Prod.swap h'

private lemma trials_single (A B : Finset (Fin n)) (h : Disjoint A B) :
    Trials A B 1 (fun X => (draw X).Adj) := by
  have ne (i : Fin n × Fin n) (hi : i ∈ A ×ˢ B) : i.1 ≠ i.2 := by
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    exact fun e => Finset.disjoint_left.mp h (e ▸ ha) hb
  refine ⟨fun i => {s(i.1,i.2)}, ?_, fun _ _ => card_singleton _, ?_, ?_⟩
  · intro i hi
    simp [allEdges, ne i hi]
  · intro i hi j hj hij
    simp only [Finset.disjoint_singleton]
    intro he
    rcases Sym2.eq_iff.mp he with he | he
    · exact hij (Prod.ext he.1 he.2)
    · exact Finset.disjoint_left.mp h (he.1 ▸ (mem_product.mp hi).1) (mem_product.mp hj).2
  · intro X i hi hx
    exact ⟨hx (mem_singleton_self _), ne i hi⟩

private lemma trials_many (A B : Finset (Fin n)) (f : Fin n → Finset (Fin n)) (b : ℕ)
    (hc : ∀ i ∈ B, (f i).card = b)
    (hs : ∀ i ∈ B, Disjoint A (f i))
    (hd : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (f i) (f j)) :
    Trials A B b (fun X y i => ∀ z ∈ f i, (draw X).Adj y z) := by
  have ne (i : Fin n × Fin n) (hi : i ∈ A ×ˢ B) {z : Fin n} (hz : z ∈ f i.2) :
      i.1 ≠ z := fun e => Finset.disjoint_left.mp (hs _ (mem_product.mp hi).2)
        (mem_product.mp hi).1 (e.symm ▸ hz)
  refine ⟨fun i => (f i.2).image fun z => s(i.1,z), ?_, ?_, ?_, ?_⟩
  · intro i hi e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact mem_edgeFinset.mpr ((mem_edgeSet _).mpr (ne i hi hz))
  · intro i hi
    rw [card_image_of_injective, hc _ (mem_product.mp hi).2]
    intro z w e
    rcases Sym2.eq_iff.mp e with h | h
    · exact h.2
    · exact h.2.trans h.1
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro e hei hej
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hei
    obtain ⟨w,hw,he⟩ := mem_image.mp hej
    rcases Sym2.eq_iff.mp he with h | h
    · apply hij
      refine Prod.ext h.1.symm ?_
      by_contra hn
      exact Finset.disjoint_left.mp (hd _ (mem_product.mp hi).2 _ (mem_product.mp hj).2 hn)
        hz (h.2 ▸ hw)
    · exact Finset.disjoint_left.mp (hs _ (mem_product.mp hi).2) (mem_product.mp hj).1 (h.1.symm ▸ hz)
  · intro X i hi hx z hz
    exact ⟨hx (mem_image_of_mem _ hz), ne i hi hz⟩

/- Uniform bounds for the lists of admissible pairs -/
private def GoodLists (d a : ℕ) (T I : Finset (Fin n)) (R : Fin n → Fin n → Prop) :=
  (∀ y ∈ T, I.card ≤ d * degreeTo R y I) ∧
  (∀ i ∈ I, T.card ≤ d * degreeTo (fun z y => R y z) i T) ∧
  Cut d a (fun A B => A ⊆ T ∧ B ⊆ I) R

private lemma risk_row {q r : ℝ} {d h : ℕ} (hc : Calibrated q r d)
    {T I : Finset (Fin n)} {R : Finset (Sym2 (Fin n)) → Fin n → Fin n → Prop}
    (hi : h ≤ I.card) (ht : ∀ y ∈ T, Trials {y} I 2 R) :
    risk (allEdges n) q (fun X => ∀ y ∈ T, I.card ≤ d * degreeTo (R X) y I)
      ≤ n * r^h := by
  have ⟨hq,hq',hr,hr',_⟩ := hc
  have le : (T.card : ℝ) ≤ n := by exact_mod_cast (show T.card ≤ n by simpa using T.card_le_univ)
  apply le_trans _ (mul_le_mul_of_nonneg_right le (show 0 ≤ r^h by positivity))
  apply risk_all hq hq' T (fun y X => I.card ≤ d * degreeTo (R X) y I)
  intro y hy
  have m := risk_rich hc (le_refl 2) (ht y hy) (by simp)
  simp only [Rich, mem_singleton, exists_eq_left, card_singleton, one_mul] at m
  exact m.trans (pow_le_pow_of_le_one hr.le hr'.le hi)

private lemma risk_lists {q r : ℝ} {d h : ℕ} (hc : Calibrated q r d)
    (hh : 1 ≤ h) (hn : n ≤ h*h)
    {T I : Finset (Fin n)} {R : Finset (Sym2 (Fin n)) → Fin n → Fin n → Prop}
    (hi : h ≤ I.card) (ht : h ≤ T.card)
    (hp : ∀ A B, A ⊆ T → B ⊆ I → Trials A B 2 R) :
    risk (allEdges n) q (fun X => GoodLists d (d*h) T I (R X))
      ≤ (2*(n:ℝ)+1)*r^h := by
  have hq := hc.1
  have hq' := hc.2.1
  have hrow := risk_row hc hi (T := T) (R := R)
    (fun y hy => hp _ _ (singleton_subset_iff.mpr hy) Subset.rfl)
  have hcol := risk_row hc ht (T := I) (R := fun X i y => R X y i)
    (fun i hii => trials_swap (hp _ _ Subset.rfl (singleton_subset_iff.mpr hii)))
  have hcut := risk_cut hc (le_refl 2) hh hn (P := fun A B => A ⊆ T ∧ B ⊆ I) (R := R)
    (fun A B h' => hp A B h'.1 h'.2)
  unfold GoodLists
  apply le_trans (risk_pair hq hq' (fun _ a b => And.intro a b))
  apply le_trans (add_le_add hrow (risk_pair hq hq' (fun _ a b => And.intro a b)))
  apply le_trans (add_le_add le_rfl (add_le_add hcol hcut))
  exact le_of_eq (by ring)
end

/- Hall matchings between classes and compatible pairs -/
section
variable {n : ℕ}

private def fiber (T : Finset (Fin n)) (c : Fin n → Fin n) (i : Fin n) :=
  T.filter fun y => c y = i

private def Separated (T : Finset (Fin n)) (H : SimpleGraph (Fin n)) (c : Fin n → Fin n) :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, H.Adj x y → H.Adj x z → c y = c z → c x ≠ c y → y = z

private def Proper (T I : Finset (Fin n)) (H : SimpleGraph (Fin n)) (c : Fin n → Fin n)
    (R : Fin n → Fin n → Prop) (f : Fin n → Fin n) :=
  (∀ x ∈ T, f x ∈ I ∧ R x (f x)) ∧
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x = c y ∨ H.Adj x y → f x ≠ f y)

private lemma assign_one {T I A : Finset (Fin n)} {d a l : ℕ} {R : Fin n → Fin n → Prop}
    (hg : GoodLists d a T I R) (ha : A ⊆ T) (hac : A.card + a ≤ I.card)
    (hw : d*(a+l) ≤ I.card) (hw' : d*l < a)
    (bad : Fin n → Finset (Fin n)) (hb : ∀ x ∈ A, (bad x).card ≤ l) :
    ∃ f : Fin n → Fin n, Set.InjOn f ↑A ∧
      ∀ x ∈ A, f x ∈ I ∧ R x (f x) ∧ f x ∉ bad x := by
  let L (x : ↥A) := I.filter fun i => R x i ∧ i ∉ bad x
  have hall : ∀ U : Finset ↥A, U.card ≤ (U.biUnion L).card := by
    intro U
    by_contra! lt
    let W := U.biUnion L
    let V := U.image (fun x : ↥A => x.val)
    have cv : V.card = U.card := card_image_of_injective U Subtype.val_injective
    have hv : V ⊆ T := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact ha z.property
    have cw : W.card < U.card := lt
    have uv : U.card ≤ A.card := by simpa using U.card_le_univ
    have rem : a ≤ (I \ W).card := by
      have cu := card_sdiff_add_card_inter I W
      have lm : (I ∩ W).card ≤ W.card := card_le_card inter_subset_right
      omega
    have sub : ∀ x ∈ V, ∀ i ∈ I, R x i → i ∈ W ∨ i ∈ bad x := by
      intro x hx i hi hr
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      by_cases h : i ∈ bad z
      · exact Or.inr h
      · exact Or.inl (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hi,hr,h⟩⟩)
    have va : V ⊆ A := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact z.property
    by_cases large : a ≤ V.card
    · obtain ⟨x,hx,he⟩ := hg.2.2 V (I \ W) ⟨hv,sdiff_subset⟩ large rem
      have hl : degreeTo R x (I \ W) ≤ l := by
        refine (card_le_card ?_).trans (hb x (va hx))
        intro i hi
        obtain ⟨hm,hr⟩ := mem_filter.mp hi
        exact (sub x hx i (mem_sdiff.mp hm).1 hr).resolve_left (mem_sdiff.mp hm).2
      exact hw'.not_ge (rem.trans (he.trans (Nat.mul_le_mul_left d hl)))
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
      have hs : degreeTo R x I ≤ W.card + l := by
        apply le_trans _ ((card_union_le W (bad x)).trans (Nat.add_le_add_left (hb x (va hx)) _))
        apply card_le_card
        intro i hi
        exact mem_union.mpr (sub x hx i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
      have hh := hw.trans ((hg.1 x (hv hx)).trans (Nat.mul_le_mul_left d hs))
      have hd : 0 < d := by
        by_contra! he
        have := hg.1 x (hv hx)
        rw [show d=0 by omega,zero_mul] at this
        omega
      have := Nat.le_of_mul_le_mul_left hh hd
      omega
  obtain ⟨g,hi,hg'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let f (x : Fin n) := if h : x ∈ A then g ⟨x,h⟩ else x
  have hf (x : Fin n) (h : x ∈ A) : f x = g ⟨x,h⟩ := dif_pos h
  refine ⟨f, ?_, fun x hx => ?_⟩
  · intro x hx y hy he
    rw [hf x hx,hf y hy] at he
    exact congrArg Subtype.val (hi he)
  · rw [hf x hx]
    exact mem_filter.mp (hg' ⟨x,hx⟩)

private lemma assign_all {T I : Finset (Fin n)} {H : SimpleGraph (Fin n)}
    {d a : ℕ} {R : Fin n → Fin n → Prop} {c : Fin n → Fin n}
    (hg : GoodLists d a T I R) (hs : Separated T H c)
    (hac : ∀ i, (fiber T c i).card + a ≤ I.card)
    (hw : d*(a+(T.image c).card) ≤ I.card) (hw' : d*(T.image c).card < a) :
    ∃ f, Proper T I H c R f := by
  have main (U : Finset (Fin n)) :
      ∃ f, Proper (T.filter fun x => c x ∈ U) I H c R f := by
    induction U using Finset.induction_on with
    | empty => exact ⟨id, by simp [Proper]⟩
    | @insert i U hi ih =>
      obtain ⟨g,hg1,hg2⟩ := ih
      let A := fiber T c i
      let O := T.filter fun x => c x ∈ U
      let V := T.filter fun x => c x ∈ insert i U
      let adj (x : Fin n) := O.filter (H.Adj x)
      let bad (x : Fin n) := (adj x).image g
      have hb : ∀ x ∈ A, (bad x).card ≤ (T.image c).card := by
        intro x hx
        have os : adj x ⊆ O := filter_subset _ _
        have ot : O ⊆ T := filter_subset _ _
        have inj : Set.InjOn c ↑(adj x) := by
          intro y hy z hz e
          refine hs x (mem_filter.mp hx).1 y (ot (os hy)) z (ot (os hz))
            (mem_filter.mp hy).2 (mem_filter.mp hz).2 e ?_
          intro eq
          have hyu := (mem_filter.mp (os hy)).2
          have hxi : c x = i := (mem_filter.mp hx).2
          exact hi (hxi ▸ eq.symm ▸ hyu)
        refine card_image_le.trans ?_
        rw [← Finset.card_image_of_injOn inj]
        exact card_le_card (image_mono c (os.trans ot))
      obtain ⟨p,pi,ph⟩ := assign_one hg (filter_subset _ _) (hac i) hw hw' bad hb
      let f (x : Fin n) := if c x = i then p x else g x
      have lo (x : Fin n) (hx : x ∈ V) (h : c x ≠ i) : x ∈ O :=
        mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_insert.mp (mem_filter.mp hx).2).resolve_left h⟩
      have la (x : Fin n) (hx : x ∈ V) (h : c x = i) : x ∈ A :=
        mem_filter.mpr ⟨(mem_filter.mp hx).1,h⟩
      have cross (x y : Fin n) (hx : x ∈ A) (hy : y ∈ O)
          (he : c x = c y ∨ H.Adj x y) : p x ≠ g y := by
        have hx' : c x = i := (mem_filter.mp hx).2
        have hcy : c y ∈ U := (mem_filter.mp hy).2
        have hne : c x ≠ c y := fun h => hi (hx' ▸ h.symm ▸ hcy)
        intro e
        exact (ph x hx).2.2 (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy,he.resolve_left hne⟩,e.symm⟩)
      refine ⟨f, ?_, ?_⟩
      · intro x hx
        unfold f
        split
        · rename_i h
          have h' := ph x (la x hx h)
          exact ⟨h'.1,h'.2.1⟩
        · rename_i h
          exact hg1 x (lo x hx h)
      · intro x hx y hy hne e
        unfold f
        split_ifs with ex ey ey
        · exact fun eq => hne (pi (la x hx ex) (la y hy ey) eq)
        · exact cross x y (la x hx ex) (lo y hy ey) e
        · exact (cross y x (la y hy ey) (lo x hx ex) (e.imp Eq.symm Adj.symm)).symm
        · exact hg2 x (lo x hx ex) y (lo y hy ey) hne e
  simpa using main univ

private lemma assign_onto {T I : Finset (Fin n)} {H : SimpleGraph (Fin n)}
    {d a : ℕ} {R : Fin n → Fin n → Prop} {c : Fin n → Fin n}
    (hg : GoodLists d a T I R) (hs : Separated T H c)
    (hac : ∀ i, (fiber T c i).card + a ≤ I.card)
    (hw : d*(a+(T.image c).card) ≤ I.card) (hw' : d*(T.image c).card < a)
    (ht : d*I.card ≤ T.card) (hd : 0 < d) :
    ∃ f, Proper T I H c R f ∧ I ⊆ T.image f := by
  obtain ⟨f0,h0⟩ := assign_all hg hs hac hw hw'
  let S := Finset.univ.filter (Proper T I H c R)
  obtain ⟨f,hf,hm⟩ := Finset.exists_max_image S (fun g => (T.image g).card)
    (show S.Nonempty from ⟨f0,mem_filter.mpr ⟨mem_univ _,h0⟩⟩)
  obtain ⟨hh,hp⟩ := (mem_filter.mp hf).2
  have sub : T.image f ⊆ I := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact (hh x hx).1
  refine ⟨f,⟨hh,hp⟩,?_⟩
  intro i hi
  by_contra hn
  let A := T.filter fun x => R x i
  have small : (T.image f).card < I.card :=
    card_lt_card ⟨sub, fun h => hn (h hi)⟩
  have large : I.card ≤ A.card := Nat.le_of_mul_le_mul_left (ht.trans (hg.2.1 i hi)) hd
  have ha : A ⊆ T := filter_subset _ _
  have nInj : ¬ Set.InjOn f ↑A := by
    intro h
    have le := card_le_card (Finset.image_mono (f := f) ha)
    rw [card_image_of_injOn h] at le
    omega
  unfold Set.InjOn at nInj
  push Not at nInj
  obtain ⟨x,hx,y,hy,eq,hne⟩ := nInj
  let g (z : Fin n) := if z = x then i else f z
  have miss (z : Fin n) (hz : z ∈ T) : f z ≠ i :=
    fun e => hn (mem_image.mpr ⟨z,hz,e⟩)
  have valid : Proper T I H c R g := by
    constructor
    · intro z hz
      unfold g
      split
      · rename_i e
        subst z
        exact ⟨hi,(mem_filter.mp hx).2⟩
      · exact hh z hz
    · intro z hz w hw ne he
      unfold g
      split_ifs with e1 e2 e2
      · exact (ne (e1.trans e2.symm)).elim
      · exact (miss w hw).symm
      · exact miss z hz
      · exact hp z hz w hw ne he
  have inc : T.image f ⊆ T.image g := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    by_cases e : z=x
    · subst z
      exact mem_image.mpr ⟨y,ha hy,by simp [g,hne.symm,eq]⟩
    · exact mem_image.mpr ⟨z,hz,by simp [g,e]⟩
  have hnew : i ∈ T.image g := mem_image.mpr ⟨x,ha hx,by simp [g]⟩
  exact (card_lt_card (show T.image f ⊂ T.image g from
    ⟨inc,fun e => hn (e hnew)⟩)).not_ge (hm g (mem_filter.mpr ⟨mem_univ _,valid⟩))
end

/- Two equivalent ways to exhibit the required labeled edges -/
section
variable {n m : ℕ}

private def shape (m : ℕ) := SimpleGraph.fromRel (fun i j : Fin (m+7) =>
        i.val < j.val ∧ ((4 ≤ j.val ∧ (i.val < 2 ∨ 4 ≤ i.val)) ∨
          (j.val = 2 ∧ i.val ≤ 1) ∨ (j.val = 3 ∧ (i.val = 0 ∨ i.val = 2))))

private def Complete (H : SimpleGraph (Fin n)) (K : Finset (Fin n)) :=
  ∀ i ∈ K, ∀ j ∈ K, i ≠ j → H.Adj i j

private def Sees (H : SimpleGraph (Fin n)) (x : Fin n) (K : Finset (Fin n)) :=
  ∀ i ∈ K, H.Adj x i

private def Pattern (m : ℕ) (H : SimpleGraph (Fin n)) :=
  ∃ (a b c e : Fin n) (K : Finset (Fin n)), K.card = m+3 ∧
    a ≠ b ∧ b ≠ e ∧ c ∉ K ∧ e ∉ K ∧
    Complete H K ∧ Sees H a K ∧ Sees H b K ∧
    H.Adj a c ∧ H.Adj b c ∧ H.Adj a e ∧ H.Adj c e

private def Display (m : ℕ) (T : SimpleGraph (Fin n)) :=
  ∃ f : Fin (m+7) ↪ Fin n,
    (∀ i j, 4 ≤ i.val → 4 ≤ j.val → i ≠ j → T.Adj (f i) (f j)) ∧
    (∀ i, 4 ≤ i.val → T.Adj (f 0) (f i)) ∧
    (∀ i, 4 ≤ i.val → T.Adj (f 1) (f i)) ∧
    T.Adj (f 0) (f 2) ∧ T.Adj (f 1) (f 2) ∧
    T.Adj (f 0) (f 3) ∧ T.Adj (f 2) (f 3)

private lemma pattern_mono {G H : SimpleGraph (Fin n)} (h : G ≤ H) (p : Pattern m G) :
    Pattern m H := by
  obtain ⟨a,b,c,e,K,hk,hab,hbe,hc,he,hcl,ha,hb,h1,h2,h3,h4⟩ := p
  exact ⟨a,b,c,e,K,hk,hab,hbe,hc,he,
    fun i hi j hj hne => h (hcl _ hi _ hj hne),
    fun i hi => h (ha _ hi), fun i hi => h (hb _ hi),h h1,h h2,h h3,h h4⟩

private lemma display_of_pattern {H : SimpleGraph (Fin n)} (h : Pattern m H) :
    Display m H := by
  obtain ⟨a,b,c,e,K,hk,hab,hbe,hc,he,hcl,ha,hb,h1,h2,h3,h4⟩ := h
  have na : a ∉ K := fun h => (ha a h).ne rfl
  have nb : b ∉ K := fun h => (hb b h).ne rfl
  let g := (Finset.equivFinOfCardEq hk).symm
  let f (i : Fin (m+7)) : Fin n :=
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c
    else if i.val = 3 then e else (g ⟨i.val-4,by omega⟩).val
  have f0 : f 0 = a := by simp [f]
  have f1 : f 1 = b := by simp [f]
  have f2 : f 2 = c := by
    have hi : (2 : Fin (m+7)).val = 2 := by
      change 2 % (m+7) = 2
      exact Nat.mod_eq_of_lt (by omega)
    unfold f
    split_ifs <;> first | rfl | omega
  have f3 : f 3 = e := by
    have hi : (3 : Fin (m+7)).val = 3 := by
      change 3 % (m+7) = 3
      exact Nat.mod_eq_of_lt (by omega)
    unfold f
    split_ifs <;> first | rfl | omega
  have tail (i : Fin (m+7)) (hi : 4 ≤ i.val) : f i = (g ⟨i.val-4,by omega⟩).val := by
    unfold f
    split_ifs <;> first | rfl | omega
  have mem (i : Fin (m+7)) (hi : 4 ≤ i.val) : f i ∈ K := by
    rw [tail i hi]
    exact Subtype.property _
  have inj : Function.Injective f := by
    intro i j eq
    by_cases hi : 4 ≤ i.val
    · have m1 := mem i hi
      by_cases hj : 4 ≤ j.val
      · rw [tail i hi,tail j hj] at eq
        have eq' := congrArg Fin.val (g.injective (Subtype.ext eq))
        simp only at eq'
        omega
      · have mj : f j ∈ K := eq ▸ m1
        unfold f at mj
        split_ifs at mj <;> first | contradiction | omega
    · by_cases hj : 4 ≤ j.val
      · have mi : f i ∈ K := eq.symm ▸ mem j hj
        unfold f at mi
        split_ifs at mi <;> first | contradiction | omega
      · have hac := h1.ne
        have hbc := h2.ne
        have hae := h3.ne
        have hce := h4.ne
        unfold f at eq
        split_ifs at eq <;> omega
  refine ⟨⟨f,inj⟩, ?_⟩
  change (∀ i j, 4 ≤ i.val → 4 ≤ j.val → i ≠ j → H.Adj (f i) (f j)) ∧ _
  simp only [Function.Embedding.coeFn_mk, f0, f1, f2, f3]
  exact ⟨fun i j hi hj ne => hcl _ (mem i hi) _ (mem j hj) (inj.ne ne),
    fun i hi => ha _ (mem i hi),fun i hi => hb _ (mem i hi),h1,h2,h3,h4⟩

/- Excluding the target graph via 4-cliques, separation and vertex covers -/
private def Four (W : Finset (Fin n)) (G : SimpleGraph (Fin n)) (c : Fin n → Fin n) :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, ∀ w ∈ W,
    G.Adj x y → G.Adj x z → G.Adj x w → G.Adj y z → G.Adj y w → G.Adj z w → c x = c y

private def Covered (m : ℕ) (W : Finset (Fin n)) (G : SimpleGraph (Fin n)) (c : Fin n → Fin n) :=
  ∀ i, ∃ D : Finset (Fin n), D.card ≤ m+4 ∧
    ∀ x ∈ W, ∀ y ∈ W, c x = i → c y = i → G.Adj x y → x ∈ D ∨ y ∈ D

private def Within (W : Finset (Fin n)) (G : SimpleGraph (Fin n)) :=
  ∀ ⦃x y⦄, G.Adj x y → x ∈ W

private lemma case_shape {i j : Fin (m+7)} (hi : i ≠ j) :
    ((4 ≤ i.val ∧ 4 ≤ j.val) ∨
     (i.val ≤ 1 ∧ 4 ≤ j.val) ∨ (i.val ≤ 1 ∧ j.val = 2) ∨
     ((i.val = 0 ∨ i.val = 2) ∧ j.val = 3)) → (shape m).Adj i j := by
  rw [shape, fromRel_adj]
  intro hh
  exact ⟨hi,by omega⟩

set_option maxHeartbeats 1600000 in
private lemma free_of_partition {W : Finset (Fin n)} {G : SimpleGraph (Fin n)} {c : Fin n → Fin n}
    (hs : Within W G) (h4 : Four W G c) (he : Separated W G c) (hc : Covered m W G c) :
    ¬ IsContained (shape m) G := by
  intro h
  obtain ⟨f,hf⟩ := isContained_iff_exists_le_comap.mp h
  have h0 : (0 : Fin (m+7)).val = 0 := rfl
  have h1 : (1 : Fin (m+7)).val = 1 := by simp
  have h2 : (2 : Fin (m+7)).val = 2 := by
    change 2 % (m+7) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (3 : Fin (m+7)).val = 3 := by
    change 3 % (m+7) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have hA : (4 : Fin (m+7)).val = 4 := by
    change 4 % (m+7) = 4
    exact Nat.mod_eq_of_lt (by omega)
  have hB : (5 : Fin (m+7)).val = 5 := by
    change 5 % (m+7) = 5
    exact Nat.mod_eq_of_lt (by omega)
  have hC : (6 : Fin (m+7)).val = 6 := by
    change 6 % (m+7) = 6
    exact Nat.mod_eq_of_lt (by omega)
  have adj (i j : Fin (m+7)) (hij : i ≠ j)
      (h : (4 ≤ i.val ∧ 4 ≤ j.val) ∨
       (i.val ≤ 1 ∧ 4 ≤ j.val) ∨ (i.val ≤ 1 ∧ j.val = 2) ∨
       ((i.val = 0 ∨ i.val = 2) ∧ j.val = 3)) : G.Adj (f i) (f j) :=
    hf (case_shape hij h)
  have h02 := adj 0 2 (by omega) (by omega)
  have h12 := adj 1 2 (by omega) (by omega)
  have h03 := adj 0 3 (by omega) (by omega)
  have h23 := adj 2 3 (by omega) (by omega)
  have hw (i : Fin (m+7)) : f i ∈ W := by
    by_cases hh : 4 ≤ i.val
    · exact hs (adj 0 i (by omega) (by omega)).symm
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · exact hs h02
    · exact hs h12
    · exact hs h23
    · exact hs h03.symm
  have tail (i : Fin (m+7)) (hi : 4 ≤ i.val) : c (f 0) = c (f i) := by
    have go (j k : Fin (m+7)) (hj : 4 ≤ j.val) (hk : 4 ≤ k.val)
        (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :=
      h4 _ (hw 0) _ (hw i) _ (hw j) _ (hw k)
        (adj 0 i (by omega) (by omega)) (adj 0 j (by omega) (by omega))
        (adj 0 k (by omega) (by omega)) (adj i j hij (by omega))
        (adj i k hik (by omega)) (adj j k hjk (by omega))
    by_cases hi' : i = 4
    · exact go 5 6 (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases hi'' : i = 5
    · exact go 4 6 (by omega) (by omega) (by omega) (by omega) (by omega)
    exact go 4 5 (by omega) (by omega) hi' hi'' (by omega)
  have h14 : c (f 1) = c (f 4) :=
    h4 _ (hw 1) _ (hw 4) _ (hw 5) _ (hw 6)
      (adj 1 4 (by omega) (by omega)) (adj 1 5 (by omega) (by omega))
      (adj 1 6 (by omega) (by omega)) (adj 4 5 (by omega) (by omega))
      (adj 4 6 (by omega) (by omega)) (adj 5 6 (by omega) (by omega))
  have e1 := h14.trans (tail 4 (by omega)).symm
  have e2 : c (f 2) = c (f 0) := by
    by_contra hne
    have e := he _ (hw 2) _ (hw 0) _ (hw 1) h02.symm h12.symm e1.symm hne
    exact (show (0 : Fin (m+7)) ≠ 1 by omega) (f.injective e)
  have e3 : c (f 3) = c (f 0) := by
    by_contra hne
    have e := he _ (hw 3) _ (hw 0) _ (hw 2) h03.symm h23.symm e2.symm hne
    exact (show (0 : Fin (m+7)) ≠ 2 by omega) (f.injective e)
  have mono (i : Fin (m+7)) : c (f i) = c (f 0) := by
    by_cases h : 4 ≤ i.val
    · exact (tail i h).symm
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    exacts [rfl,e1,e2,e3]
  obtain ⟨D,hd,hcov⟩ := hc (c (f 0))
  let U := univ.filter fun i : Fin (m+7) => f i ∉ D
  have le : (univ \ U).card ≤ D.card := by
    apply card_le_card_of_injOn f _ f.injective.injOn
    intro i hi
    simpa [U] using (mem_sdiff.mp hi).2
  have small : U.card ≤ 2 := by
    let col (i : Fin (m+7)) := decide (i.val=1 ∨ 4 ≤ i.val)
    have inj : Set.InjOn col ↑U := by
      intro i hi j hj eq
      by_contra hne
      have hh : G.Adj (f i) (f j) := by
        have eqq : (i.val = 1 ∨ 4 ≤ i.val) ↔ (j.val = 1 ∨ 4 ≤ j.val) := by
          simpa only [col, decide_eq_decide] using eq
        have cases : ((i.val = 1 ∨ 4 ≤ i.val) ∧ (j.val = 1 ∨ 4 ≤ j.val)) ∨
            (¬ (i.val = 1 ∨ 4 ≤ i.val) ∧ ¬ (j.val=1 ∨ 4 ≤ j.val)) := by tauto
        by_cases e : i.val < j.val
        · exact adj i j hne (by omega)
        exact (adj j i (Ne.symm hne) (by omega)).symm
      exact (hcov _ (hw i) _ (hw j) (mono i) (mono j) hh).elim
        (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rw [← card_image_of_injOn inj]
    simpa using (U.image col).card_le_univ
  have t := card_sdiff_add_card_eq_card (subset_univ U)
  rw [card_univ, Fintype.card_fin] at t
  omega
end

/- A clique with ordinary vertices attached to all but two members -/
section

private structure Pod (n : ℕ) where
  Q : Finset (Fin n)
  K : Finset (Fin n)
  I : Finset (Fin n)

variable {n m : ℕ}

private def Pod.V (p : Pod n) := p.Q ∪ p.I

private def Pod.OK (p : Pod n) (m : ℕ) (G : SimpleGraph (Fin n)) :=
  p.Q.card = m+5 ∧ p.K.card = m+3 ∧ p.K ⊆ p.Q ∧ Disjoint p.I p.Q ∧
    Complete G p.Q ∧ ∀ x ∈ p.I, Sees G x p.K

private def Pod.inside (p : Pod n) (x y : Fin n) :=
  x ≠ y ∧ ((x ∈ p.Q ∧ y ∈ p.Q) ∨ (x ∈ p.I ∧ y ∈ p.K) ∨ (y ∈ p.I ∧ x ∈ p.K))

private lemma Pod.qsub (p : Pod n) : p.Q ⊆ p.V := subset_union_left
private lemma Pod.isub (p : Pod n) : p.I ⊆ p.V := subset_union_right

private lemma Pod.vcase {p : Pod n} {x : Fin n} (hx : x ∈ p.V) : x ∈ p.Q ∨ x ∈ p.I :=
  mem_union.mp hx

private lemma Pod.flip {p : Pod n} {x y : Fin n} (h : p.inside x y) : p.inside y x := by
  unfold Pod.inside at *
  grind

private lemma Pod.support {p : Pod n} {G : SimpleGraph (Fin n)} (hp : p.OK m G)
    {x y : Fin n} (h : p.inside x y) : x ∈ p.V ∧ y ∈ p.V ∧ G.Adj x y := by
  obtain ⟨_,_,hk,_,hc,hs⟩ := hp
  rcases h with ⟨he,⟨hx,hy⟩|⟨hx,hy⟩|⟨hy,hx⟩⟩
  · exact ⟨p.qsub hx,p.qsub hy,hc _ hx _ hy he⟩
  · exact ⟨p.isub hx,p.qsub (hk hy),hs _ hx _ hy⟩
  · exact ⟨p.qsub (hk hx),p.isub hy,(hs _ hy _ hx).symm⟩

private lemma Pod.size {p : Pod n} {G : SimpleGraph (Fin n)} (hp : p.OK m G) :
    p.V.card = p.I.card + (m+5) := by
  rw [Pod.V, card_union_of_disjoint hp.2.2.2.1.symm,hp.1,Nat.add_comm]

private lemma Pod.cover {p : Pod n} {G : SimpleGraph (Fin n)} (hp : p.OK m G) :
    ∃ D : Finset (Fin n), D.card ≤ m+4 ∧ ∀ x y, p.inside x y → x ∈ D ∨ y ∈ D := by
  obtain ⟨hq,hk,hsub,_,_,_⟩ := hp
  have pos : 0 < (p.Q \ p.K).card := by rw [card_sdiff_of_subset hsub]; omega
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨hqa,hka⟩ := mem_sdiff.mp ha
  refine ⟨p.Q.erase a,?_,?_⟩
  · rw [card_erase_of_mem hqa]
    omega
  intro x y h
  rcases h with ⟨hne,⟨hx,hy⟩|⟨hx,hy⟩|⟨hy,hx⟩⟩
  · simp only [mem_erase]
    grind
  · exact Or.inr (mem_erase.mpr ⟨fun e => hka (e ▸ hy),hsub hy⟩)
  · exact Or.inl (mem_erase.mpr ⟨fun e => hka (e ▸ hx),hsub hx⟩)

private lemma Pod.same {p : Pod n} {G H : SimpleGraph (Fin n)} (hp : p.OK m G)
    (hi : ∀ x y, p.inside x y → H.Adj x y) {x y : Fin n} (hx : x ∈ p.I) (hy : y ∈ p.I)
    (he : H.Adj x y) : Pattern m H := by
  obtain ⟨hq,hk,ks,hdis,_,_⟩ := hp
  have hcl : Complete H p.Q := fun _ hz _ hw ne => hi _ _ ⟨ne,.inl ⟨hz,hw⟩⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < p.K.card by omega)
  obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne (show 1 < p.K.card by omega) a
  let C := (p.Q.erase a).erase b
  have bh : b ∈ p.Q.erase a := mem_erase.mpr ⟨hba,ks hb⟩
  have cc : C.card = m+3 := by
    unfold C
    rw [card_erase_of_mem bh,card_erase_of_mem (ks ha)]
    omega
  have cq : C ⊆ p.Q := (erase_subset _ _).trans (erase_subset _ _)
  have xn := Finset.disjoint_left.mp hdis hx
  have yn := Finset.disjoint_left.mp hdis hy
  have ix : ∀ u ∈ p.K, H.Adj u x := fun u hu =>
    hi _ _ ⟨fun e => xn (e ▸ ks hu),.inr (.inr ⟨hx,hu⟩)⟩
  have ay : H.Adj a y := hi _ _ ⟨fun e => yn (e ▸ ks ha),.inr (.inr ⟨hy,ha⟩)⟩
  refine ⟨a,b,x,y,C,cc,hba.symm,fun e => yn (e ▸ ks hb),
    fun h => xn (cq h),fun h => yn (cq h),
    fun i h j h' ne => hcl _ (cq h) _ (cq h') ne,?_,?_,ix a ha,ix b hb,ay,he⟩
  · intro i h
    exact hcl _ (ks ha) _ (cq h) (mem_erase.mp (mem_erase.mp h).2).1.symm
  · intro i h
    exact hcl _ (ks hb) _ (cq h) (mem_erase.mp h).1.symm

private lemma Pod.other {p : Pod n} {G H : SimpleGraph (Fin n)} (hp : p.OK m G)
    (hi : ∀ x y, p.inside x y → H.Adj x y) {x a y z : Fin n} (hx : x ∈ p.I)
    (ha : a ∈ p.I) (hy : y ∉ p.V) (hz : z ∉ p.V) (hne : a ≠ x)
    (hxy : H.Adj x y) (hay : H.Adj a y) (haz : H.Adj a z) (hyz : H.Adj y z) :
    Pattern m H := by
  obtain ⟨_,hk,ks,hdis,_,_⟩ := hp
  have kv := ks.trans p.qsub
  have sx (w : Fin n) (hw : w ∈ p.I) : Sees H w p.K := by
    intro i h
    exact hi _ _ ⟨fun e => Finset.disjoint_left.mp hdis hw (e.symm ▸ ks h),.inr (.inl ⟨hw,h⟩)⟩
  exact ⟨a,x,y,z,p.K,hk,hne,fun e => hz (e ▸ p.isub hx),fun h => hy (kv h),
    fun h => hz (kv h),fun i h j h' ne => hi _ _ ⟨ne,.inl ⟨ks h,ks h'⟩⟩,sx a ha,sx x hx,
    hay,hxy,haz,hyz⟩
end

/- A pair of classes, a matching, and the remaining vertices -/
section
variable {n m : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}

private structure Layer (m : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) where
  L : Pod n
  R : Pod n
  T : Finset (Fin n)
  mate : Fin n → Fin n
  okL : L.OK m G
  okR : R.OK m G
  lr : Disjoint L.V R.V
  lt : Disjoint L.V T
  rt : Disjoint R.V T
  all : W = L.V ∪ R.V ∪ T
  inj : Set.InjOn mate ↑L.I
  ran : L.I.image mate = R.I
  hit : ∀ i ∈ L.I, G.Adj i (mate i)

namespace Layer
variable (D : Layer m G W)

private lemma left {x : Fin n} (hx : x ∈ D.L.V) : x ∈ W := by
  have eq := D.all
  exact (show D.L.V ∪ D.R.V ∪ D.T ⊆ W from eq.ge)
    (mem_union_left _ (mem_union_left _ hx))

private lemma right {x : Fin n} (hx : x ∈ D.R.V) : x ∈ W := by
  exact (show D.L.V ∪ D.R.V ∪ D.T ⊆ W from D.all.ge)
    (mem_union_left _ (mem_union_right _ hx))

private lemma last : D.T ⊆ W := by
  exact subset_union_right.trans D.all.ge

private lemma casesW {x : Fin n} (hx : x ∈ W) : x ∈ D.L.V ∨ x ∈ D.R.V ∨ x ∈ D.T := by
  have h : x ∈ D.L.V ∪ D.R.V ∪ D.T := D.all.le hx
  simpa only [mem_union,or_assoc] using h

private lemma matched {i : Fin n} (hi : i ∈ D.L.I) : D.mate i ∈ D.R.I :=
  D.ran ▸ (mem_image_of_mem D.mate hi : D.mate i ∈ D.L.I.image D.mate)

private lemma rep {z : Fin n} (hz : z ∈ D.R.I) : ∃ i ∈ D.L.I, D.mate i = z :=
  mem_image.mp (D.ran.ge hz)

private lemma eqSize : D.R.I.card = D.L.I.card :=
  D.ran ▸ (card_image_of_injOn D.inj : (D.L.I.image D.mate).card = D.L.I.card)

private lemma size :
    W.card = D.T.card + 2 * (D.L.I.card + (m+5)) := by
  calc
    W.card = (D.L.V ∪ D.R.V ∪ D.T).card := congrArg Finset.card D.all
    _ = _ := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨D.lt,D.rt⟩),
        card_union_of_disjoint D.lr, Pod.size D.okL, Pod.size D.okR, D.eqSize]
      omega

private def pair (i : Fin n) : Finset (Fin n) := {i,D.mate i}

private def compatible (Blue : SimpleGraph (Fin n)) (y i : Fin n) :=
  ∀ z ∈ D.pair i, Blue.Adj y z

private lemma pair_disj {i j : Fin n} (hi : i ∈ D.L.I) (hj : j ∈ D.L.I) (hne : i ≠ j) :
    Disjoint (D.pair i) (D.pair j) := by
  have h1 : i ≠ D.mate j := fun e =>
    Finset.disjoint_left.mp D.lr (D.L.isub hi) (e.symm ▸ D.R.isub (D.matched hj))
  have h2 : j ≠ D.mate i := fun e =>
    Finset.disjoint_left.mp D.lr (D.L.isub hj) (e.symm ▸ D.R.isub (D.matched hi))
  have h3 : D.mate i ≠ D.mate j := fun e => hne (D.inj hi hj e)
  simp [pair,h2,h3.symm,hne.symm,h1.symm]

private lemma pair_last {i : Fin n} (hi : i ∈ D.L.I) : Disjoint D.T (D.pair i) := by
  have h1 := Finset.disjoint_left.mp D.lt (D.L.isub hi)
  have h2 := Finset.disjoint_left.mp D.rt (D.R.isub (D.matched hi))
  simp [pair,h1,h2]

private def tag (f : Fin n → Fin n) (x : Fin n) : Fin n :=
  if x ∈ D.T then f x else if x ∈ D.L.I then x
    else if h : ∃ i ∈ D.L.I, D.mate i = x then h.choose else x

private lemma tagL (f : Fin n → Fin n) {x : Fin n} (hx : x ∈ D.L.I) : D.tag f x = x := by
  simp [tag, hx, Finset.disjoint_left.mp D.lt (D.L.isub hx)]

private lemma tagR (f : Fin n → Fin n) {i : Fin n} (hi : i ∈ D.L.I) :
    D.tag f (D.mate i) = i := by
  have hr := D.R.isub (D.matched hi)
  have h1 := Finset.disjoint_left.mp D.rt hr
  have h2 : D.mate i ∉ D.L.I := fun h => Finset.disjoint_left.mp D.lr (D.L.isub h) hr
  have h3 : ∃ j ∈ D.L.I, D.mate j = D.mate i := ⟨i,hi,rfl⟩
  simp only [tag,if_neg h1,if_neg h2,dif_pos h3]
  exact D.inj h3.choose_spec.1 hi h3.choose_spec.2

private lemma tagT (f : Fin n → Fin n) {x : Fin n} (hx : x ∈ D.T) : D.tag f x = f x :=
  if_pos hx

private def cross (f : Fin n → Fin n) (x y : Fin n) : Prop :=
  D.tag f x = D.tag f y ∧
  ((x ∈ D.L.I ∧ (y ∈ D.R.I ∨ y ∈ D.T)) ∨
   (x ∈ D.R.I ∧ (y ∈ D.L.I ∨ y ∈ D.T)) ∨
   (x ∈ D.T ∧ (y ∈ D.L.I ∨ y ∈ D.R.I)))

private lemma part {x : Fin n} :
    (x ∈ D.L.I → x ∈ D.L.V) ∧ (x ∈ D.R.I → x ∈ D.R.V) ∧
    (x ∈ D.L.V → x ∉ D.R.V) ∧ (x ∈ D.L.V → x ∉ D.T) ∧ (x ∈ D.R.V → x ∉ D.T) :=
  ⟨fun h => D.L.isub h,fun h => D.R.isub h,fun h => Finset.disjoint_left.mp D.lr h,
    fun h => Finset.disjoint_left.mp D.lt h,fun h => Finset.disjoint_left.mp D.rt h⟩

private def mix (H : SimpleGraph (Fin n)) (f : Fin n → Fin n) : SimpleGraph (Fin n) where
  Adj x y := H.Adj x y ∨ D.L.inside x y ∨ D.R.inside x y ∨ D.cross f x y
  symm := by
    constructor
    intro x y h
    rcases h with h|h|h|h
    · exact Or.inl h.symm
    · exact Or.inr (.inl (Pod.flip h))
    · exact Or.inr (.inr (.inl (Pod.flip h)))
    · exact Or.inr (.inr (.inr (by unfold cross at *; grind)))
  loopless := by
    constructor
    intro x h
    rcases h with h|h|h|h
    · exact h.ne rfl
    · exact h.1 rfl
    · exact h.1 rfl
    · have := D.part (x:=x)
      unfold cross at h
      grind

variable {H : SimpleGraph (Fin n)} {f c : Fin n → Fin n}

private lemma mix_old : H ≤ D.mix H f := fun _ _ h => Or.inl h
private lemma mix_L (x y : Fin n) (h : D.L.inside x y) : (D.mix H f).Adj x y := .inr (.inl h)
private lemma mix_R (x y : Fin n) (h : D.R.inside x y) : (D.mix H f).Adj x y := .inr (.inr (.inl h))
private lemma mix_cross {x y : Fin n} (h : D.cross f x y) : (D.mix H f).Adj x y :=
  .inr (.inr (.inr h))

private lemma mix_within (hw : Within D.T H) : Within W (D.mix H f) := by
  intro x y h
  rcases h with h|h|h|⟨_,h|h|h⟩
  · exact D.last (hw h)
  · exact D.left (Pod.support D.okL h).1
  · exact D.right (Pod.support D.okR h).1
  · exact D.left (D.L.isub h.1)
  · exact D.right (D.R.isub h.1)
  · exact D.last h.1

private lemma mix_le {Blue : SimpleGraph (Fin n)}
    (hp : Proper D.T D.L.I H c (D.compatible Blue) f) (hle : H ≤ G ⊔ Blue) :
    D.mix H f ≤ G ⊔ Blue := by
  intro x y h
  have L (i j : Fin n) (hi : i ∈ D.L.I) (hj : j ∈ D.R.I) (he : D.tag f i = D.tag f j) :
      G.Adj i j := by
    obtain ⟨z,hz,rfl⟩ := D.rep hj
    rw [D.tagL f hi,D.tagR f hz] at he
    exact he.symm ▸ D.hit _ hz
  have B (i j : Fin n) (hi : i ∈ D.L.I ∨ i ∈ D.R.I) (hj : j ∈ D.T)
      (he : D.tag f i = D.tag f j) : Blue.Adj j i := by
    rw [D.tagT f hj] at he
    apply (hp.1 j hj).2
    rcases hi with hi|hi
    · rw [D.tagL f hi] at he
      exact mem_insert.mpr (.inl he)
    · obtain ⟨z,hz,rfl⟩ := D.rep hi
      rw [D.tagR f hz] at he
      simp [pair, he]
  rcases h with h|h|h|⟨he,⟨hx,hy|hy⟩|⟨hx,hy|hy⟩|⟨hx,hy⟩⟩
  · exact hle h
  · exact Or.inl (Pod.support D.okL h).2.2
  · exact Or.inl (Pod.support D.okR h).2.2
  · exact Or.inl (L x y hx hy he)
  · exact Or.inr (B x y (.inl hx) hy he).symm
  · exact Or.inl (L y x hy hx he.symm).symm
  · exact Or.inr (B x y (.inr hx) hy he).symm
  · exact Or.inr (B y x hy hx he.symm)
end Layer
end

/- Extending the class labels and bounding the resulting partition -/
section
variable {n m : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    {H : SimpleGraph (Fin n)} {f c : Fin n → Fin n}

private structure Frame (m : ℕ) (W : Finset (Fin n)) (H : SimpleGraph (Fin n))
    (c : Fin n → Fin n) : Prop where
  withinW : Within W H
  labels : ∀ x ∈ W, c x ∈ W
  sep : Separated W H c
  cov : Covered m W H c
  four : Four W H c

private lemma Frame.relabel {C : Fin n → Fin n} (F : Frame m W H c) (he : ∀ x ∈ W, C x = c x) :
    Frame m W H C := by
  refine ⟨F.withinW,fun x hx => (he x hx).symm ▸ F.labels x hx,?_,?_,?_⟩
  · intro x hx y hy z hz e e' s u
    rw [he y hy,he z hz] at s
    rw [he x hx,he y hy] at u
    exact F.sep x hx y hy z hz e e' s u
  · intro i
    obtain ⟨D,hd,hh⟩ := F.cov i
    refine ⟨D,hd,fun x hx y hy ax ay => ?_⟩
    rw [he x hx] at ax
    rw [he y hy] at ay
    exact hh _ hx _ hy ax ay
  · intro x hx y hy z hz w hw h1 h2 h3 h4 h5 h6
    rw [he x hx, he y hy]
    exact F.four _ hx _ hy _ hz _ hw h1 h2 h3 h4 h5 h6

namespace Layer

private structure Mark (D : Layer m G W) (c : Fin n → Fin n) (l r : Fin n) : Prop where
  hl : l ∈ D.L.V
  hr : r ∈ D.R.V
  labL : ∀ x ∈ D.L.V, c x = l
  labR : ∀ x ∈ D.R.V, c x = r
  labT : ∀ x ∈ D.T, c x ∈ D.T

variable {D : Layer m G W} {l r : Fin n}

private lemma mark_exists (D : Layer m G W) (fr : Frame m D.T H c) :
    ∃ C l r, Mark D C l r ∧ (∀ x ∈ D.T, C x = c x) := by
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < D.L.V.card by rw [Pod.size D.okL]; omega)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < D.R.V.card by rw [Pod.size D.okR]; omega)
  let C (x : Fin n) := if x ∈ D.L.V then l else if x ∈ D.R.V then r else c x
  have et (x : Fin n) (hx : x ∈ D.T) : C x = c x := by
    simp [C,Finset.disjoint_left.mp D.lt.symm hx,Finset.disjoint_left.mp D.rt.symm hx]
  refine ⟨C,l,r,⟨hl,hr,?_,?_,?_⟩,et⟩
  · intro x hx
    exact if_pos hx
  · intro x hx
    simp [C,hx,Finset.disjoint_left.mp D.lr.symm hx]
  · intro x hx
    rw [et x hx]
    exact fr.labels x hx

private lemma Mark.ne (M : Mark D c l r) : l ≠ r :=
  fun e => Finset.disjoint_left.mp D.lr M.hl (e.symm ▸ M.hr)

private lemma Mark.ntL (M : Mark D c l r) : l ∉ D.T := Finset.disjoint_left.mp D.lt M.hl
private lemma Mark.ntR (M : Mark D c l r) : r ∉ D.T := Finset.disjoint_left.mp D.rt M.hr

private lemma Mark.all (M : Mark D c l r) (x : Fin n) (hx : x ∈ W) : c x ∈ W := by
  rcases D.casesW hx with h|h|h
  · rw [M.labL _ h]; exact D.left M.hl
  · rw [M.labR _ h]; exact D.right M.hr
  · exact D.last (M.labT _ h)

private lemma Mark.same (M : Mark D c l r) {x y : Fin n} (hx : x ∈ W) (hy : y ∈ W)
    (e : c x = c y) :
    (x ∈ D.L.V ∧ y ∈ D.L.V) ∨ (x ∈ D.R.V ∧ y ∈ D.R.V) ∨ (x ∈ D.T ∧ y ∈ D.T) := by
  have a := M.ne
  have b := M.ntL
  have d := M.ntR
  have aux (z : Fin n) (hz : z ∈ W) :
      (z ∈ D.L.V ∧ c z = l) ∨ (z ∈ D.R.V ∧ c z = r) ∨ (z ∈ D.T ∧ c z ∈ D.T) := by
    rcases D.casesW hz with h|h|h
    · exact .inl ⟨h,M.labL _ h⟩
    · exact .inr (.inl ⟨h,M.labR _ h⟩)
    · exact .inr (.inr ⟨h,M.labT _ h⟩)
  have h1 := aux x hx
  have h2 := aux y hy
  grind

private lemma Mark.count (M : Mark D c l r) : (W.image c).card ≤ (D.T.image c).card + 2 := by
  have sub : W.image c ⊆ insert l (insert r (D.T.image c)) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rcases D.casesW hx with h|h|h
    · exact mem_insert.mpr (.inl (M.labL x h))
    · exact mem_insert_of_mem (mem_insert.mpr (.inl (M.labR x h)))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ h))
  have := card_le_card sub
  have h1 := card_insert_le l (insert r (D.T.image c))
  have h2 := card_insert_le r (D.T.image c)
  omega

private lemma Mark.fibers (M : Mark D c l r) {s : ℕ} (hs : D.L.I.card + (m+5) ≤ s)
    (ht : ∀ i, (fiber D.T c i).card ≤ s) (i : Fin n) : (fiber W c i).card ≤ s := by
  have aux (x : Fin n) (hx : x ∈ fiber W c i) :
      (x ∈ D.L.V ∧ i = l) ∨ (x ∈ D.R.V ∧ i = r) ∨ (x ∈ fiber D.T c i ∧ i ∈ D.T) := by
    obtain ⟨hw,he⟩ := mem_filter.mp hx
    rcases D.casesW hw with h|h|h
    · exact .inl ⟨h,he.symm.trans (M.labL x h)⟩
    · exact .inr (.inl ⟨h,he.symm.trans (M.labR x h)⟩)
    · exact .inr (.inr ⟨mem_filter.mpr ⟨h,he⟩,he ▸ M.labT _ h⟩)
  have hne := M.ne
  have nl := M.ntL
  have nr := M.ntR
  by_cases e : i=l
  · have h : fiber W c i ⊆ D.L.V := by intro x hx; have := aux x hx; grind
    exact (card_le_card h).trans (by rwa [Pod.size D.okL])
  by_cases e' : i=r
  · have h : fiber W c i ⊆ D.R.V := by intro x hx; have := aux x hx; grind
    exact (card_le_card h).trans (by rwa [Pod.size D.okR,D.eqSize])
  have h : fiber W c i ⊆ fiber D.T c i := by intro x hx; have := aux x hx; grind
  exact (card_le_card h).trans (ht i)

/- Preservation of separation, 4-clique containment and small vertex covers -/
private lemma analyze_edge (D : Layer m G W) (hw : Within D.T H)
    {x y : Fin n} (h : (D.mix H f).Adj x y) :
    (x ∈ D.T ∧ y ∈ D.T ∧ H.Adj x y) ∨
    (x ∈ D.L.V ∧ y ∈ D.L.V ∧ D.L.inside x y) ∨
    (x ∈ D.R.V ∧ y ∈ D.R.V ∧ D.R.inside x y) ∨ D.cross f x y := by
  rcases h with h|h|h|h
  · exact .inl ⟨hw h,hw h.symm,h⟩
  · obtain ⟨a,b,_⟩ := Pod.support D.okL h
    exact .inr (.inl ⟨a,b,h⟩)
  · obtain ⟨a,b,_⟩ := Pod.support D.okR h
    exact .inr (.inr (.inl ⟨a,b,h⟩))
  · exact .inr (.inr (.inr h))

private lemma onlyT (D : Layer m G W) (hw : Within D.T H) {x y : Fin n}
    (hx : x ∈ D.T) (hy : y ∈ D.T) (h : (D.mix H f).Adj x y) : H.Adj x y := by
  have ax := D.part (x:=x)
  have ay := D.part (x:=y)
  have := D.analyze_edge hw h
  unfold cross at this
  grind

private lemma onlyL (D : Layer m G W) (hw : Within D.T H) {x y : Fin n}
    (hx : x ∈ D.L.V) (hy : y ∈ D.L.V) (h : (D.mix H f).Adj x y) : D.L.inside x y := by
  have ax := D.part (x:=x)
  have ay := D.part (x:=y)
  have := D.analyze_edge hw h
  unfold cross at this
  grind

private lemma onlyR (D : Layer m G W) (hw : Within D.T H) {x y : Fin n}
    (hx : x ∈ D.R.V) (hy : y ∈ D.R.V) (h : (D.mix H f).Adj x y) : D.R.inside x y := by
  have ax := D.part (x:=x)
  have ay := D.part (x:=y)
  have := D.analyze_edge hw h
  unfold cross at this
  grind

private lemma Mark.cov (M : Mark D c l r) (fr : Frame m D.T H c) : Covered m W (D.mix H f) c := by
  have ne := M.ne
  have nl := M.ntL
  have nr := M.ntR
  have aux (i x : Fin n) (hx : x ∈ W) (e : c x = i) :
      (x ∈ D.L.V ∧ i = l) ∨ (x ∈ D.R.V ∧ i = r) ∨ (x ∈ D.T ∧ i ∈ D.T) := by
    rcases D.casesW hx with h|h|h
    · exact .inl ⟨h,e.symm.trans (M.labL x h)⟩
    · exact .inr (.inl ⟨h,e.symm.trans (M.labR x h)⟩)
    · exact .inr (.inr ⟨h,e ▸ M.labT x h⟩)
  intro i
  by_cases e : i=l
  · obtain ⟨B,hb,hh⟩ := Pod.cover D.okL
    refine ⟨B,hb,?_⟩
    intro x hx y hy ex ey h
    have hx' := aux i x hx ex
    have hy' := aux i y hy ey
    exact hh x y (D.onlyL fr.withinW (by grind) (by grind) h)
  by_cases e' : i=r
  · obtain ⟨B,hb,hh⟩ := Pod.cover D.okR
    refine ⟨B,hb,?_⟩
    intro x hx y hy ex ey h
    have hx' := aux i x hx ex
    have hy' := aux i y hy ey
    exact hh x y (D.onlyR fr.withinW (by grind) (by grind) h)
  obtain ⟨B,hb,hh⟩ := fr.cov i
  refine ⟨B,hb,?_⟩
  intro x hx y hy ex ey h
  have ax := aux i x hx ex
  have ay := aux i y hy ey
  have hx' : x ∈ D.T := by grind
  have hy' : y ∈ D.T := by grind
  exact hh x hx' y hy' ex ey (D.onlyT fr.withinW hx' hy' h)

private lemma Mark.diff (M : Mark D c l r) (hw : Within D.T H)
    {x y : Fin n} (h : (D.mix H f).Adj x y) (ne : c x ≠ c y) :
    (x ∈ D.T ∧ y ∈ D.T ∧ H.Adj x y) ∨ D.cross f x y := by
  rcases D.analyze_edge hw h with h|⟨a,b,_⟩|⟨a,b,_⟩|h
  · exact .inl h
  · exact (ne ((M.labL _ a).trans (M.labL _ b).symm)).elim
  · exact (ne ((M.labR _ a).trans (M.labR _ b).symm)).elim
  · exact .inr h

private lemma Mark.sep (M : Mark D c l r) (fr : Frame m D.T H c)
    {Blue : SimpleGraph (Fin n)} (hp : Proper D.T D.L.I H c (D.compatible Blue) f) :
    Separated W (D.mix H f) c := by
  intro x hx y hy z hz hxy hxz eq ne
  have ay := D.part (x:=y)
  have az := D.part (x:=z)
  have h1 := M.diff fr.withinW hxy ne
  have h2 := M.diff fr.withinW hxz (ne.trans_eq eq)
  have ax := D.part (x:=x)
  by_cases allT : x ∈ D.T ∧ y ∈ D.T ∧ z ∈ D.T
  · obtain ⟨a,b,e⟩ := allT
    exact fr.sep x a y b z e (D.onlyT fr.withinW a b hxy)
      (D.onlyT fr.withinW a e hxz) eq ne
  have same := M.same hy hz eq
  unfold cross at h1 h2
  have tags : D.tag f y = D.tag f z := by grind
  rcases same with ⟨yl,zl⟩|⟨yr,zr⟩|⟨yt,zt⟩
  · have yi : y ∈ D.L.I := by grind
    have zi : z ∈ D.L.I := by grind
    rwa [D.tagL f yi,D.tagL f zi] at tags
  · have yi : y ∈ D.R.I := by grind
    have zi : z ∈ D.R.I := by grind
    obtain ⟨i,hi,rfl⟩ := D.rep yi
    obtain ⟨j,hj,rfl⟩ := D.rep zi
    rw [D.tagR f hi,D.tagR f hj] at tags
    exact congrArg D.mate tags
  · rw [D.tagT f yt,D.tagT f zt] at tags
    by_contra hne
    exact hp.2 y yt z zt hne (.inl eq) tags

private lemma third_label {x y z : Fin n} (s : Separated W H c) (hx : x ∈ W)
    (hy : y ∈ W) (hz : z ∈ W) (hxy : H.Adj x y) (hxz : H.Adj x z)
    (hyz : H.Adj y z) (h : c x ≠ c y) :
    c x ≠ c z ∧ c y ≠ c z :=
  ⟨fun e => hxz.ne (s y hy x hx z hz hxy.symm hyz e h.symm),
   fun e => hyz.ne (s x hx y hy z hz hxy hxz e h)⟩

private lemma Mark.one_new (M : Mark D c l r) (fr : Frame m D.T H c)
    {Blue : SimpleGraph (Fin n)} (hp : Proper D.T D.L.I H c (D.compatible Blue) f)
    {x y z : Fin n} (xy : (D.mix H f).Adj x y) (xz : (D.mix H f).Adj x z)
    (yz : (D.mix H f).Adj y z) (ny : c x ≠ c y) (nz : c x ≠ c z)
    (hy : y ∈ D.T) (hz : z ∈ D.T) : x ∈ D.T := by
  by_contra hx
  have a := ((M.diff fr.withinW xy ny).resolve_left (fun h => hx h.1)).1
  have b := ((M.diff fr.withinW xz nz).resolve_left (fun h => hx h.1)).1
  rw [D.tagT f hy] at a
  rw [D.tagT f hz] at b
  exact hp.2 y hy z hz yz.ne (.inr (D.onlyT fr.withinW hy hz yz)) (a.symm.trans b)

private lemma Mark.no_new (M : Mark D c l r) (fr : Frame m D.T H c)
    {Blue : SimpleGraph (Fin n)} (hp : Proper D.T D.L.I H c (D.compatible Blue) f)
    {x y z w : Fin n} (hy : y ∈ W) (hz : z ∈ W) (hw : w ∈ W)
    (xy : (D.mix H f).Adj x y) (xz : (D.mix H f).Adj x z) (xw : (D.mix H f).Adj x w)
    (yz : (D.mix H f).Adj y z) (yw : (D.mix H f).Adj y w) (zw : (D.mix H f).Adj z w)
    (nxy : c x ≠ c y) (nxz : c x ≠ c z) (nxw : c x ≠ c w)
    (nyz : c y ≠ c z) (nyw : c y ≠ c w) (nzw : c z ≠ c w) : x ∈ D.T := by
  have aux (i : Fin n) (hi : i ∈ W) : c i = l ∨ c i = r ∨ i ∈ D.T := by
    rcases D.casesW hi with h|h|h
    · exact .inl (M.labL _ h)
    · exact .inr (.inl (M.labR _ h))
    · exact .inr (.inr h)
  have ax := aux x (D.mix_within fr.withinW xy)
  have ay := aux y hy
  have az := aux z hz
  have aw := aux w hw
  have yz' := M.one_new fr hp xy xz yz nxy nxz
  have yw' := M.one_new fr hp xy xw yw nxy nxw
  have zw' := M.one_new fr hp xz xw zw nxz nxw
  grind

private lemma Mark.four (M : Mark D c l r) (fr : Frame m D.T H c)
    {Blue : SimpleGraph (Fin n)} (hp : Proper D.T D.L.I H c (D.compatible Blue) f) :
    Four W (D.mix H f) c := by
  intro x hx y hy z hz w hw xy xz xw yz yw zw
  by_contra nxy
  have sep := M.sep fr hp
  obtain ⟨nxz,nyz⟩ := third_label sep hx hy hz xy xz yz nxy
  obtain ⟨nxw,nyw⟩ := third_label sep hx hy hw xy xw yw nxy
  have nzw := (third_label sep hx hz hw xz xw zw nxz).2
  have tx := M.no_new fr hp hy hz hw xy xz xw yz yw zw nxy nxz nxw nyz nyw nzw
  have ty := M.no_new fr hp hx hz hw xy.symm yz yw xz xw zw (Ne.symm nxy) nyz nyw nxz nxw nzw
  have tz := M.one_new fr hp xz.symm yz.symm xy nxz.symm nyz.symm tx ty
  have tw := M.one_new fr hp xw.symm yw.symm xy nxw.symm nyw.symm tx ty
  exact nxy (fr.four x tx y ty z tz w tw (D.onlyT fr.withinW tx ty xy)
    (D.onlyT fr.withinW tx tz xz) (D.onlyT fr.withinW tx tw xw) (D.onlyT fr.withinW ty tz yz)
    (D.onlyT fr.withinW ty tw yw) (D.onlyT fr.withinW tz tw zw))

private lemma Mark.frame (M : Mark D c l r) (fr : Frame m D.T H c)
    {Blue : SimpleGraph (Fin n)} (hp : Proper D.T D.L.I H c (D.compatible Blue) f) :
    Frame m W (D.mix H f) c :=
  ⟨D.mix_within fr.withinW,M.all,M.sep fr hp,M.cov fr,M.four fr hp⟩
end Layer
end

/- Every pair outside the exceptions completes the labeled graph -/
section
variable {n m : ℕ} {W : Finset (Fin n)} {G H : SimpleGraph (Fin n)}
    {f c : Fin n → Fin n} {B : Finset (Fin n × Fin n)}

private def Blocks (m : ℕ) (W : Finset (Fin n)) (H : SimpleGraph (Fin n))
    (B : Finset (Fin n × Fin n)) :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (x,y) ∉ B → (y,x) ∉ B → Pattern m (H ⊔ edge x y)

private lemma ins {x y : Fin n} (ne : x ≠ y) :
    (H ⊔ edge x y).Adj x y :=
  Or.inr ((edge_adj x y x y).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩)

private lemma pattern_flip {x y : Fin n} (h : Pattern m (H ⊔ edge y x)) :
    Pattern m (H ⊔ edge x y) := by
  have e : edge y x = edge x y := by
    ext u v
    rw [edge_adj,edge_adj]
    tauto
  rwa [e] at h

namespace Layer
variable (D : Layer m G W)

private def extra (f : Fin n → Fin n) :=
  ((D.L.Q ∪ D.R.Q) ×ˢ W) ∪
  ((W.image fun y => (y,D.tag f y)) ∪ (W.image fun y => (y,D.mate (D.tag f y))))

private lemma extra_size : (D.extra f).card ≤ (2*(m+5)+2) * W.card := by
  unfold extra
  apply (card_union_le _ _).trans
  rw [card_product,add_mul]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    apply (card_union_le _ _).trans
    rw [D.okL.1,D.okR.1,two_mul]
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

private lemma away {x y : Fin n} (hx : x ∈ W) (hy : y ∈ W) (h : (x,y) ∉ D.extra f) :
    x ∈ D.L.I ∨ x ∈ D.R.I ∨ x ∈ D.T := by
  have hn : x ∉ D.L.Q ∪ D.R.Q := fun e => h (mem_union_left _ (mem_product.mpr ⟨e,hy⟩))
  rcases D.casesW hx with hl | hr | ht
  · exact .inl ((Pod.vcase hl).resolve_left (fun hc => hn (mem_union_left _ hc)))
  · exact .inr (.inl ((Pod.vcase hr).resolve_left (fun hc => hn (mem_union_right _ hc))))
  · exact .inr (.inr ht)

private lemma distinctL {x y : Fin n} (hy : y ∈ W) (h : (y,x) ∉ D.extra f) :
    D.tag f y ≠ x := by
  intro e
  apply h
  exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨y,hy,Prod.ext rfl e⟩))

private lemma distinctR {x y : Fin n} (hy : y ∈ W) (h : (y,x) ∉ D.extra f) :
    D.mate (D.tag f y) ≠ x := by
  intro e
  apply h
  exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨y,hy,Prod.ext rfl e⟩))

private lemma pair_edge {i : Fin n} (hi : i ∈ D.L.I) :
    (D.mix H f).Adj i (D.mate i) :=
  D.mix_cross ⟨(D.tagL f hi).trans (D.tagR f hi).symm,
    .inl ⟨hi,.inl (D.matched hi)⟩⟩

private lemma to_left {i y : Fin n} (hi : i ∈ D.L.I) (hy : y ∈ D.T) (e : f y = i) :
    (D.mix H f).Adj i y :=
  D.mix_cross ⟨(D.tagL f hi).trans (e.symm.trans (D.tagT f hy).symm),
    .inl ⟨hi,.inr hy⟩⟩

private lemma to_right {i y : Fin n} (hi : i ∈ D.L.I) (hy : y ∈ D.T) (e : f y = i) :
    (D.mix H f).Adj (D.mate i) y :=
  D.mix_cross ⟨(D.tagR f hi).trans (e.symm.trans (D.tagT f hy).symm),
    .inr (.inl ⟨D.matched hi,.inr hy⟩)⟩

private lemma LR (ho : D.L.I ⊆ D.T.image f)
    {x y : Fin n} (hx : x ∈ D.L.I) (hy : y ∈ D.R.I)
    (hne : x ≠ y) (h : (y,x) ∉ D.extra f) : Pattern m (D.mix H f ⊔ edge x y) := by
  obtain ⟨i,hi,rfl⟩ := D.rep hy
  obtain ⟨z,hz,ez⟩ := mem_image.mp (ho hi)
  have ne := D.distinctL (D.right (D.R.isub hy)) h
  rw [D.tagR f hi] at ne
  apply Pod.other D.okL (fun a b he => Or.inl (D.mix_L a b he)) hx hi
    (Finset.disjoint_left.mp D.lr.symm (D.R.isub hy))
    (Finset.disjoint_left.mp D.lt.symm hz) ne (ins hne)
  · exact Or.inl (D.pair_edge hi)
  · exact Or.inl (D.to_left hi hz ez)
  · exact Or.inl (D.to_right hi hz ez)

private lemma LT {x y : Fin n} (hx : x ∈ D.L.I) (hy : y ∈ D.T) (hi : f y ∈ D.L.I)
    (hne : x ≠ y) (h : (y,x) ∉ D.extra f) : Pattern m (D.mix H f ⊔ edge x y) := by
  have ne := D.distinctL (D.last hy) h
  rw [D.tagT f hy] at ne
  apply Pod.other D.okL (fun a b he => Or.inl (D.mix_L a b he)) hx hi
    (Finset.disjoint_left.mp D.lt.symm hy)
    (Finset.disjoint_left.mp D.lr.symm (D.R.isub (D.matched hi))) ne (ins hne)
  · exact Or.inl (D.to_left hi hy rfl)
  · exact Or.inl (D.pair_edge hi)
  · exact Or.inl (D.to_right hi hy rfl).symm

private lemma RT {x y : Fin n} (hx : x ∈ D.R.I) (hy : y ∈ D.T) (hi : f y ∈ D.L.I)
    (hne : x ≠ y) (h : (y,x) ∉ D.extra f) : Pattern m (D.mix H f ⊔ edge x y) := by
  have ne := D.distinctR (D.last hy) h
  rw [D.tagT f hy] at ne
  apply Pod.other D.okR (fun a b he => Or.inl (D.mix_R a b he)) hx (D.matched hi)
    (Finset.disjoint_left.mp D.rt.symm hy)
    (Finset.disjoint_left.mp D.lr (D.L.isub hi)) ne (ins hne)
  · exact Or.inl (D.to_right hi hy rfl)
  · exact Or.inl (D.pair_edge hi).symm
  · exact Or.inl (D.to_left hi hy rfl).symm

private lemma blocks_mix (hb : Blocks m D.T H B) (hf : ∀ y ∈ D.T, f y ∈ D.L.I)
    (ho : D.L.I ⊆ D.T.image f) :
    Blocks m W (D.mix H f) (B ∪ D.extra f) := by
  intro x hx y hy ne ab ba
  have ax : (x,y) ∉ D.extra f := fun h => ab (mem_union_right _ h)
  have ay : (y,x) ∉ D.extra f := fun h => ba (mem_union_right _ h)
  rcases D.away hx hy ax with a|a|a <;> rcases D.away hy hx ay with b|b|b
  · exact Pod.same D.okL (fun i j h => Or.inl (D.mix_L i j h)) a b (ins ne)
  · exact D.LR ho a b ne ay
  · exact D.LT a b (hf y b) ne ay
  · exact pattern_flip (D.LR ho b a ne.symm ax)
  · exact Pod.same D.okR (fun i j h => Or.inl (D.mix_R i j h)) a b (ins ne)
  · exact D.RT a b (hf y b) ne ay
  · exact pattern_flip (D.LT b a (hf x a) ne.symm ax)
  · exact pattern_flip (D.RT b a (hf x a) ne.symm ax)
  · exact pattern_mono (sup_le_sup D.mix_old le_rfl)
      (hb x a y b ne (fun h => ab (mem_union_left _ h)) (fun h => ba (mem_union_left _ h)))
end Layer
end

/- Finding the two cores and the matching in the red layer -/
section
variable {n d a m : ℕ} {G : SimpleGraph (Fin n)}

private def Red (d a : ℕ) (G : SimpleGraph (Fin n)) :=
  Cut d a (fun A B => Disjoint A B) G.Adj

private lemma split_off {W : Finset (Fin n)} {s t : ℕ} (h : s + t ≤ W.card) :
    ∃ A B : Finset (Fin n), A ⊆ W ∧ B ⊆ W ∧ Disjoint A B ∧ A.card = s ∧ t ≤ B.card := by
  obtain ⟨A,ha,e⟩ := Finset.exists_subset_card_eq (s := W) (n := s) (by omega)
  exact ⟨A,W \ A,ha,sdiff_subset,Finset.disjoint_left.mpr
    (fun _ h h' => (mem_sdiff.mp h').2 h),e,by rw [card_sdiff_of_subset ha]; omega⟩

private lemma red_core (hr : Red d a G) (hd : 1 ≤ d) {b : ℕ} (hb : a ≤ b) (k : ℕ)
    (W : Finset (Fin n)) (hw : (d+1)^k * b ≤ W.card) :
    ∃ K U : Finset (Fin n), K ⊆ W ∧ U ⊆ W ∧ K.card = k ∧ b ≤ U.card ∧
      Complete G K ∧ ∀ y ∈ U, Sees G y K := by
  induction k generalizing W with
  | zero =>
    refine ⟨∅,W,empty_subset _,Subset.rfl,rfl,by simpa using hw,?_,?_⟩ <;>
      simp [Complete, Sees]
  | succ k ih =>
    let z := (d+1)^k*b
    have hz : a ≤ z := hb.trans (Nat.le_mul_of_pos_left b (by positivity))
    have hw' : z+d*z ≤ W.card := by
      unfold z
      rw [pow_succ',Nat.add_mul,one_mul, Nat.add_mul, Nat.mul_assoc] at hw
      omega
    obtain ⟨A,B,ha,hb',hab,hac,hbc⟩ := split_off hw'
    obtain ⟨x,hx,hx'⟩ := hr A B hab (by omega)
      ((hz.trans (Nat.le_mul_of_pos_left z hd)).trans hbc)
    let Z := B.filter (G.Adj x)
    have cz : z ≤ Z.card := Nat.le_of_mul_le_mul_left (hbc.trans hx') hd
    obtain ⟨K,U,hk,hu,ck,cu,cl,hsees⟩ := ih Z cz
    have conn (y : Fin n) (hy : y ∈ Z) : G.Adj x y := (mem_filter.mp hy).2
    have xk : x ∉ K := fun hh => (conn x (hk hh)).ne rfl
    have zw : Z ⊆ W := (filter_subset _ _).trans hb'
    refine ⟨insert x K,U,insert_subset (ha hx) (hk.trans zw),hu.trans zw,
      by rw [card_insert_of_notMem xk,ck],cu,?_,?_⟩
    · intro i hi j hj ne
      rcases mem_insert.mp hi with rfl|ui <;> rcases mem_insert.mp hj with rfl|uj
      · contradiction
      · exact conn _ (hk uj)
      · exact (conn _ (hk ui)).symm
      · exact cl _ ui _ uj ne
    · intro y hy i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact (conn _ (hu hy)).symm
      · exact hsees y hy _ hi

private lemma red_pair (hr : Red d a G) (ha : 0 < a)
    (U : Finset (Fin n)) (hu : a+a ≤ U.card) :
    ∃ x ∈ U, ∃ y ∈ U, G.Adj x y := by
  obtain ⟨A,B,hA,hB,hd,hc,hb⟩ := split_off hu
  obtain ⟨x,hx,he⟩ := hr A B hd hc.ge hb
  have pos : 0 < degreeTo G.Adj x B := by
    by_contra! h
    rw [show degreeTo G.Adj x B = 0 by omega,mul_zero] at he
    omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact ⟨x,hA hx,y,hB (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩

private lemma red_matching (hr : Red d a G) (ha : 0 < a)
    (s : ℕ) (U : Finset (Fin n)) (hu : 2*(s+a) ≤ U.card) :
    ∃ (I : Finset (Fin n)) (f : Fin n → Fin n), I ⊆ U ∧ I.image f ⊆ U ∧
      I.card = s ∧ Set.InjOn f ↑I ∧ Disjoint I (I.image f) ∧ ∀ i ∈ I, G.Adj i (f i) := by
  induction s generalizing U with
  | zero => exact ⟨∅,id,by simp⟩
  | succ s ih =>
    obtain ⟨x,hx,y,hy,hxy⟩ := red_pair hr ha U (by omega)
    let V := (U.erase x).erase y
    have cv : 2*(s+a) ≤ V.card := by
      unfold V
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.ne.symm,hy⟩), card_erase_of_mem hx]
      omega
    obtain ⟨I,f,hi,hj,hc,hin,hd,he⟩ := ih V cv
    have sub : V ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
    have nx : x ∉ V := fun h => notMem_erase _ _ (mem_erase.mp h).2
    have ny : y ∉ V := notMem_erase _ _
    have hxi : x ∉ I := fun h => nx (hi h)
    let g (i : Fin n) := if i=x then y else f i
    have gx : g x = y := if_pos rfl
    have gi (i : Fin n) (h : i ∈ I) : g i = f i :=
      if_neg (fun e : i=x => hxi (e ▸ h))
    have img : (insert x I).image g = insert y (I.image f) := by
      rw [image_insert, gx, image_congr gi]
    have hyj : y ∉ I.image f := fun h => ny (hj h)
    refine ⟨insert x I,g,insert_subset hx (hi.trans sub),by rw [img]; exact insert_subset hy (hj.trans sub),
      by rw [card_insert_of_notMem hxi,hc],?_,?_,?_⟩
    · have eq : ((insert x I).image g).card = (insert x I).card := by
        rw [img,card_insert_of_notMem hyj,card_insert_of_notMem hxi,card_image_of_injOn hin]
      exact card_image_iff.mp eq
    · rw [img]
      apply Finset.disjoint_left.mpr
      intro i hii hij
      rcases mem_insert.mp hii with rfl|hii <;> rcases mem_insert.mp hij with h|h
      · exact hxy.ne h
      · exact nx (hj h)
      · exact ny (h ▸ hi hii)
      · exact Finset.disjoint_left.mp hd hii h
    · intro i h
      rcases mem_insert.mp h with rfl|h
      · rwa [gx]
      · rw [gi i h]
        exact he i h

private lemma make_layer (hr : Red d a G) (hd : 1 ≤ d) (ha : 0 < a)
    (s : ℕ) (W : Finset (Fin n))
    (hw : (d+1)^(2*(m+5)) * (2*(s+a)) ≤ W.card) :
    ∃ D : Layer m G W, D.L.I.card = s := by
  obtain ⟨Q,U,qw,uw,cq,cu,cl,see⟩ := red_core hr hd (show a ≤ 2*(s+a) by omega)
    (2*(m+5)) W hw
  obtain ⟨I,f,iu,ju,ci,fi,ij,hit⟩ := red_matching hr ha s U cu
  let J := I.image f
  obtain ⟨A,aq,ac⟩ := exists_subset_card_eq (s := Q) (n := m+5) (by omega)
  let B := Q \ A
  have bq : B ⊆ Q := sdiff_subset
  have bc : B.card = m+5 := by unfold B; rw [card_sdiff_of_subset aq]; omega
  have ab : Disjoint A B := by
    exact Finset.disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp hj).2 hi)
  obtain ⟨K,ka,ck⟩ := exists_subset_card_eq (s := A) (n := m+3) (by omega)
  obtain ⟨P,pb,cp⟩ := exists_subset_card_eq (s := B) (n := m+3) (by omega)
  have uq : Disjoint U Q :=
    Finset.disjoint_left.mpr fun x hx hx' => (see x hx x hx').ne rfl
  let L : Pod n := ⟨A,K,I⟩
  let R : Pod n := ⟨B,P,J⟩
  have hl : L.OK m G := ⟨ac,ck,ka,uq.mono iu aq,
    fun x hx y hy => cl x (aq hx) y (aq hy),
    fun x hx y hy => see x (iu hx) y (aq (ka hy))⟩
  have hr' : R.OK m G := ⟨bc,cp,pb,uq.mono ju bq,
    fun x hx y hy => cl x (bq hx) y (bq hy),
    fun x hx y hy => see x (ju hx) y (bq (pb hy))⟩
  have dis : Disjoint L.V R.V := by
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨ab,uq.symm.mono aq ju⟩,
       Finset.disjoint_union_right.mpr ⟨uq.mono iu bq,ij⟩⟩
  let T := W \ (L.V ∪ R.V)
  have sub : L.V ∪ R.V ⊆ W :=
    union_subset (union_subset (aq.trans qw) (iu.trans uw))
      (union_subset (bq.trans qw) (ju.trans uw))
  have dt : Disjoint (L.V ∪ R.V) T :=
    Finset.disjoint_left.mpr fun i h h' => (mem_sdiff.mp h').2 h
  have all : W = L.V ∪ R.V ∪ T := by
    unfold T
    exact (Finset.union_sdiff_of_subset sub).symm
  exact ⟨⟨L,R,T,f,hl,hr',dis,(Finset.disjoint_union_left.mp dt).1,
    (Finset.disjoint_union_left.mp dt).2,all,fi,rfl,hit⟩,ci⟩
end

/- The terminal partition and arithmetic bounds for one recursive level -/
section
variable {n m d L K h : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}

private lemma init_colors (W : Finset (Fin n)) (L : ℕ) (hl : 0 < L) :
    ∃ c : Fin n → Fin n, (∀ x ∈ W, c x ∈ W) ∧
      (W.image c).card ≤ L ∧ ∀ i, (fiber W c i).card ≤ W.card / L + 1 := by
  let e := Finset.equivFinOfCardEq (show W.card = W.card from rfl)
  let idx (x : Fin n) := if hx : x ∈ W then (e ⟨x,hx⟩).val else 0
  have ei (x : Fin n) (hx : x ∈ W) : idx x = (e ⟨x,hx⟩).val := dif_pos hx
  have il (x : Fin n) (hx : x ∈ W) : idx x < W.card := by
    rw [ei _ hx]
    exact Fin.isLt _
  have ij : Set.InjOn idx ↑W := by
    intro x hx y hy eq
    rw [ei x hx,ei y hy] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  let c (x : Fin n) := if hx : x ∈ W then
      (e.symm ⟨idx x % L,lt_of_le_of_lt (Nat.mod_le _ _) (il x hx)⟩).val else x
  have cw (x : Fin n) (hx : x ∈ W) : c x ∈ W := by
    simp only [c,dif_pos hx]
    exact Subtype.property _
  have ec (x : Fin n) (hx : x ∈ W) : idx (c x) = idx x % L := by
    rw [ei _ (cw x hx)]
    simp [c,hx]
  refine ⟨c,cw,?_,?_⟩
  · rw [← card_range L]
    apply card_le_card_of_injOn idx
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [mem_coe, mem_range, ec _ hy]
      exact Nat.mod_lt _ hl
    · apply ij.mono
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact cw y hy
  · intro i
    rw [← card_range (W.card/L + 1)]
    apply card_le_card_of_injOn (fun x => idx x / L)
    · intro x hx
      have ht := il x (mem_filter.mp hx).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht.le))
    · intro x hx y hy eq
      obtain ⟨xw,xc⟩ := mem_filter.mp hx
      obtain ⟨yw,yc⟩ := mem_filter.mp hy
      have me : idx x % L = idx y % L := by rw [← ec x xw,← ec y yw,xc,yc]
      apply ij xw yw
      change idx x / L = idx y / L at eq
      have h1 := Nat.mod_add_div (idx x) L
      rw [me,eq,Nat.mod_add_div] at h1
      exact h1.symm

private def expense (m L : ℕ) := (2*(m+5)+2)*L

private def Built (m L K h : ℕ) (W : Finset (Fin n)) (G : SimpleGraph (Fin n)) :=
  ∃ (H : SimpleGraph (Fin n)) (c : Fin n → Fin n) (B : Finset (Fin n × Fin n)),
    H ≤ G ∧ Frame m W H c ∧ Blocks m W H B ∧
    (∀ i, (fiber W c i).card ≤ W.card/L + (m+5)) ∧
    4*h*(W.image c).card ≤ W.card + 4*h*L ∧
    B.card ≤ expense m L * W.card + (K*h)*(K*h)

private lemma base_case (m : ℕ) (hl : 0 < L) (hw : W.card < K*h) : Built m L K h W G := by
  obtain ⟨c,cw,cc,cf⟩ := init_colors W L hl
  refine ⟨⊥, c, W ×ˢ W,bot_le,?_,?_,?_,?_,?_⟩
  · refine ⟨?_,cw,?_,?_,?_⟩
    · exact fun _ _ he => he.elim
    · exact fun _ _ _ _ _ _ he => he.elim
    · intro i
      exact ⟨∅,by simp,fun _ _ _ _ _ _ he => he.elim⟩
    · exact fun _ _ _ _ _ _ _ _ he => he.elim
  · exact fun _ hx _ hy _ he => (he (mem_product.mpr ⟨hx,hy⟩)).elim
  · intro i
    have := cf i
    omega
  · exact (Nat.mul_le_mul_left (4*h) cc).trans (Nat.le_add_left _ _)
  · rw [card_product]
    exact (Nat.mul_le_mul hw.le hw.le).trans (Nat.le_add_left _ _)

private def scale (m d : ℕ) := 4*((d+1)^(2*(m+5))) + d + 5

private def cutoff (m d L : ℕ) := L * (L*(m+6+d) + d*(d+1) + 4)

private lemma lower_size {s N : ℕ} (hl : 0 < L) (hh : 1 ≤ h)
    (hw : cutoff m d L * h ≤ N) (e : s=N/L) :
    L*(m+6+d*h) ≤ s ∧ d*(d*h+h) ≤ s ∧ 4*h ≤ s := by
  have le : (L*(m+6+d) + d*(d+1) + 4)*h ≤ s := by
    rw [e,Nat.le_div_iff_mul_le hl]
    unfold cutoff at hw
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hw
  have f : L*(m+6+d*h) ≤ L*(m+6+d)*h := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hh) _
  have eq : d*(d*h+h) = d*(d+1)*h := by ring
  rw [eq]
  rw [add_mul,add_mul] at le
  omega

private lemma obtain_level (hr : Red d (d*h) G) (hd : 4 ≤ d)
    (hh : 1 ≤ h) (hl : L = scale m d) (hk : K = cutoff m d L)
    (hw : K*h ≤ W.card) : ∃ D : Layer m G W, D.L.I.card = W.card / L := by
  have l : 0 < L := by rw [hl,scale]; omega
  rw [hk] at hw
  let s := W.card/L
  have hs := lower_size l hh hw (show s=W.card/L from rfl)
  apply make_layer hr (by omega) (by positivity)
  change (d+1)^(2*(m+5)) * (2*(s+d*h)) ≤ W.card
  have dh : d*h ≤ s := by
    have hc : d*h ≤ d*(d*h+h) :=
      (Nat.le_mul_of_pos_left (d*h) (show 0 < d by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    exact hc.trans hs.2.1
  have ml : (d+1)^(2*(m+5))*4 ≤ L := by rw [hl, scale,mul_comm]; omega
  calc
    _ ≤ (d+1)^(2*(m+5)) * (4*s) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ L*s := by rw [← mul_assoc]; exact Nat.mul_le_mul_right s ml
    _ ≤ _ := Nat.mul_div_le _ _

private lemma layer_bounds (D : Layer m G W) (hd : 4 ≤ d) (hh : 1 ≤ h)
    (hl : L = scale m d) (hk : K = cutoff m d L) (hw : K*h ≤ W.card)
    (es : D.L.I.card = W.card / L) :
    4*h ≤ D.L.I.card ∧ d*(d*h+h) ≤ D.L.I.card ∧ d*D.L.I.card ≤ D.T.card ∧
      D.T.card/L+(m+5)+d*h ≤ D.L.I.card ∧ D.T.card < W.card ∧
      expense m L * D.T.card + (2*(m+5)+2)*W.card ≤ expense m L * W.card := by
  let s := D.L.I.card
  let t := D.T.card
  have big : d+5 ≤ L := by rw [hl,scale]; omega
  have l : 0 < L := by omega
  rw [hk] at hw
  obtain ⟨low,ld,lh⟩ := lower_size l hh hw es
  have size : W.card = t + 2*(s+(m+5)) := D.size
  have le : L*s ≤ W.card := by rw [show s=W.card/L from es]; exact Nat.mul_div_le _ _
  have gt : W.card < L*(s+1) := by rw [show s=W.card/L from es]; exact Nat.lt_mul_div_succ _ l
  have hs : m+6+d*h ≤ s := (Nat.le_mul_of_pos_left _ l).trans low
  have dt : d*s ≤ t := by
    have p := (Nat.mul_le_mul_right s big).trans le
    rw [add_mul] at p
    omega
  have gap : t / L + (m+5) + d*h ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ l
    rw [mul_add,mul_add]
    have hh' := Nat.mul_div_le t L
    have low' : L*(m+5) + L + L*(d*h) ≤ s := by
      calc
        _ = L*(m+6+d*h) := by ring
        _ ≤ _ := low
    rw [mul_add,mul_one] at gt
    omega
  refine ⟨lh,ld,dt,gap,by omega,?_⟩
  have lt : W.card ≤ L*(2*(s+(m+5))) := gt.le.trans (Nat.mul_le_mul_left L (by omega))
  calc
    _ ≤ expense m L * t + (2*(m+5)+2)*(L*(2*(s+(m+5)))) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _
    _ = expense m L * (t+2*(s+(m+5))) := by unfold expense; ring
    _ = expense m L * W.card := congrArg (expense m L * ·) size.symm

private lemma few_labels (T : Finset (Fin n)) (c : Fin n → Fin n)
    (hn : n ≤ h*h) (hh : 1 ≤ h) (hl : 4*L ≤ h)
    (hc : 4*h*(T.image c).card ≤ T.card + 4*h*L) : (T.image c).card < h := by
  have h1 := (card_finset_fin_le T).trans hn
  have h2 : 4*h*L ≤ h*h := by
    rw [show 4*h*L = h*(4*L) by ring]
    gcongr
  apply Nat.lt_of_mul_lt_mul_left (a := 4*h)
  nlinarith
end

/- Attaching a level and summing failure probabilities over the recursion -/
section
variable {n m d L K h : ℕ} {G Blue : SimpleGraph (Fin n)} {W : Finset (Fin n)}

private lemma attach_level (D : Layer m G W) (hd : 4 ≤ d) (hh : 1 ≤ h)
    (hn : n ≤ h*h) (hl : L = scale m d) (hl' : 4*L ≤ h) (hk : K = cutoff m d L)
    (hw : K*h ≤ W.card) (es : D.L.I.card = W.card / L)
    (bt : Built m L K h D.T (G ⊔ Blue))
    (lists : GoodLists d (d*h) D.T D.L.I (D.compatible Blue)) :
    Built m L K h W (G ⊔ Blue) := by
  obtain ⟨hbig,hrow,ht,hgap,hlt,hex⟩ := layer_bounds D hd hh hl hk hw es
  obtain ⟨H,c,B,hle,fr,hb,hfib,hnc,hbc⟩ := bt
  obtain ⟨C,l,r,M,eq⟩ := D.mark_exists fr
  have ei : D.T.image C = D.T.image c := image_congr eq
  have ef (i : Fin n) : fiber D.T C i = fiber D.T c i := by
    exact filter_congr fun x hx => by rw [eq x hx]
  rw [← ei] at hnc
  have small := few_labels D.T C hn hh hl' hnc
  have ft := fr.relabel eq
  have cap (i : Fin n) : (fiber D.T C i).card + d*h ≤ D.L.I.card := by
    rw [ef i]
    exact (Nat.add_le_add_right (hfib i) _).trans hgap
  have enough : d*(d*h+(D.T.image C).card) ≤ D.L.I.card :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left small.le _)).trans hrow
  have less : d*(D.T.image C).card < d*h := Nat.mul_lt_mul_of_pos_left small (by omega)
  obtain ⟨f,proper,onto⟩ := assign_onto lists ft.sep cap enough less ht (by omega)
  refine ⟨D.mix H f, C, B ∪ D.extra f,D.mix_le proper hle,M.frame ft proper,
    D.blocks_mix hb (fun y hy => (proper.1 y hy).1) onto,?_,?_,?_⟩
  · apply M.fibers (by rw [es])
    intro i
    rw [ef i]
    exact (hfib i).trans (Nat.add_le_add_right (Nat.div_le_div_right hlt.le) _)
  · have count := Nat.mul_le_mul_left (4*h) M.count
    rw [mul_add] at count
    have sz := D.size
    omega
  · have he := D.extra_size (f := f)
    apply (card_union_le _ _).trans
    omega

private lemma layer_trials (D : Layer m G W)
    (A B : Finset (Fin n)) (ha : A ⊆ D.T) (hb : B ⊆ D.L.I) :
    Trials A B 2 (fun X => D.compatible (draw X)) := by
  apply trials_many A B D.pair
  · intro i hi
    exact card_eq_two.mpr ⟨i,D.mate i,(D.hit _ (hb hi)).ne,rfl⟩
  · exact fun i hi => (D.pair_last (hb hi)).mono_left ha
  · exact fun i hi j hj ne => D.pair_disj (hb hi) (hb hj) ne

private lemma build_risk {q r : ℝ} (hc : Calibrated q r d) (hh : 1 ≤ h)
    (hn : n ≤ h*h) (hl : L = scale m d) (hl' : 4*L ≤ h) (hk : K = cutoff m d L)
    (hr : Red d (d*h) G) (W : Finset (Fin n)) :
    risk (allEdges n) q (fun Y => Built m L K h W (G ⊔ draw Y)) ≤
      W.card * ((2*(n:ℝ)+1)*r^h) := by
  have ⟨hq,h1,rp,_,_,_,hd⟩ := hc
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases large : K*h ≤ W.card
    · obtain ⟨D,es⟩ := obtain_level hr hd hh hl hk large
      obtain ⟨hbig,_,ht,_,hlt,_⟩ := layer_bounds D hd hh hl hk large es
      have htail := ih D.T (Finset.ssubset_iff_subset_ne.mpr
        ⟨D.last,fun e => hlt.ne (congrArg Finset.card e)⟩)
      have hti : h ≤ D.T.card := by
        exact (show h ≤ D.L.I.card by omega).trans
          ((Nat.le_mul_of_pos_left _ (show 0 < d by omega)).trans ht)
      have hlist := risk_lists hc hh hn (T := D.T) (I := D.L.I)
        (R := fun Y => D.compatible (draw Y)) (by omega) hti (layer_trials D)
      apply le_trans (risk_pair hq h1 (P := fun Y => Built m L K h D.T (G ⊔ draw Y))
        (Q := fun Y => GoodLists d (d*h) D.T D.L.I (D.compatible (draw Y)))
        (fun Y => attach_level D hd hh hn hl hl' hk large es))
      apply (add_le_add htail hlist).trans
      rw [← add_one_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hlt
    · have l : 0 < L := by rw [hl,scale]; omega
      have gu (Y : Finset (Sym2 (Fin n))) : Built m L K h W (G ⊔ draw Y) :=
        base_case m l (Nat.lt_of_not_ge large)
      unfold risk
      simp only [if_pos (gu _),avg_const]
      positivity
end

/- The exception graph, choice of constants, and convergence to one -/
section
variable {n k m d L K h : ℕ} {p q r : ℝ}

private def cost (m L K : ℕ) := expense m L + 4*K*K

private def Event (m : ℕ) (F : SimpleGraph (Fin k)) (C n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∃ S B : SimpleGraph (Fin n), S ≤ G ∧ ¬ IsContained F S ∧ B.edgeSet.ncard ≤ C*n ∧
    ∀ x y, G.Adj x y → ¬ B.Adj x y → Display m (S ⊔ edge x y)}

private lemma event_of_built {F : SimpleGraph (Fin k)} (iso : F ≃g shape m)
    {G : SimpleGraph (Fin n)} (hh : h*h ≤ 4*n)
    (hb : Built m L K h Finset.univ G) : G ∈ Event m F (cost m L K) n := by
  obtain ⟨H,c,B,hle,fr,blk,_,_,hc⟩ := hb
  let Z := B.image (fun z => s(z.1,z.2))
  let E := draw Z
  have he : E.edgeSet.ncard ≤ B.card := by
    rw [Set.ncard_eq_toFinset_card' _]
    apply le_trans _ (show Z.card ≤ B.card from card_image_le)
    apply card_le_card
    intro e h
    rw [Set.mem_toFinset] at h
    unfold E draw at h
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h
    exact h.1
  have bound : B.card ≤ cost m L K * n := by
    rw [card_univ,Fintype.card_fin] at hc
    calc
      _ ≤ expense m L * n + (K*h)*(K*h) := hc
      _ = expense m L * n + (K*K)*(h*h) := by ring
      _ ≤ expense m L * n + (K*K)*(4*n) := by gcongr
      _ = _ := by unfold cost; ring
  refine ⟨H,E,hle,?_,he.trans bound,?_⟩
  · intro h
    exact free_of_partition fr.withinW fr.four fr.sep fr.cov (iso.symm.isContained.trans h)
  · intro x y hxy hn
    apply display_of_pattern
    apply blk x (mem_univ _) y (mem_univ _) hxy.ne
    · intro h
      exact hn ⟨mem_image.mpr ⟨(x,y),h,rfl⟩,hxy.ne⟩
    · intro h
      exact hn ⟨mem_image.mpr ⟨(y,x),h,Sym2.eq_swap⟩,hxy.ne⟩

private lemma event_risk {F : SimpleGraph (Fin k)} (iso : F ≃g shape m)
    (hc : Calibrated q r d) (hh : 1 ≤ h) (hn : n ≤ h*h) (hn' : h*h ≤ 4*n)
    (hl : L = scale m d) (hl' : 4*L ≤ h) (hk : K = cutoff m d L) :
    risk (allEdges n) (1-(1-q)^2) (fun X => draw X ∈ Event m F (cost m L K) n)
        ≤ r^h + (n:ℝ)*((2*n+1)*r^h) := by
  have ⟨hq,hq',hr,_⟩ := hc
  apply risk_union hq hq' (fun G => G ∈ Event m F (cost m L K) n)
    (fun X => Red d (d*h) (draw X))
  · exact risk_cut hc (b := 1) (by decide) hh hn (P := fun A B => Disjoint A B)
      (R := fun X => (draw X).Adj) trials_single
  · intro X hx
    have h := build_risk hc hh hn hl hl' hk hx Finset.univ
    rw [card_univ,Fintype.card_fin] at h
    apply le_trans _ h
    apply risk_impl hq hq'
    exact fun Y hb => event_of_built iso hn' hb
  · positivity

private lemma calibrate (hp : 0 < p) (hp' : p < 1) :
    ∃ q r d, p = 1-(1-q)^2 ∧ Calibrated q r d := by
  let q := 1 - Real.sqrt (1-p)
  have sq : (Real.sqrt (1-p))^2 = 1-p := Real.sq_sqrt (by linarith)
  have hq : 0 < q := by unfold q; nlinarith
  have h1 : q ≤ 1 := sub_le_self 1 (Real.sqrt_nonneg _)
  let r := 1 - q^2 / 4
  have hr : 0 < r := by unfold r; nlinarith
  have hr' : r < 1 := by unfold r; nlinarith
  have hdec : 1-q^2/2 ≤ r^2 := by unfold r; nlinarith [sq_nonneg (q^2)]
  have he : ∀ᶠ d : ℕ in atTop, r^d < 1/2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨d,hdr,h4⟩ := (he.and (eventually_ge_atTop 4)).exists
  refine ⟨q,r,d,?_,hq.le,h1,hr,hr',by linarith,hdec,h4⟩
  unfold q
  rw [sub_sub_cancel, sq]
  ring

private def heightOf (n : ℕ) := n.sqrt+1

private lemma height_grows : Tendsto heightOf atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (b*b)] with n hn
  have h := Nat.lt_succ_sqrt n
  change n < heightOf n * heightOf n at h
  by_contra! ht
  exact h.not_ge ((Nat.mul_le_mul ht.le ht.le).trans hn)

private lemma height_bounds (hn : 1 ≤ n) :
    1 ≤ heightOf n ∧ n ≤ heightOf n * heightOf n ∧ heightOf n * heightOf n ≤ 4*n := by
  refine ⟨Nat.succ_pos _,(Nat.lt_succ_sqrt n).le,?_⟩
  unfold heightOf
  have hl := Nat.sqrt_le n
  have h := Nat.le_mul_self n.sqrt
  nlinarith

private lemma event_limit {F : SimpleGraph (Fin k)} (iso : F ≃g shape m)
    (hc : Calibrated q r d) (hl : L = scale m d) (hk : K = cutoff m d L)
    (hp : 0 < p) (hp' : p < 1) (he : p = 1-(1-q)^2) :
    Tendsto (fun n => prob n p (Event m F (cost m L K) n)) atTop (nhds 1) := by
  have hr := hc.2.2.1
  have hr1 := hc.2.2.2.1
  let R (n : ℕ) := risk (allEdges n) p (fun X => draw X ∈ Event m F (cost m L K) n)
  have hlim : Tendsto (fun n => 4*((heightOf n:ℝ)^4 * r^(heightOf n))) atTop (nhds 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hr.le hr1).comp height_grows).const_mul (4:ℝ)
  have hz : Tendsto R atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun n => risk_nonneg _ hp.le hp'.le _
    filter_upwards [height_grows.eventually (eventually_ge_atTop (4*L)),eventually_ge_atTop 1]
      with n hL hn
    obtain ⟨hh,hn1,hn2⟩ := height_bounds hn
    unfold R
    rw [he]
    apply (event_risk iso hc hh hn1 hn2 hl hL hk).trans
    have u : (n:ℝ) ≤ (heightOf n:ℝ) * heightOf n := by exact_mod_cast hn1
    have un : (1:ℝ) ≤ n := by exact_mod_cast hn
    have v : (n:ℝ)^2 ≤ (heightOf n:ℝ)^4 := by
      rw [show (heightOf n:ℝ)^4 = ((heightOf n:ℝ)*heightOf n)^2 by ring]
      gcongr
    calc
      _ = (1 + (n:ℝ)*(2*n+1)) * r^(heightOf n) := by ring
      _ ≤ (4 * (heightOf n:ℝ)^4) * r^(heightOf n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      _ = _ := by ring
  have hsub := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at hsub
  exact hsub.congr (fun n => (prob_risk _ _ _).symm)
end

theorem first_step : ∀ (k m : ℕ) (F : SimpleGraph (Fin k)), Nonempty (F ≃g SimpleGraph.fromRel (fun i j : Fin (m+7) =>
        i.val < j.val ∧ ((4 ≤ j.val ∧ (i.val < 2 ∨ 4 ≤ i.val)) ∨
          (j.val = 2 ∧ i.val ≤ 1) ∨ (j.val = 3 ∧ (i.val = 0 ∨ i.val = 2))))) →
    ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℕ, Tendsto
      (fun n : ℕ => prob n p {G | ∃ (S B : SimpleGraph (Fin n)), S ≤ G ∧ ¬ SimpleGraph.IsContained F S ∧
          B.edgeSet.ncard ≤ C*n ∧ ∀ x y, G.Adj x y → ¬ B.Adj x y →
            let T := S ⊔ SimpleGraph.edge x y
          ∃ f : Fin (m+7) ↪ Fin n,
            (∀ i j, 4 ≤ i.val → 4 ≤ j.val → i ≠ j → T.Adj (f i) (f j)) ∧
            (∀ i, 4 ≤ i.val → T.Adj (f 0) (f i)) ∧
            (∀ i, 4 ≤ i.val → T.Adj (f 1) (f i)) ∧
            T.Adj (f 0) (f 2) ∧ T.Adj (f 1) (f 2) ∧
            T.Adj (f 0) (f 3) ∧ T.Adj (f 2) (f 3)}) atTop (nhds 1) := by
  intro k m F hF p hp hp'
  obtain ⟨iso⟩ := hF
  obtain ⟨q,r,d,he,hc⟩ := calibrate hp hp'
  let L := scale m d
  let K := cutoff m d L
  exact ⟨cost m L K,event_limit (m := m) (L := L) (K := K) iso hc rfl rfl hp hp' he⟩

end
end PairLevels

theorem OMA.solution : OMA.R_arxiv_2303_12046_R1.H1 := PairLevels.first_step
