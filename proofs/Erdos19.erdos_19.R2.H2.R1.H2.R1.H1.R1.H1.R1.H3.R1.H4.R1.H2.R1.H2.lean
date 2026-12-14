import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib.Combinatorics.Hall.Basic
/-! Proof of H2.R1.H2 (`|Z(S')| = 0`). -/
section
open Finset
open scoped Classical
namespace E19H4
abbrev Block := Finset (Fin 13)
abbrev Space := Finset Block
structure IsLinSpace (L : Space) : Prop where
 hcard : ∀ a ∈ L, 2 ≤ a.card
 hinter : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
 hcover : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
def IsProper (S : Space) (k : ℕ) (c : Block → Fin k) : Prop :=
 ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b
def Colorable (S : Space) (k : ℕ) : Prop :=
 ∃ c : Block → Fin k, IsProper S k c
def inc (S : Space) (v : Fin 13) : Space := S.filter (fun b => v ∈ b)
def deg (S : Space) (v : Fin 13) : ℕ := (inc S v).card
def bdeg (S : Space) (a : Block) : ℕ :=
 ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
def L3 (L : Space) : Space := L.filter (fun b => 3 ≤ b.card)
def E2 (L : Space) : Space := L.filter (fun b => b.card = 2)
lemma unique_block_of_pair {L : Space} (hL : IsLinSpace L) {i j : Fin 13} (hij : i ≠ j)
   {a b : Block} (ha : a ∈ L) (hb : b ∈ L)
   (hai : i ∈ a) (haj : j ∈ a) (hbi : i ∈ b) (hbj : j ∈ b) : a = b := by
 by_contra hne
 have h1 := hL.hinter a ha b hb hne
 have hsub : ({i, j} : Block) ⊆ a ∩ b := by
   intro x hx
   simp only [mem_insert, mem_singleton] at hx
   rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
 have h2 : 2 ≤ (a ∩ b).card := by
   have : ({i, j} : Block).card = 2 := card_pair hij
   exact this ▸ card_le_card hsub
 omega
lemma pair_eq_block_of_card_le_one {S : Space}
   (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
   {i j : Fin 13} (hij : i ≠ j) {a b : Block} (ha : a ∈ S) (hb : b ∈ S)
   (hai : i ∈ a) (haj : j ∈ a) (hbi : i ∈ b) (hbj : j ∈ b) : a = b := by
 by_contra hne
 have h1 := hinter a ha b hb hne
 have hsub : ({i, j} : Block) ⊆ a ∩ b := by
   intro x hx
   simp only [mem_insert, mem_singleton] at hx
   rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
 have h2 : 2 ≤ (a ∩ b).card := by
   have : ({i, j} : Block).card = 2 := card_pair hij
   exact this ▸ card_le_card hsub
 omega
lemma biUnion_inc_erase {L : Space} (hL : IsLinSpace L) (v : Fin 13) :
   (inc L v).biUnion (fun b => b.erase v) = univ.erase v := by
 ext w
 simp only [mem_biUnion, inc, mem_filter, mem_erase, mem_univ, and_true]
 constructor
 · rintro ⟨b, ⟨_, _⟩, hwv, _⟩
   exact hwv
 · intro hwv
   obtain ⟨e, heL, hve, hwe⟩ := hL.hcover v w hwv.symm
   exact ⟨e, ⟨heL, hve⟩, hwv, hwe⟩
lemma pairwiseDisjoint_inc_erase {S : Space}
   (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
   Set.PairwiseDisjoint (inc S v : Set Block) (fun b => b.erase v) := by
 intro a ha b hb hne
 dsimp only [Function.onFun]
 rw [Finset.disjoint_left]
 intro w hwa hwb
 simp only [mem_coe, inc, mem_filter] at ha hb
 rw [mem_erase] at hwa hwb
 exact hne (pair_eq_block_of_card_le_one hinter hwa.1.symm ha.1 hb.1 ha.2 hwa.2 hb.2 hwb.2)
lemma sum_inc_card_sub_one_eq_12 {L : Space} (hL : IsLinSpace L) (v : Fin 13) :
   ∑ b ∈ inc L v, (b.card - 1) = 12 := by
 have h1 : ∑ b ∈ inc L v, (b.erase v).card = ((inc L v).biUnion (fun b => b.erase v)).card :=
   (card_biUnion (pairwiseDisjoint_inc_erase hL.hinter v)).symm
 rw [biUnion_inc_erase hL v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h1
 have h2 : ∀ b ∈ inc L v, (b.erase v).card = b.card - 1 := fun b hb =>
   card_erase_of_mem (mem_filter.mp hb).2
 rw [sum_congr rfl h2] at h1
 exact h1
lemma sum_inc_card_sub_one_le_12 {S : Space}
   (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
   ∑ b ∈ inc S v, (b.card - 1) ≤ 12 := by
 have h1 : ∑ b ∈ inc S v, (b.erase v).card = ((inc S v).biUnion (fun b => b.erase v)).card :=
   (card_biUnion (pairwiseDisjoint_inc_erase hinter v)).symm
 have h2 : ∀ b ∈ inc S v, (b.erase v).card = b.card - 1 := fun b hb =>
   card_erase_of_mem (mem_filter.mp hb).2
 rw [sum_congr rfl h2] at h1
 rw [h1]
 have hsub : (inc S v).biUnion (fun b => b.erase v) ⊆ univ.erase v := by
   intro w hw
   rw [mem_biUnion] at hw
   obtain ⟨b, _, hwb⟩ := hw
   exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, mem_univ w⟩
 calc ((inc S v).biUnion (fun b => b.erase v)).card
     ≤ (univ.erase v).card := card_le_card hsub
   _ = 12 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
lemma sum_pairs_eq_156 {L : Space} (hL : IsLinSpace L) :
   ∑ b ∈ L, b.card * (b.card - 1) = 156 := by
 have h1 : ∑ v : Fin 13, ∑ b ∈ inc L v, (b.card - 1) = 156 := by
   simp_rw [sum_inc_card_sub_one_eq_12 hL]
   simp
 rw [← h1]
 trans ∑ v : Fin 13, ∑ b ∈ L, (if v ∈ b then b.card - 1 else 0)
 · rw [sum_comm]
   refine sum_congr rfl fun b _ => ?_
   rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
 · refine sum_congr rfl fun v _ => ?_
   rw [inc, sum_filter]
lemma sum_pairs_sub_le_156 {S : Space}
   (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) :
   ∑ b ∈ S, b.card * (b.card - 1) ≤ 156 := by
 have h1 : ∑ v : Fin 13, ∑ b ∈ inc S v, (b.card - 1) ≤ 156 := by
   calc ∑ v : Fin 13, ∑ b ∈ inc S v, (b.card - 1)
       ≤ ∑ _v : Fin 13, 12 := sum_le_sum fun v _ => sum_inc_card_sub_one_le_12 hinter v
     _ = 156 := by simp
 calc ∑ b ∈ S, b.card * (b.card - 1)
     = ∑ b ∈ S, ∑ v : Fin 13, (if v ∈ b then b.card - 1 else 0) := by
       refine sum_congr rfl fun b _ => ?_
       rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
   _ = ∑ v : Fin 13, ∑ b ∈ inc S v, (b.card - 1) := by
       rw [sum_comm]
       refine sum_congr rfl fun v _ => ?_
       rw [inc, sum_filter]
   _ ≤ 156 := h1
lemma sum_pairs_in_subset {S : Space}
   (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (Q : Block) :
   ∑ b ∈ S, (b ∩ Q).card * ((b ∩ Q).card - 1) ≤ Q.card * (Q.card - 1) := by
 have h1 : ∀ v ∈ Q, ∑ b ∈ inc S v, ((b ∩ Q).card - 1) ≤ Q.card - 1 := by
   intro v hv
   have hdisj : Set.PairwiseDisjoint (inc S v : Set Block) (fun b => (b ∩ Q).erase v) := by
     intro a ha b hb hne
     dsimp only [Function.onFun]
     rw [Finset.disjoint_left]
     intro w hwa hwb
     simp only [mem_coe, inc, mem_filter] at ha hb
     rw [mem_erase, mem_inter] at hwa hwb
     exact hne (pair_eq_block_of_card_le_one hinter hwa.1.symm ha.1 hb.1 ha.2 hwa.2.1 hb.2 hwb.2.1)
   have hcard : ∑ b ∈ inc S v, ((b ∩ Q).erase v).card =
       ((inc S v).biUnion (fun b => (b ∩ Q).erase v)).card :=
     (card_biUnion hdisj).symm
   have heq : ∀ b ∈ inc S v, ((b ∩ Q).erase v).card = (b ∩ Q).card - 1 := fun b hb =>
     card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hb).2, hv⟩)
   rw [sum_congr rfl heq] at hcard
   rw [hcard]
   have hsub : (inc S v).biUnion (fun b => (b ∩ Q).erase v) ⊆ Q.erase v := by
     intro w hw
     rw [mem_biUnion] at hw
     obtain ⟨b, _, hwb⟩ := hw
     rw [mem_erase, mem_inter] at hwb
     exact mem_erase.mpr ⟨hwb.1, hwb.2.2⟩
   exact (card_le_card hsub).trans_eq (card_erase_of_mem hv)
 calc ∑ b ∈ S, (b ∩ Q).card * ((b ∩ Q).card - 1)
     = ∑ b ∈ S, ∑ v ∈ Q, (if v ∈ b then (b ∩ Q).card - 1 else 0) := by
       refine sum_congr rfl fun b _ => ?_
       rw [← sum_filter, show Q.filter (fun v => v ∈ b) = b ∩ Q by
         ext x; simp [and_comm], sum_const, smul_eq_mul]
   _ = ∑ v ∈ Q, ∑ b ∈ inc S v, ((b ∩ Q).card - 1) := by
       rw [sum_comm]
       refine sum_congr rfl fun v _ => ?_
       rw [inc, sum_filter]
   _ ≤ ∑ _v ∈ Q, (Q.card - 1) := sum_le_sum h1
   _ = Q.card * (Q.card - 1) := by rw [sum_const, smul_eq_mul]
lemma bdeg_le_sum_deg_sub_one {S : Space} (a : Block) (ha : a ∈ S) :
   bdeg S a ≤ ∑ v ∈ a, (deg S v - 1) := by
 have hsub : (S.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
     a.biUnion (fun v => (inc S v).erase a) := by
   intro b hb
   rw [mem_filter, mem_erase] at hb
   obtain ⟨v, hv⟩ := hb.2
   rw [mem_inter] at hv
   rw [mem_biUnion]
   exact ⟨v, hv.1, mem_erase.mpr ⟨hb.1.1, mem_filter.mpr ⟨hb.1.2, hv.2⟩⟩⟩
 calc bdeg S a
     ≤ (a.biUnion (fun v => (inc S v).erase a)).card := card_le_card hsub
   _ ≤ ∑ v ∈ a, ((inc S v).erase a).card := card_biUnion_le
   _ = ∑ v ∈ a, (deg S v - 1) := by
       refine sum_congr rfl fun v hv => ?_
       rw [deg, card_erase_of_mem (show a ∈ inc S v from mem_filter.mpr ⟨ha, hv⟩)]
lemma pair_budget_le_five {L : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) :
   3 * (L3 L).card + 3 * (L.filter (fun b => b.card = 4)).card +
     7 * (L.filter (fun b => b.card = 5)).card + (E2 L).card = 78 := by
 have hsum := sum_pairs_eq_156 hL
 have hpt : ∀ b ∈ L, b.card * (b.card - 1) =
     (if 3 ≤ b.card then 6 else 0) +
     (if b.card = 4 then 6 else 0) +
     (if b.card = 5 then 14 else 0) +
     (if b.card = 2 then 2 else 0) := by
   intro b hb
   have h2 := hL.hcard b hb
   have h5 := hmax b hb
   interval_cases b.card <;> decide
 rw [sum_congr rfl hpt] at hsum
 simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at hsum
 rw [L3, E2]
 omega
lemma kempe_color_hits_partner {M : Space} {u v : Fin 13} (_huv : u ≠ v)
   (heM : ({u, v} : Block) ∉ M)
   (hnotcol : ¬ Colorable (insert ({u, v} : Block) M) 13)
   {c : Block → Fin 13} (hc : IsProper M 13 c)
   {γa γb : Fin 13}
   (hfree_u : ∀ x ∈ M, u ∈ x → c x ≠ γa)
   (hfree_v : ∀ y ∈ M, v ∈ y → c y ≠ γb) :
   γa ≠ γb ∧
   ∃ X ∈ M, c X = γb ∧ u ∈ X ∧
   ∃ Y ∈ M, c Y = γa ∧ v ∈ Y ∧
   ∃ z ∈ X.erase u, ∃ Z ∈ M, c Z = γa ∧ z ∈ Z := by
 have hne_ab : γa ≠ γb := by
   intro heq; subst heq
   apply hnotcol
   refine ⟨fun x => if x = {u, v} then γa else c x, ?_⟩
   intro x hx y hy hne hint
   rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
   · exact (hne rfl).elim
   · simp only [↓reduceIte, if_neg (Ne.symm hne)]
     intro hcy
     obtain ⟨w, hw⟩ := hint
     rw [mem_inter, mem_insert, mem_singleton] at hw
     rcases hw.1 with hw_eq | hw_eq <;> subst w
     · exact hfree_u y hyM hw.2 hcy.symm
     · exact hfree_v y hyM hw.2 hcy.symm
   · simp only [if_neg hne, ↓reduceIte]
     intro hcx
     obtain ⟨w, hw⟩ := hint
     rw [mem_inter, mem_insert, mem_singleton] at hw
     rcases hw.2 with hw_eq | hw_eq <;> subst w
     · exact hfree_u x hxM hw.1 hcx
     · exact hfree_v x hxM hw.1 hcx
   · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
     have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
     simp only [if_neg hxne, if_neg hyne]
     exact hc x hxM y hyM hne hint
 have hexX : ∃ X ∈ M, c X = γb ∧ u ∈ X := by
   by_contra hno; push Not at hno
   apply hnotcol
   refine ⟨fun x => if x = {u, v} then γb else c x, ?_⟩
   intro x hx y hy hne hint
   rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
   · exact (hne rfl).elim
   · simp only [↓reduceIte, if_neg (Ne.symm hne)]
     intro hcy; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
     rcases hw.1 with hw_eq | hw_eq <;> subst w
     · exact hno y hyM hcy.symm hw.2
     · exact hfree_v y hyM hw.2 hcy.symm
   · simp only [if_neg hne, ↓reduceIte]
     intro hcx; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
     rcases hw.2 with hw_eq | hw_eq <;> subst w
     · exact hno x hxM hcx hw.1
     · exact hfree_v x hxM hw.1 hcx
   · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
     have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
     simp only [if_neg hxne, if_neg hyne]
     exact hc x hxM y hyM hne hint
 have hexY : ∃ Y ∈ M, c Y = γa ∧ v ∈ Y := by
   by_contra hno; push Not at hno
   apply hnotcol
   refine ⟨fun x => if x = {u, v} then γa else c x, ?_⟩
   intro x hx y hy hne hint
   rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
   · exact (hne rfl).elim
   · simp only [↓reduceIte, if_neg (Ne.symm hne)]
     intro hcy; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
     rcases hw.1 with hw_eq | hw_eq <;> subst w
     · exact hfree_u y hyM hw.2 hcy.symm
     · exact hno y hyM hcy.symm hw.2
   · simp only [if_neg hne, ↓reduceIte]
     intro hcx; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
     rcases hw.2 with hw_eq | hw_eq <;> subst w
     · exact hfree_u x hxM hw.1 hcx
     · exact hno x hxM hcx hw.1
   · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
     have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
     simp only [if_neg hxne, if_neg hyne]
     exact hc x hxM y hyM hne hint
 obtain ⟨X, hXM, hcX, huX⟩ := hexX
 obtain ⟨Y, hYM, hcY, hvY⟩ := hexY
 let step : Block → Block → Prop := fun P Q =>
   P ∈ M ∧ Q ∈ M ∧ P ≠ Q ∧ (c P = γa ∨ c P = γb) ∧ (c Q = γa ∨ c Q = γb) ∧ (P ∩ Q).Nonempty
 let Reach : Block → Prop := Relation.ReflTransGen step X
 have hReachY : Reach Y := by
   by_contra hnotY
   let swap : Fin 13 → Fin 13 := fun γ => if γ = γa then γb else if γ = γb then γa else γ
   let c' : Block → Fin 13 := fun P =>
     if P = {u, v} then γb else if Reach P then swap (c P) else c P
   have hR_col : ∀ P, Reach P → c P = γa ∨ c P = γb := by
     intro P hP
     induction hP with
     | refl => exact Or.inr hcX
     | tail _ hst _ => exact hst.2.2.2.2.1
   have hR_edge : ∀ P Q, P ∈ M → Q ∈ M → P ≠ Q → (c P = γa ∨ c P = γb) → (c Q = γa ∨ c Q = γb) →
       (P ∩ Q).Nonempty → (Reach P ↔ Reach Q) := by
     intro P Q hPM hQM hPQ hcP hcQ hint
     exact ⟨fun h => Relation.ReflTransGen.tail h ⟨hPM, hQM, hPQ, hcP, hcQ, hint⟩,
            fun h => Relation.ReflTransGen.tail h ⟨hQM, hPM, hPQ.symm, hcQ, hcP, inter_comm P Q ▸ hint⟩⟩
   have hswap_inj : Function.Injective swap := by
     intro x y hxy; dsimp only [swap] at hxy
     by_cases hx1 : x = γa <;> by_cases hx2 : x = γb <;>
       by_cases hy1 : y = γa <;> by_cases hy2 : y = γb <;> simp_all
   have hswap_ab : ∀ x, (x = γa ∨ x = γb) → (swap x = γa ∨ swap x = γb) := by
     rintro x (rfl | rfl) <;> simp [swap, hne_ab, hne_ab.symm]
   apply hnotcol
   refine ⟨c', ?_⟩
   have hcheck_e : ∀ P ∈ M, (({u, v} : Block) ∩ P).Nonempty → c' P ≠ γb := by
     intro P hPM hint
     have hneP : P ≠ {u, v} := fun h => heM (h ▸ hPM)
     simp only [c', if_neg hneP]
     obtain ⟨w, hw⟩ := hint
     rw [mem_inter, mem_insert, mem_singleton] at hw
     rcases hw.1 with hw_eq | hw_eq <;> subst w
     · by_cases hRP : Reach P
       · rw [if_pos hRP]
         rcases hR_col P hRP with hPa | hPb
         · exact (hfree_u P hPM hw.2 hPa).elim
         · simp [swap, hPb, hne_ab.symm, hne_ab]
       · rw [if_neg hRP]
         intro hPb
         have hPX : P = X := by
           by_contra hnePX
           exact hc P hPM X hXM hnePX ⟨u, mem_inter.mpr ⟨hw.2, huX⟩⟩ (hPb.trans hcX.symm)
         subst hPX
         exact hRP Relation.ReflTransGen.refl
     · by_cases hRP : Reach P
       · rw [if_pos hRP]
         rcases hR_col P hRP with hPa | hPb
         · have hPY : P = Y := by
             by_contra hnePY
             exact hc P hPM Y hYM hnePY ⟨v, mem_inter.mpr ⟨hw.2, hvY⟩⟩ (hPa.trans hcY.symm)
           subst hPY
           exact (hnotY hRP).elim
         · exact (hfree_v P hPM hw.2 hPb).elim
       · rw [if_neg hRP]
         exact hfree_v P hPM hw.2
   intro P hP Q hQ hne hint
   rcases mem_insert.mp hP with rfl | hPM <;> rcases mem_insert.mp hQ with rfl | hQM
   · exact (hne rfl).elim
   · simp only [c', ↓reduceIte]
     exact (hcheck_e Q hQM hint).symm
   · simp only [c', ↓reduceIte]
     exact hcheck_e P hPM (inter_comm P {u, v} ▸ hint)
   · have hPne : P ≠ {u, v} := fun h => heM (h ▸ hPM)
     have hQne : Q ≠ {u, v} := fun h => heM (h ▸ hQM)
     simp only [c', if_neg hPne, if_neg hQne]
     have hdiff := hc P hPM Q hQM hne hint
     by_cases hRP : Reach P <;> by_cases hRQ : Reach Q
     · simp only [hRP, hRQ, ↓reduceIte]; exact fun h => hdiff (hswap_inj h)
     · simp only [hRP, hRQ, ↓reduceIte]
       intro heq
       have hcQ : c Q = γa ∨ c Q = γb := heq ▸ hswap_ab (c P) (hR_col P hRP)
       exact hRQ ((hR_edge P Q hPM hQM hne (hR_col P hRP) hcQ hint).mp hRP)
     · simp only [hRP, hRQ, ↓reduceIte]
       intro heq
       have hcP : c P = γa ∨ c P = γb := heq.symm ▸ hswap_ab (c Q) (hR_col Q hRQ)
       exact hRP ((hR_edge P Q hPM hQM hne hcP (hR_col Q hRQ) hint).mpr hRQ)
     · simp only [hRP, hRQ, ↓reduceIte]; exact hdiff
 have hXY : X ≠ Y := fun h => hne_ab (hcY.symm.trans (h ▸ hcX))
 rcases Relation.ReflTransGen.cases_head hReachY with hEq | ⟨Z, hXZ, _⟩
 · exact (hXY hEq).elim
 · obtain ⟨_, hZM, hXZne, _, hcZ, ⟨z, hz⟩⟩ := hXZ
   rw [mem_inter] at hz
   have hcZa : c Z = γa := by
     rcases hcZ with h | h
     · exact h
     · exact (hc X hXM Z hZM hXZne ⟨z, mem_inter.mpr hz⟩ (hcX.trans h.symm)).elim
   exact ⟨hne_ab, X, hXM, hcX, huX, Y, hYM, hcY, hvY, z,
     mem_erase.mpr ⟨fun hzu => hfree_u Z hZM (hzu ▸ hz.2) hcZa, hz.1⟩, Z, hZM, hcZa, hz.2⟩
lemma min_core_bdeg_ge_13 {S' : Space} (hnot : ¬ Colorable S' 13)
   (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13) {e : Block} (he : e ∈ S') :
   13 ≤ bdeg S' e := by
 by_contra hlt
 push Not at hlt
 obtain ⟨c, hc⟩ := hmin e he
 set N := (S'.erase e).filter (fun b => (e ∩ b).Nonempty)
 have hcard : (N.image c).card < (univ : Finset (Fin 13)).card := by
   rw [card_univ, Fintype.card_fin]
   exact card_image_le.trans_lt hlt
 obtain ⟨γ, _, hγ⟩ := exists_mem_notMem_of_card_lt_card hcard
 apply hnot
 refine ⟨fun x => if x = e then γ else c x, ?_⟩
 intro x hx y hy hne hint
 by_cases hxe : x = e
 · subst hxe
   simp only [↓reduceIte, if_neg (Ne.symm hne)]
   intro heq
   exact hγ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm, hy⟩, hint⟩, heq.symm⟩)
 · by_cases hye : y = e
   · subst hye
     simp only [if_neg hne, ↓reduceIte]
     intro heq
     exact hγ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hx⟩, inter_comm x y ▸ hint⟩, heq⟩)
   · simp only [if_neg hxe, if_neg hye]
     exact hc x (mem_erase.mpr ⟨hxe, hx⟩) y (mem_erase.mpr ⟨hye, hy⟩) hne hint
lemma kempe_edge_bounds {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
   {u v : Fin 13} (huv : u ≠ v) (heS' : ({u, v} : Block) ∈ S') :
   let du := deg S' u
   let dv := deg S' v
   let p := 14 - du
   let q := 14 - dv
   let r := du + dv - 15
   let c4' := (S'.filter (fun b => b.card = 4)).card
   let c5' := (S'.filter (fun b => b.card = 5)).card
   15 ≤ du + dv ∧ du ≤ 12 ∧ dv ≤ 12 ∧
   p * (q + 1) + q * (p + 1) + 4 * r ≤ (∑ b ∈ S', b.card) - 2 ∧
   (du = 8 → dv = 8 → 39 ≤ S'.card + c4' + c5') ∧
   (du = 7 → dv = 9 → 36 ≤ S'.card + c4' + c5') := by
 intro du dv p q r c4' c5'
 have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
   fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
 have h13 : 13 ≤ bdeg S' {u, v} := min_core_bdeg_ge_13 hnot hmin heS'
 have hbd : bdeg S' {u, v} ≤ (du - 1) + (dv - 1) := by
   have := bdeg_le_sum_deg_sub_one ({u, v} : Block) heS'
   rw [sum_pair huv] at this; exact this
 have hdu_pos : 1 ≤ du := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩⟩
 have hdv_pos : 1 ≤ dv := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩⟩
 have hsum15 : 15 ≤ du + dv := by omega
 have hdu12 : du ≤ 12 := by
   have h12 := sum_inc_card_sub_one_le_12 hinterS' u
   have hge : du ≤ ∑ b ∈ inc S' u, (b.card - 1) := by
     calc du = ∑ _b ∈ inc S' u, 1 := by dsimp only [du, deg]; rw [sum_const, smul_eq_mul, mul_one]
       _ ≤ ∑ b ∈ inc S' u, (b.card - 1) := sum_le_sum fun b hb => by
           have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
   omega
 have hdv12 : dv ≤ 12 := by
   have h12 := sum_inc_card_sub_one_le_12 hinterS' v
   have hge : dv ≤ ∑ b ∈ inc S' v, (b.card - 1) := by
     calc dv = ∑ _b ∈ inc S' v, 1 := by dsimp only [dv, deg]; rw [sum_const, smul_eq_mul, mul_one]
       _ ≤ ∑ b ∈ inc S' v, (b.card - 1) := sum_le_sum fun b hb => by
           have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
   omega
 set M := S'.erase ({u, v} : Block)
 have heM : ({u, v} : Block) ∉ M := notMem_erase _ _
 have hnot_ins : ¬ Colorable (insert ({u, v} : Block) M) 13 := by
   rw [insert_erase heS']; exact hnot
 obtain ⟨c, hc⟩ := hmin ({u, v} : Block) heS'
 set A : Finset (Fin 13) := univ.filter (fun γ => ∀ x ∈ M, u ∈ x → c x ≠ γ)
 set B : Finset (Fin 13) := univ.filter (fun γ => ∀ y ∈ M, v ∈ y → c y ≠ γ)
 set C : Finset (Fin 13) := univ \ (A ∪ B)
 have hA_card : A.card = p := by
   have hincM : inc M u = (inc S' u).erase ({u, v} : Block) := by
     ext x; simp [inc, M, mem_filter, mem_erase]; tauto
   have hused_eq : univ \ A = (inc M u).image c := by
     ext γ; simp only [A, mem_sdiff, mem_univ, true_and, mem_filter, mem_image, inc]
     push Not; constructor
     · rintro ⟨x, hxM, hux, hcx⟩; exact ⟨x, ⟨hxM, hux⟩, hcx⟩
     · rintro ⟨x, ⟨hxM, hux⟩, hcx⟩; exact ⟨x, hxM, hux, hcx⟩
   have hinj : Set.InjOn c (inc M u : Set Block) := by
     intro x hx y hy heq
     by_contra hne
     have hx' := mem_filter.mp (mem_coe.mp hx)
     have hy' := mem_filter.mp (mem_coe.mp hy)
     exact hc x hx'.1 y hy'.1 hne ⟨u, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
   have hucard : (univ \ A).card = du - 1 := by
     rw [hused_eq, card_image_of_injOn hinj, hincM,
       card_erase_of_mem (show ({u, v} : Block) ∈ inc S' u from mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩)]
     rfl
   have hAsdiff : (univ \ A).card = 13 - A.card := by
     rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
   have hA13 : A.card ≤ 13 := (card_le_univ A).trans_eq (Fintype.card_fin 13)
   omega
 have hB_card : B.card = q := by
   have hincM : inc M v = (inc S' v).erase ({u, v} : Block) := by
     ext x; simp [inc, M, mem_filter, mem_erase]; tauto
   have hused_eq : univ \ B = (inc M v).image c := by
     ext γ; simp only [B, mem_sdiff, mem_univ, true_and, mem_filter, mem_image, inc]
     push Not; constructor
     · rintro ⟨x, hxM, hvx, hcx⟩; exact ⟨x, ⟨hxM, hvx⟩, hcx⟩
     · rintro ⟨x, ⟨hxM, hvx⟩, hcx⟩; exact ⟨x, hxM, hvx, hcx⟩
   have hinj : Set.InjOn c (inc M v : Set Block) := by
     intro x hx y hy heq
     by_contra hne
     have hx' := mem_filter.mp (mem_coe.mp hx)
     have hy' := mem_filter.mp (mem_coe.mp hy)
     exact hc x hx'.1 y hy'.1 hne ⟨v, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
   have hvcard : (univ \ B).card = dv - 1 := by
     rw [hused_eq, card_image_of_injOn hinj, hincM,
       card_erase_of_mem (show ({u, v} : Block) ∈ inc S' v from
         mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩)]
     rfl
   have hBsdiff : (univ \ B).card = 13 - B.card := by
     rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
   have hB13 : B.card ≤ 13 := (card_le_univ B).trans_eq (Fintype.card_fin 13)
   omega
 have hAB_disj : Disjoint A B := by
   rw [disjoint_left]; intro γ hγA hγB
   have hA' := (mem_filter.mp hγA).2
   have hB' := (mem_filter.mp hγB).2
   exact (kempe_color_hits_partner huv heM hnot_ins hc hA' hB').1 rfl
 have hC_card : C.card = r := by
   have h1 : C.card = 13 - (A ∪ B).card := by
     rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
   rw [card_union_of_disjoint hAB_disj, hA_card, hB_card] at h1
   omega
 have hMγ_vol : ∀ γ : Fin 13, ((M.filter (fun x => c x = γ)).biUnion id).card =
     ∑ x ∈ M.filter (fun x => c x = γ), x.card := by
   intro γ
   rw [card_biUnion]
   · rfl
   · intro x hx y hy hne
     dsimp only [Function.onFun, id]
     rw [disjoint_iff_inter_eq_empty]
     by_contra hne_emp
     have hint := nonempty_iff_ne_empty.mpr hne_emp
     have hx' := mem_filter.mp (mem_coe.mp hx)
     have hy' := mem_filter.mp (mem_coe.mp hy)
     exact hc x hx'.1 y hy'.1 hne hint (hx'.2.trans hy'.2.symm)
 have hvol_A : ∀ γa ∈ A, q + 1 ≤ ∑ x ∈ M.filter (fun x => c x = γa), x.card ∧
     ∃ Y ∈ M, c Y = γa ∧ v ∈ Y := by
   intro γa hγa
   have hfa := (mem_filter.mp hγa).2
   have hBpos : 0 < B.card := by omega
   obtain ⟨γb0, hγb0⟩ := card_pos.mp hBpos
   have hkp0 := kempe_color_hits_partner huv heM hnot_ins hc hfa (mem_filter.mp hγb0).2
   obtain ⟨_, _, _, _, _, Y0, hY0M, hcY0, hvY0, _⟩ := hkp0
   refine ⟨?_, Y0, hY0M, hcY0, hvY0⟩
   rw [← hMγ_vol γa]
   set Vγ := (M.filter (fun x => c x = γa)).biUnion id
   have hv_in : v ∈ Vγ := mem_biUnion.mpr ⟨Y0, mem_filter.mpr ⟨hY0M, hcY0⟩, hvY0⟩
   have hpick : ∀ γb ∈ B, ∃ z ∈ Vγ, ∃ X ∈ M, c X = γb ∧ u ∈ X ∧ z ∈ X.erase u := by
     intro γb hγb
     obtain ⟨_, X, hXM, hcX, huX, _, _, _, _, z, hzX, Z, hZM, hcZ, hzZ⟩ :=
       kempe_color_hits_partner huv heM hnot_ins hc hfa (mem_filter.mp hγb).2
     exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, X, hXM, hcX, huX, hzX⟩
   let zf : Fin 13 → Fin 13 := fun γb => if h : γb ∈ B then Classical.choose (hpick γb h) else v
   have hzf_mem : ∀ γb ∈ B, zf γb ∈ Vγ.erase v := by
     intro γb hγb
     dsimp only [zf]; rw [dif_pos hγb]
     set z := Classical.choose (hpick γb hγb)
     obtain ⟨hzV, X, hXM, _, huX, hzX⟩ := Classical.choose_spec (hpick γb hγb)
     refine mem_erase.mpr ⟨fun hzv => ?_, hzV⟩
     have hvX : v ∈ X := hzv ▸ mem_of_mem_erase hzX
     have hXeq : X = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hXM)) (hS'L heS')
       huX hvX (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
     exact heM (hXeq ▸ hXM)
   have hzf_inj : Set.InjOn zf (B : Set (Fin 13)) := by
     intro b1 hb1 b2 hb2 heq
     have hb1' := mem_coe.mp hb1
     have hb2' := mem_coe.mp hb2
     dsimp only [zf] at heq; rw [dif_pos hb1', dif_pos hb2'] at heq
     obtain ⟨_, X1, hX1M, hcX1, huX1, hzX1⟩ := Classical.choose_spec (hpick b1 hb1')
     obtain ⟨_, X2, hX2M, hcX2, huX2, hzX2⟩ := Classical.choose_spec (hpick b2 hb2')
     have hzu : Classical.choose (hpick b1 hb1') ≠ u := (mem_erase.mp hzX1).1
     have hXeq : X1 = X2 := unique_block_of_pair hL hzu.symm
       (hS'L (mem_of_mem_erase hX1M)) (hS'L (mem_of_mem_erase hX2M))
       huX1 (mem_of_mem_erase hzX1) huX2 (heq ▸ mem_of_mem_erase hzX2)
     exact hcX1.symm.trans ((congrArg c hXeq).trans hcX2)
   have hle : q ≤ (Vγ.erase v).card := by
     rw [← hB_card, ← card_image_of_injOn hzf_inj]
     exact card_le_card (image_subset_iff.mpr hzf_mem)
   rw [card_erase_of_mem hv_in] at hle
   have := card_pos.mpr ⟨v, hv_in⟩
   omega
 have hvol_B : ∀ γb ∈ B, p + 1 ≤ ∑ x ∈ M.filter (fun x => c x = γb), x.card := by
   intro γb hγb
   have hfb := (mem_filter.mp hγb).2
   have hApos : 0 < A.card := by omega
   obtain ⟨γa0, hγa0⟩ := card_pos.mp hApos
   have heM_sym : ({v, u} : Block) ∉ M := by rw [pair_comm]; exact heM
   have hnot_sym : ¬ Colorable (insert ({v, u} : Block) M) 13 := by rw [pair_comm]; exact hnot_ins
   have hkp0 := kempe_color_hits_partner huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa0).2
   obtain ⟨_, _, _, _, _, X0, hX0M, hcX0, huX0, _⟩ := hkp0
   rw [← hMγ_vol γb]
   set Vγ := (M.filter (fun x => c x = γb)).biUnion id
   have hu_in : u ∈ Vγ := mem_biUnion.mpr ⟨X0, mem_filter.mpr ⟨hX0M, hcX0⟩, huX0⟩
   have hpick : ∀ γa ∈ A, ∃ z ∈ Vγ, ∃ Y ∈ M, c Y = γa ∧ v ∈ Y ∧ z ∈ Y.erase v := by
     intro γa hγa
     obtain ⟨_, Y, hYM, hcY, hvY, _, _, _, _, z, hzY, Z, hZM, hcZ, hzZ⟩ :=
       kempe_color_hits_partner huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa).2
     exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, Y, hYM, hcY, hvY, hzY⟩
   let zf : Fin 13 → Fin 13 := fun γa => if h : γa ∈ A then Classical.choose (hpick γa h) else u
   have hzf_mem : ∀ γa ∈ A, zf γa ∈ Vγ.erase u := by
     intro γa hγa
     dsimp only [zf]; rw [dif_pos hγa]
     set z := Classical.choose (hpick γa hγa)
     obtain ⟨hzV, Y, hYM, _, hvY, hzY⟩ := Classical.choose_spec (hpick γa hγa)
     refine mem_erase.mpr ⟨fun hzu => ?_, hzV⟩
     have huY : u ∈ Y := hzu ▸ mem_of_mem_erase hzY
     have hYeq : Y = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hYM)) (hS'L heS')
       huY hvY (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
     exact heM (hYeq ▸ hYM)
   have hzf_inj : Set.InjOn zf (A : Set (Fin 13)) := by
     intro a1 ha1 a2 ha2 heq
     have ha1' := mem_coe.mp ha1
     have ha2' := mem_coe.mp ha2
     dsimp only [zf] at heq; rw [dif_pos ha1', dif_pos ha2'] at heq
     obtain ⟨_, Y1, hY1M, hcY1, hvY1, hzY1⟩ := Classical.choose_spec (hpick a1 ha1')
     obtain ⟨_, Y2, hY2M, hcY2, hvY2, hzY2⟩ := Classical.choose_spec (hpick a2 ha2')
     have hzv : Classical.choose (hpick a1 ha1') ≠ v := (mem_erase.mp hzY1).1
     have hYeq : Y1 = Y2 := unique_block_of_pair hL hzv.symm
       (hS'L (mem_of_mem_erase hY1M)) (hS'L (mem_of_mem_erase hY2M))
       hvY1 (mem_of_mem_erase hzY1) hvY2 (heq ▸ mem_of_mem_erase hzY2)
     exact hcY1.symm.trans ((congrArg c hYeq).trans hcY2)
   have hle : p ≤ (Vγ.erase u).card := by
     rw [← hA_card, ← card_image_of_injOn hzf_inj]
     exact card_le_card (image_subset_iff.mpr hzf_mem)
   rw [card_erase_of_mem hu_in] at hle
   have := card_pos.mpr ⟨u, hu_in⟩
   omega
 have hvol_C : ∀ γc ∈ C, 2 ≤ (M.filter (fun x => c x = γc)).card ∧
     4 ≤ ∑ x ∈ M.filter (fun x => c x = γc), x.card := by
   intro γc hγc
   rw [mem_sdiff, mem_union] at hγc
   have hnotA : γc ∉ A := fun h => hγc.2 (Or.inl h)
   have hnotB : γc ∉ B := fun h => hγc.2 (Or.inr h)
   simp only [A, B, mem_filter, mem_univ, true_and] at hnotA hnotB
   push Not at hnotA hnotB
   obtain ⟨X, hXM, huX, hcX⟩ := hnotA
   obtain ⟨Y, hYM, hvY, hcY⟩ := hnotB
   have hXY : X ≠ Y := by
     intro heq; subst heq
     have hXeq : X = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hXM)) (hS'L heS')
       huX hvY (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
     exact heM (hXeq ▸ hXM)
   have hsub : ({X, Y} : Space) ⊆ M.filter (fun x => c x = γc) := by
     intro x hx; rw [mem_insert, mem_singleton] at hx
     rcases hx with rfl | rfl
     · exact mem_filter.mpr ⟨hXM, hcX⟩
     · exact mem_filter.mpr ⟨hYM, hcY⟩
   refine ⟨(card_pair hXY).symm.trans_le (card_le_card hsub), ?_⟩
   have hX2 := hL.hcard X (hS'L (mem_of_mem_erase hXM))
   have hY2 := hL.hcard Y (hS'L (mem_of_mem_erase hYM))
   calc 4 ≤ X.card + Y.card := by omega
     _ = ∑ x ∈ ({X, Y} : Space), x.card := (sum_pair hXY).symm
     _ ≤ ∑ x ∈ M.filter (fun x => c x = γc), x.card :=
         sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
 have huniv_eq : (A ∪ B) ∪ C = univ := by
   ext γ; simp only [C, mem_union, mem_sdiff, mem_univ, true_and]; tauto
 have hABC_disj : Disjoint (A ∪ B) C := disjoint_sdiff
 have hfib : ∀ f : Block → ℕ, ∑ b ∈ M, f b = ∑ γ : Fin 13, ∑ b ∈ M.filter (fun x => c x = γ), f b := by
   intro f
   rw [← sum_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _)]
 have hS'pos : 1 ≤ S'.card := card_pos.mpr ⟨{u, v}, heS'⟩
 have hrule1 : p * (q + 1) + q * (p + 1) + 4 * r ≤ (∑ b ∈ S', b.card) - 2 := by
   have hMsum : ∑ b ∈ M, b.card = (∑ b ∈ S', b.card) - 2 := by
     have hadd : ({u, v} : Block).card + ∑ b ∈ M, b.card = ∑ b ∈ S', b.card :=
       add_sum_erase S' (fun b => b.card) heS'
     rw [card_pair huv] at hadd
     omega
   rw [← hMsum, hfib (fun b => b.card), ← huniv_eq, sum_union hABC_disj, sum_union hAB_disj]
   have hA_lb : p * (q + 1) ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
     calc p * (q + 1) = ∑ _γ ∈ A, (q + 1) := by rw [sum_const, smul_eq_mul, hA_card]
       _ ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), b.card := sum_le_sum fun γ hγ => (hvol_A γ hγ).1
   have hB_lb : q * (p + 1) ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
     calc q * (p + 1) = ∑ _γ ∈ B, (p + 1) := by rw [sum_const, smul_eq_mul, hB_card]
       _ ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), b.card := sum_le_sum fun γ hγ => hvol_B γ hγ
   have hC_lb : 4 * r ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), b.card := by
     calc 4 * r = ∑ _γ ∈ C, 4 := by rw [sum_const, smul_eq_mul, hC_card, mul_comm]
       _ ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), b.card := sum_le_sum fun γ hγ => (hvol_C γ hγ).2
   omega
 let w45 : Block → ℕ := fun b => if 4 ≤ b.card then 2 else 1
 have hsum_w45 : ∑ b ∈ M, w45 b ≤ S'.card - 1 + c4' + c5' := by
   have hpt : ∀ b ∈ S', w45 b ≤ 1 + (if b.card = 4 then 1 else 0) + (if b.card = 5 then 1 else 0) := by
     intro b hb
     have h5 := hmax b (hS'L hb)
     dsimp only [w45]
     split_ifs <;> omega
   have hM_le : ∑ b ∈ M, w45 b = (∑ b ∈ S', w45 b) - 1 := by
     have hadd : w45 ({u, v} : Block) + ∑ b ∈ M, w45 b = ∑ b ∈ S', w45 b :=
       add_sum_erase S' w45 heS'
     have hew : w45 ({u, v} : Block) = 1 := by simp [w45, card_pair huv]
     omega
   have hS'_le : ∑ b ∈ S', w45 b ≤ S'.card + c4' + c5' := by
     calc ∑ b ∈ S', w45 b
         ≤ ∑ b ∈ S', (1 + (if b.card = 4 then 1 else 0) + (if b.card = 5 then 1 else 0)) := sum_le_sum hpt
       _ = S'.card + c4' + c5' := by
           simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
           rfl
   omega
 have hw45_ge3 : ∀ F : Space, F ⊆ M → 7 ≤ ∑ b ∈ F, b.card → 3 ≤ ∑ b ∈ F, w45 b := by
   intro F hFM h7
   by_contra hlt
   push Not at hlt
   have hcard_le : F.card ≤ ∑ b ∈ F, w45 b := by
     calc F.card = ∑ _b ∈ F, 1 := by rw [sum_const, smul_eq_mul, mul_one]
       _ ≤ ∑ b ∈ F, w45 b := sum_le_sum fun b _ => by dsimp only [w45]; split_ifs <;> omega
   have hF2 : F.card ≤ 2 := by omega
   by_cases h1 : F.card ≤ 1
   · have hle5 : ∑ b ∈ F, b.card ≤ 5 := by
       calc ∑ b ∈ F, b.card ≤ ∑ _b ∈ F, 5 := sum_le_sum fun b hb => hmax b (hS'L (mem_of_mem_erase (hFM hb)))
         _ = F.card * 5 := by rw [sum_const, smul_eq_mul]
         _ ≤ 5 := by omega
     omega
   · have hF_eq2 : F.card = 2 := by omega
     have hall3 : ∀ b ∈ F, b.card ≤ 3 := by
       intro b hb
       by_contra h4
       push Not at h4
       have hge3 : 3 ≤ ∑ x ∈ F, w45 x := by
         have hs := add_sum_erase F w45 hb
         have hbw : w45 b = 2 := if_pos h4
         have her : 1 ≤ ∑ x ∈ F.erase b, w45 x := by
           calc 1 = (F.erase b).card := by rw [card_erase_of_mem hb, hF_eq2]
             _ = ∑ _x ∈ F.erase b, 1 := by rw [sum_const, smul_eq_mul, mul_one]
             _ ≤ ∑ x ∈ F.erase b, w45 x := sum_le_sum fun x _ => by dsimp only [w45]; split_ifs <;> omega
         omega
       omega
     have hle6 : ∑ b ∈ F, b.card ≤ 6 := by
       calc ∑ b ∈ F, b.card ≤ ∑ _b ∈ F, 3 := sum_le_sum hall3
         _ = 6 := by rw [sum_const, smul_eq_mul, hF_eq2]
     omega
 have hw45_ge2_or3 : ∀ F : Space, F ⊆ M → 6 ≤ ∑ b ∈ F, b.card →
     2 ≤ ∑ b ∈ F, w45 b ∧ (∀ Y ∈ F, Y.card = 2 → 3 ≤ ∑ b ∈ F, w45 b) := by
   intro F hFM h6
   have hcard_le : F.card ≤ ∑ b ∈ F, w45 b := by
     calc F.card = ∑ _b ∈ F, 1 := by rw [sum_const, smul_eq_mul, mul_one]
       _ ≤ ∑ b ∈ F, w45 b := sum_le_sum fun b _ => by dsimp only [w45]; split_ifs <;> omega
   have hge2 : 2 ≤ F.card := by
     by_contra hlt
     have h1 : F.card ≤ 1 := by omega
     have hle5 : ∑ b ∈ F, b.card ≤ 5 := by
       calc ∑ b ∈ F, b.card ≤ ∑ _b ∈ F, 5 := sum_le_sum fun b hb => hmax b (hS'L (mem_of_mem_erase (hFM hb)))
         _ = F.card * 5 := by rw [sum_const, smul_eq_mul]
         _ ≤ 5 := by omega
     omega
   refine ⟨by omega, fun Y hYF hY2 => ?_⟩
   by_contra hlt
   push Not at hlt
   have hF_eq2 : F.card = 2 := by omega
   have hall3 : ∀ b ∈ F, b.card ≤ 3 := by
     intro b hb
     by_contra h4; push Not at h4
     have hs := add_sum_erase F w45 hb
     have hbw : w45 b = 2 := if_pos h4
     have her : 1 ≤ ∑ x ∈ F.erase b, w45 x := by
       calc 1 = (F.erase b).card := by rw [card_erase_of_mem hb, hF_eq2]
         _ = ∑ _x ∈ F.erase b, 1 := by rw [sum_const, smul_eq_mul, mul_one]
         _ ≤ ∑ x ∈ F.erase b, w45 x := sum_le_sum fun x _ => by dsimp only [w45]; split_ifs <;> omega
     omega
   have hsum_le5 : ∑ b ∈ F, b.card ≤ 5 := by
     have hs := add_sum_erase F (fun b => b.card) hYF
     have her : ∑ b ∈ F.erase Y, b.card ≤ 3 := by
       calc ∑ b ∈ F.erase Y, b.card ≤ ∑ _b ∈ F.erase Y, 3 :=
             sum_le_sum fun b hb => hall3 b (mem_of_mem_erase hb)
         _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hYF, hF_eq2]
     omega
   omega
 have hrule2_88 : du = 8 → dv = 8 → 39 ≤ S'.card + c4' + c5' := by
   intro hdu8 hdv8
   have hp6 : p = 6 := by omega
   have hq6 : q = 6 := by omega
   have hr1 : r = 1 := by omega
   have hlb : 38 ≤ ∑ b ∈ M, w45 b := by
     rw [hfib w45, ← huniv_eq, sum_union hABC_disj, sum_union hAB_disj]
     have hA_lb : 18 ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
       calc 18 = ∑ _γ ∈ A, 3 := by rw [sum_const, smul_eq_mul, hA_card, hp6]
         _ ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ =>
             hw45_ge3 _ (filter_subset _ M) (by have := (hvol_A γ hγ).1; omega)
     have hB_lb : 18 ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
       calc 18 = ∑ _γ ∈ B, 3 := by rw [sum_const, smul_eq_mul, hB_card, hq6]
         _ ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ =>
             hw45_ge3 _ (filter_subset _ M) (by have := hvol_B γ hγ; omega)
     have hC_lb : 2 ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
       calc 2 = ∑ _γ ∈ C, 2 := by rw [sum_const, smul_eq_mul, hC_card, hr1]
         _ ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ => by
             have h2 := (hvol_C γ hγ).1
             calc 2 ≤ (M.filter (fun x => c x = γ)).card := h2
               _ = ∑ _b ∈ M.filter (fun x => c x = γ), 1 := by rw [sum_const, smul_eq_mul, mul_one]
               _ ≤ ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun b _ => by
                   dsimp only [w45]; split_ifs <;> omega
     omega
   omega
 have hrule2_79 : du = 7 → dv = 9 → 36 ≤ S'.card + c4' + c5' := by
   intro hdu7 hdv9
   have hp7 : p = 7 := by omega
   have hq5 : q = 5 := by omega
   have hr1 : r = 1 := by omega
   set A2 := A.filter (fun γ => ∃ Y ∈ M, c Y = γ ∧ v ∈ Y ∧ Y.card = 2)
   have hA2_ge4 : 4 ≤ A2.card := by
     set Mv2 := (inc M v).filter (fun b => b.card = 2)
     have hMv_card : (inc M v).card = 8 := by
       have hincM : inc M v = (inc S' v).erase ({u, v} : Block) := by
         ext x; simp [inc, M, mem_filter, mem_erase]; tauto
       have h1 : (inc M v).card = dv - 1 := by
         rw [hincM, card_erase_of_mem (show ({u, v} : Block) ∈ inc S' v from
           mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩)]
         rfl
       omega
     have hMv3_le : ((inc M v).filter (fun b => 3 ≤ b.card)).card ≤ 3 := by
       have h12 := sum_inc_card_sub_one_le_12 hinterS' v
       have hinc_sub : inc M v ⊆ (inc S' v).erase ({u, v} : Block) := by
         intro x hx; rw [inc, mem_filter] at hx
         exact mem_erase.mpr ⟨ne_of_mem_erase hx.1, mem_filter.mpr ⟨mem_of_mem_erase hx.1, hx.2⟩⟩
       have hsum_er : ∑ b ∈ inc M v, (b.card - 1) ≤ 11 := by
         have hs := add_sum_erase (inc S' v) (fun b => b.card - 1)
           (show ({u, v} : Block) ∈ inc S' v from mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩)
         have hle := sum_le_sum_of_subset_of_nonneg (f := fun b => b.card - 1) hinc_sub fun _ _ _ => Nat.zero_le _
         rw [card_pair huv] at hs; omega
       have hlb : (inc M v).card + ((inc M v).filter (fun b => 3 ≤ b.card)).card ≤
           ∑ b ∈ inc M v, (b.card - 1) := by
         calc (inc M v).card + ((inc M v).filter (fun b => 3 ≤ b.card)).card
             = ∑ b ∈ inc M v, (1 + if 3 ≤ b.card then 1 else 0) := by
               rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite, sum_const_zero,
                 add_zero, sum_const, smul_eq_mul, mul_one]
           _ ≤ ∑ b ∈ inc M v, (b.card - 1) := sum_le_sum fun b hb => by
               have := hL.hcard b (hS'L (mem_of_mem_erase (mem_filter.mp hb).1))
               split_ifs <;> omega
       omega
     have hMv2_ge5 : 5 ≤ Mv2.card := by
       have hsplit : Mv2 ∪ (inc M v).filter (fun b => 3 ≤ b.card) = inc M v := by
         ext b; simp only [Mv2, mem_union, mem_filter]
         constructor
         · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
         · intro hb
           have h2 := hL.hcard b (hS'L (mem_of_mem_erase (mem_filter.mp hb).1))
           by_cases h3 : 3 ≤ b.card
           · exact Or.inr ⟨hb, h3⟩
           · exact Or.inl ⟨hb, by omega⟩
       have hdisj : Disjoint Mv2 ((inc M v).filter (fun b => 3 ≤ b.card)) := by
         rw [disjoint_left]; intro b h1 h2; simp only [Mv2, mem_filter] at h1 h2; omega
       have := card_union_of_disjoint hdisj
       rw [hsplit] at this; omega
     have hinj : Set.InjOn c (Mv2 : Set Block) := by
       intro x hx y hy heq
       by_contra hne
       have hx' := mem_filter.mp (mem_filter.mp (mem_coe.mp hx)).1
       have hy' := mem_filter.mp (mem_filter.mp (mem_coe.mp hy)).1
       exact hc x hx'.1 y hy'.1 hne ⟨v, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
     have himg : Mv2.image c ⊆ A2 ∪ C := by
       intro γ hγ
       rw [mem_image] at hγ; obtain ⟨Y, hY, rfl⟩ := hγ
       rw [mem_filter, inc, mem_filter] at hY
       have hnotB : c Y ∉ B := by
         intro hB; exact (mem_filter.mp hB).2 Y hY.1.1 hY.1.2 rfl
       by_cases hA : c Y ∈ A
       · exact mem_union_left C (mem_filter.mpr ⟨hA, Y, hY.1.1, rfl, hY.1.2, hY.2⟩)
       · exact mem_union_right A2 (mem_sdiff.mpr ⟨mem_univ _, fun h => by
           rcases mem_union.mp h with h1 | h2
           · exact hA h1
           · exact hnotB h2⟩)
     have hle := (card_image_of_injOn hinj).symm.trans_le ((card_le_card himg).trans (card_union_le A2 C))
     omega
   have hlb : 35 ≤ ∑ b ∈ M, w45 b := by
     rw [hfib w45, ← huniv_eq, sum_union hABC_disj, sum_union hAB_disj]
     have hA_lb : 14 + A2.card ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
       calc 14 + A2.card
           = ∑ γ ∈ A, (2 + if γ ∈ A2 then 1 else 0) := by
             rw [sum_add_distrib, sum_const, smul_eq_mul, hA_card, hp7, sum_ite, sum_const_zero,
               add_zero, sum_const, smul_eq_mul, mul_one]
             congr 1; congr 1
             ext γ; simp [A2]
         _ ≤ ∑ γ ∈ A, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ => by
             have h6 := (hvol_A γ hγ).1
             have hw := hw45_ge2_or3 (M.filter (fun x => c x = γ)) (filter_subset _ M) (by omega)
             by_cases h2 : γ ∈ A2
             · rw [if_pos h2]
               obtain ⟨Y, hYM, hcY, _, hY2⟩ := (mem_filter.mp h2).2
               exact hw.2 Y (mem_filter.mpr ⟨hYM, hcY⟩) hY2
             · rw [if_neg h2]; exact hw.1
     have hB_lb : 15 ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
       calc 15 = ∑ _γ ∈ B, 3 := by rw [sum_const, smul_eq_mul, hB_card, hq5]
         _ ≤ ∑ γ ∈ B, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ =>
             hw45_ge3 _ (filter_subset _ M) (by have := hvol_B γ hγ; omega)
     have hC_lb : 2 ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := by
       calc 2 = ∑ _γ ∈ C, 2 := by rw [sum_const, smul_eq_mul, hC_card, hr1]
         _ ≤ ∑ γ ∈ C, ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun γ hγ => by
             have h2 := (hvol_C γ hγ).1
             calc 2 ≤ (M.filter (fun x => c x = γ)).card := h2
               _ = ∑ _b ∈ M.filter (fun x => c x = γ), 1 := by rw [sum_const, smul_eq_mul, mul_one]
               _ ≤ ∑ b ∈ M.filter (fun x => c x = γ), w45 b := sum_le_sum fun b _ => by
                   dsimp only [w45]; split_ifs <;> omega
     omega
   omega
 exact ⟨hsum15, hdu12, hdv12, hrule1, hrule2_88, hrule2_79⟩
lemma kempe_core_structure {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13) :
   let G' := S'.filter (fun b => b.card = 2)
   let H9 := (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)
   (∀ v : Fin 13, 2 * deg (L3 L) v + deg G' v ≤ 12) ∧
   (∀ v ∈ H9, 6 ≤ deg G' v ∧ deg (L3 L) v ≤ 3) ∧
   (∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ G' →
     (u ∈ H9 ∨ v ∈ H9) ∧
     ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
     ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ G'.card)) := by
 intro G' H9
 have hbud := pair_budget_le_five hL hmax
 set c4 := (L.filter (fun b => b.card = 4)).card
 set c5 := (L.filter (fun b => b.card = 5)).card
 set L3' := S'.filter (fun b => 3 ≤ b.card)
 set c4' := (S'.filter (fun b => b.card = 4)).card
 set c5' := (S'.filter (fun b => b.card = 5)).card
 have hG'sub : G' ⊆ E2 L := fun b hb => mem_filter.mpr ⟨hS'L (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
 have hG'le18 : G'.card ≤ 18 := (card_le_card hG'sub).trans (by omega)
 have hS'_split : S'.card = L3'.card + G'.card := by
   have hu : L3' ∪ G' = S' := by
     ext b; simp only [L3', G', mem_union, mem_filter]
     constructor
     · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
     · intro hb; have := hL.hcard b (hS'L hb)
       by_cases h3 : 3 ≤ b.card
       · exact Or.inl ⟨hb, h3⟩
       · exact Or.inr ⟨hb, by omega⟩
   have hd : Disjoint L3' G' := by
     rw [disjoint_left]; intro b h1 h2; simp only [L3', G', mem_filter] at h1 h2; omega
   rw [← hu, card_union_of_disjoint hd]
 have hS'_pair : 3 * L3'.card + 3 * c4' + 7 * c5' + G'.card ≤ 78 := by
   have h156 := sum_pairs_sub_le_156 (S := S') (fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne)
   have hpt : ∀ b ∈ S', b.card * (b.card - 1) =
       (if 3 ≤ b.card then 6 else 0) +
       (if b.card = 4 then 6 else 0) +
       (if b.card = 5 then 14 else 0) +
       (if b.card = 2 then 2 else 0) := by
     intro b hb
     have h2 := hL.hcard b (hS'L hb); have h5 := hmax b (hS'L hb)
     interval_cases b.card <;> decide
   rw [sum_congr rfl hpt] at h156
   simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at h156
   dsimp only [L3', c4', c5', G'] at *; omega
 have hS'_vol : ∑ b ∈ S', b.card = 3 * L3'.card + c4' + 2 * c5' + 2 * G'.card := by
   have hpt : ∀ b ∈ S', b.card =
       (if 3 ≤ b.card then 3 else 0) +
       (if b.card = 4 then 1 else 0) +
       (if b.card = 5 then 2 else 0) +
       (if b.card = 2 then 2 else 0) := by
     intro b hb
     have h2 := hL.hcard b (hS'L hb); have h5 := hmax b (hS'L hb)
     interval_cases b.card <;> decide
   rw [sum_congr rfl hpt]
   simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
   dsimp only [L3', c4', c5', G']; omega
 have hdeg_bal : ∀ v : Fin 13, 2 * deg (L3 L) v + deg G' v ≤ 12 := by
   intro v
   have h12 := sum_inc_card_sub_one_eq_12 hL v
   have hsub : inc (L3 L) v ∪ inc G' v ⊆ inc L v := by
     intro b hb; rw [mem_union] at hb
     rcases hb with h1 | h2
     · rw [inc, mem_filter] at h1 ⊢; exact ⟨(mem_filter.mp h1.1).1, h1.2⟩
     · rw [inc, mem_filter] at h2 ⊢; exact ⟨hS'L (mem_filter.mp h2.1).1, h2.2⟩
   have hdisj : Disjoint (inc (L3 L) v) (inc G' v) := by
     rw [disjoint_left]; intro b h1 h2
     rw [inc, mem_filter, L3, mem_filter] at h1
     rw [inc, mem_filter] at h2
     have := (mem_filter.mp h2.1).2; omega
   have hle := sum_le_sum_of_subset_of_nonneg (f := fun b => b.card - 1) hsub fun _ _ _ => Nat.zero_le _
   rw [sum_union hdisj, h12] at hle
   have h1 : 2 * deg (L3 L) v ≤ ∑ b ∈ inc (L3 L) v, (b.card - 1) := by
     calc 2 * deg (L3 L) v = ∑ _b ∈ inc (L3 L) v, 2 := by rw [deg, sum_const, smul_eq_mul, mul_comm]
       _ ≤ ∑ b ∈ inc (L3 L) v, (b.card - 1) := sum_le_sum fun b hb => by
           have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
   have h2 : deg G' v ≤ ∑ b ∈ inc G' v, (b.card - 1) := by
     calc deg G' v = ∑ _b ∈ inc G' v, 1 := by rw [deg, sum_const, smul_eq_mul, mul_one]
       _ ≤ ∑ b ∈ inc G' v, (b.card - 1) := sum_le_sum fun b hb => by
           have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
   omega
 have hdegS'_le : ∀ v : Fin 13, deg S' v ≤ deg (L3 L) v + deg G' v := by
   intro v
   have hsub : inc S' v ⊆ inc (L3 L) v ∪ inc G' v := by
     intro b hb; rw [inc, mem_filter] at hb
     have h2 := hL.hcard b (hS'L hb.1)
     by_cases h3 : 3 ≤ b.card
     · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L hb.1, h3⟩, hb.2⟩)
     · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb.1, by omega⟩, hb.2⟩)
   exact (card_le_card hsub).trans (card_union_le _ _)
 have hH9_deg : ∀ v ∈ H9, 6 ≤ deg G' v ∧ deg (L3 L) v ≤ 3 := by
   intro v hv
   have h9 : 9 ≤ deg S' v := (mem_filter.mp hv).2
   have h1 := hdegS'_le v
   have h2 := hdeg_bal v
   omega
 have hedge : ∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ G' →
     (u ∈ H9 ∨ v ∈ H9) ∧
     ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
     ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ G'.card) := by
   intro u v huv heG'
   have heS' : ({u, v} : Block) ∈ S' := (mem_filter.mp heG').1
   obtain ⟨h15, hdu12, hdv12, hvol, h88, h79⟩ := kempe_edge_bounds hL hmax hS'L hnot hmin huv heS'
   refine ⟨?_, ?_, ?_⟩
   ·
     by_contra hno
     push Not at hno
     have hdu8 : deg S' u ≤ 8 := by
       have : ¬ 9 ≤ deg S' u := fun h => hno.1 (mem_filter.mpr ⟨mem_univ u, h⟩); omega
     have hdv8 : deg S' v ≤ 8 := by
       have : ¬ 9 ≤ deg S' v := fun h => hno.2 (mem_filter.mpr ⟨mem_univ v, h⟩); omega
     by_cases h78 : deg S' u = 7 ∧ deg S' v = 8
     ·
       rw [h78.1, h78.2] at hvol; omega
     · by_cases h87 : deg S' u = 8 ∧ deg S' v = 7
       · rw [h87.1, h87.2] at hvol; omega
       ·
         have hu8 : deg S' u = 8 := by omega
         have hv8 : deg S' v = 8 := by omega
         have h39 := h88 hu8 hv8
         omega
   ·
     rintro ⟨hu6, hv9⟩
     rw [hu6, hv9] at hvol
     have hc40 : c4' = 0 := by omega
     have hc50 : c5' = 0 := by omega
     have hG18 : G'.card = 18 := by omega
     have hL3_20 : L3'.card = 20 := by omega
     have hS'eqL : S' = L := by
       have hE2ge18 : 18 ≤ (E2 L).card := hG18 ▸ card_le_card hG'sub
       have hL3eq : (L3 L).card = 20 := by omega
       have hE2eq : (E2 L).card = 18 := by omega
       have hL_split : L.card = (L3 L).card + (E2 L).card := by
         have hu' : L3 L ∪ E2 L = L := by
           ext b; simp only [L3, E2, mem_union, mem_filter]
           constructor
           · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
           · intro hb; have := hL.hcard b hb
             by_cases h3 : 3 ≤ b.card
             · exact Or.inl ⟨hb, h3⟩
             · exact Or.inr ⟨hb, by omega⟩
         have hd' : Disjoint (L3 L) (E2 L) := by
           rw [disjoint_left]; intro b h1 h2; simp only [L3, E2, mem_filter] at h1 h2; omega
         conv_lhs => rw [← hu']
         exact card_union_of_disjoint hd'
       exact eq_of_subset_of_card_le hS'L (by omega)
     have h12 := sum_inc_card_sub_one_eq_12 hL u
     rw [← hS'eqL] at h12
     have hle11 : ∑ b ∈ inc S' u, (b.card - 1) ≤ 11 := by
       have hall3 : ∀ b ∈ inc S' u, b.card ≤ 3 := by
         intro b hb
         have hbS' := (mem_filter.mp hb).1
         have h5 := hmax b (hS'L hbS')
         by_contra h4; push Not at h4
         by_cases hb4 : b.card = 4
         · have : 0 < c4' := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbS', hb4⟩⟩; omega
         · have : 0 < c5' := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbS', by omega⟩⟩; omega
       have he_in : ({u, v} : Block) ∈ inc S' u := mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩
       have hs := add_sum_erase (inc S' u) (fun b => b.card - 1) he_in
       have her : ∑ b ∈ (inc S' u).erase ({u, v} : Block), (b.card - 1) ≤ 2 * (deg S' u - 1) := by
         calc ∑ b ∈ (inc S' u).erase ({u, v} : Block), (b.card - 1)
             ≤ ∑ _b ∈ (inc S' u).erase ({u, v} : Block), 2 :=
               sum_le_sum fun b hb => by have := hall3 b (mem_of_mem_erase hb); omega
           _ = 2 * (deg S' u - 1) := by
               rw [sum_const, smul_eq_mul, card_erase_of_mem he_in, mul_comm]; rfl
       rw [card_pair huv] at hs
       omega
     omega
   ·
     rintro ⟨hu7, hv9⟩
     have h36 := h79 hu7 hv9
     omega
 exact ⟨hdeg_bal, hH9_deg, hedge⟩
private lemma card_insert_le3 {α : Type*} [DecidableEq α] (a b c : α) :
   ({a, b, c} : Finset α).card ≤ 3 := by
 have h1 := card_insert_le a {b, c}; have h2 := card_insert_le b {c}; rw [card_singleton] at h2; omega
def IsBounded6 (L : Space) (c : Block → Fin 13) : Prop :=
 IsProper (L3 L) 13 c ∧
 (∀ γ : Fin 13, ((L3 L).filter (fun b => c b = γ)).card ≤ 2) ∧
 (∀ b ∈ L3 L, 4 ≤ b.card → ((L3 L).filter (fun a => c a = c b)).card = 1)
def U3 (L : Space) (c : Block → Fin 13) (v : Fin 13) : Finset (Fin 13) :=
 (inc (L3 L) v).image c
def F13 (L : Space) (c : Block → Fin 13) (v : Fin 13) : Finset (Fin 13) :=
 univ \ U3 L c v
lemma card_U3_eq {L : Space} {c : Block → Fin 13} (hc : IsProper (L3 L) 13 c) (v : Fin 13) :
   (U3 L c v).card = deg (L3 L) v := by
 apply card_image_of_injOn
 intro a ha b hb heq; by_contra hne
 have ha' := mem_filter.mp (mem_coe.mp ha); have hb' := mem_filter.mp (mem_coe.mp hb)
 exact hc a ha'.1 b hb'.1 hne ⟨v, mem_inter.mpr ⟨ha'.2, hb'.2⟩⟩ heq
lemma card_F13_eq {L : Space} {c : Block → Fin 13} (hc : IsProper (L3 L) 13 c) (v : Fin 13) :
   (F13 L c v).card = 13 - deg (L3 L) v := by
 rw [F13, card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_U3_eq hc v]
lemma bounded6_coloring_L3 {L : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hL3 : 20 ≤ (L3 L).card) (hE2 : 8 ≤ (E2 L).card) :
   ∃ c : Block → Fin 13, IsBounded6 L c := by
 set H3 := L.filter (fun b => b.card = 3)
 set H45 := L.filter (fun b => 4 ≤ b.card)
 have hsplit : H3 ∪ H45 = L3 L ∧ Disjoint H3 H45 := by
   refine ⟨?_, ?_⟩
   · ext b; simp only [H3, H45, L3, mem_union, mem_filter]; constructor
     · rintro (⟨h, h3⟩ | ⟨h, h4⟩) <;> exact ⟨h, by omega⟩
     · rintro ⟨h, h3⟩
       by_cases h4 : 4 ≤ b.card
       · exact Or.inr ⟨h, h4⟩
       · exact Or.inl ⟨h, by omega⟩
   · rw [disjoint_left]; intro b h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
 have hcard_split : H3.card + H45.card = (L3 L).card := by
   rw [← card_union_of_disjoint hsplit.2, hsplit.1]
 have hbud := pair_budget_le_five hL hmax
 have hH45_eq : H45.card = (L.filter (fun b => b.card = 4)).card + (L.filter (fun b => b.card = 5)).card := by
   have hun : L.filter (fun b => b.card = 4) ∪ L.filter (fun b => b.card = 5) = H45 := by
     ext b; simp only [H45, mem_union, mem_filter]; constructor
     · rintro (⟨h, h4⟩ | ⟨h, h5⟩) <;> exact ⟨h, by omega⟩
     · rintro ⟨h, h4⟩
       have := hmax b h
       by_cases h5 : b.card = 5
       · exact Or.inr ⟨h, h5⟩
       · exact Or.inl ⟨h, by omega⟩
   have hd : Disjoint (L.filter (fun b => b.card = 4)) (L.filter (fun b => b.card = 5)) := by
     rw [disjoint_left]; intro b h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
   rw [← card_union_of_disjoint hd, hun]
 have hsum23 : H3.card + 2 * H45.card ≤ 23 := by omega
 have hH45_le3 : H45.card ≤ 3 := by omega
 set Pairs : Finset Space := (H3.powersetCard 2).filter (fun P => ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b)
 set Matchings : Finset (Finset Space) := Pairs.powerset.filter (fun M => Set.PairwiseDisjoint (M : Set Space) id)
 have hemp : (∅ : Finset Space) ∈ Matchings :=
   mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩
 obtain ⟨M, hM_in, hM_max⟩ := exists_max_image Matchings Finset.card ⟨∅, hemp⟩
 have hM_sub : M ⊆ Pairs := mem_powerset.mp (mem_filter.mp hM_in).1
 have hM_pd : Set.PairwiseDisjoint (M : Set Space) id := (mem_filter.mp hM_in).2
 set V : Space := M.biUnion id
 set U : Space := H3 \ V
 have hP_spec : ∀ P ∈ M, P ⊆ H3 ∧ P.card = 2 ∧ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b := fun P hP => by
   have h1 := mem_filter.mp (hM_sub hP); have h2 := mem_powersetCard.mp h1.1
   exact ⟨h2.1, h2.2, h1.2⟩
 have hV_sub : V ⊆ H3 := biUnion_subset.mpr fun P hP => (hP_spec P hP).1
 have hV_card : V.card = 2 * M.card := by
   rw [card_biUnion hM_pd]
   simp only [id_eq]
   rw [sum_congr rfl fun P hP => (hP_spec P hP).2.1, sum_const, smul_eq_mul, mul_comm]
 have hUV : U.card + 2 * M.card = H3.card := by
   have h1 : U.card = H3.card - V.card := by rw [card_sdiff, inter_eq_left.mpr hV_sub]
   have h2 := card_le_card hV_sub; omega
 have hbound13 : H45.card + M.card + U.card ≤ 13 := by
   by_contra hbig
   have hU5 : 5 ≤ U.card := by omega
   have hH3_card3 : ∀ a ∈ H3, a.card = 3 := fun a ha => (mem_filter.mp ha).2
   have hU_sub_H3 : U ⊆ H3 := sdiff_subset
   have hU_sub_L : U ⊆ L := fun a ha => (mem_filter.mp (hU_sub_H3 ha)).1
   have hH3_inter : ∀ a ∈ H3, ∀ b ∈ H3, a ≠ b → (a ∩ b).card ≤ 1 :=
     fun a ha b hb hne => hL.hinter a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
   have hU_inter : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (a ∩ b).card ≤ 1 :=
     fun a ha b hb hne => hH3_inter a (hU_sub_H3 ha) b (hU_sub_H3 hb) hne
   have hmkPair : ∀ a ∈ H3, ∀ b ∈ H3, Disjoint a b → ({a, b} : Space) ∈ Pairs := fun a ha b hb hd => by
     have hne : a ≠ b := fun h => by
       have hd' : Disjoint a a := h ▸ hd
       have h3 := hH3_card3 a ha; rw [disjoint_self.mp hd', bot_eq_empty, card_empty] at h3; omega
     refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, ?_⟩
     · intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
     · intro x hx y hy hxy; rw [mem_insert, mem_singleton] at hx hy
       rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
       · exact (hxy rfl).elim
       · exact hd
       · exact hd.symm
       · exact (hxy rfl).elim
   have hU_hit : ∀ a ∈ U, ∀ b ∈ U, ¬ Disjoint a b := by
     intro a ha b hb hd
     have hPin : ({a, b} : Space) ∈ Pairs := hmkPair a (hU_sub_H3 ha) b (hU_sub_H3 hb) hd
     have hdisjM : ∀ P ∈ M, Disjoint ({a, b} : Space) P := fun P hP => by
       rw [disjoint_left]; intro x hx hxP
       rw [mem_insert, mem_singleton] at hx
       rcases hx with rfl | rfl
       · exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨P, hP, hxP⟩)
       · exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨P, hP, hxP⟩)
     have hnotM : ({a, b} : Space) ∉ M := fun h => by
       have h1 : ({a, b} : Space) = ∅ := disjoint_self.mp (hdisjM _ h)
       exact notMem_empty a (h1 ▸ mem_insert_self a {b})
     have hM' : insert ({a, b} : Space) M ∈ Matchings := by
       refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hPin hM_sub), ?_⟩
       intro P hP Q hQ hPQ
       rw [mem_coe, mem_insert] at hP hQ
       rcases hP with rfl | hP <;> rcases hQ with rfl | hQ
       · exact (hPQ rfl).elim
       · exact hdisjM Q hQ
       · exact (hdisjM P hP).symm
       · exact hM_pd hP hQ hPQ
     have hle := hM_max _ hM'
     rw [card_insert_of_notMem hnotM] at hle; omega
   set Hit4 := (H3 \ U).filter (fun y => U.card - 1 ≤ (U.filter (fun a => ¬ Disjoint y a)).card)
   have hM_le_Hit4 : M.card ≤ Hit4.card := by
     have hex_hit : ∀ P ∈ M, ∃ y ∈ P, y ∈ Hit4 := by
       intro P hP
       obtain ⟨y, z, hyz, hPeq⟩ := card_eq_two.mp (hP_spec P hP).2.1
       have hyP : y ∈ P := hPeq.symm ▸ mem_insert_self y {z}
       have hzP : z ∈ P := hPeq.symm ▸ mem_insert_of_mem (mem_singleton_self z)
       have hyV : y ∈ V := mem_biUnion.mpr ⟨P, hP, hyP⟩
       have hzV : z ∈ V := mem_biUnion.mpr ⟨P, hP, hzP⟩
       have hyHU : y ∈ H3 \ U := mem_sdiff.mpr ⟨(hP_spec P hP).1 hyP, fun h => (mem_sdiff.mp h).2 hyV⟩
       have hzHU : z ∈ H3 \ U := mem_sdiff.mpr ⟨(hP_spec P hP).1 hzP, fun h => (mem_sdiff.mp h).2 hzV⟩
       by_contra hnone; push Not at hnone
       have hy_lt : (U.filter (fun a => ¬ Disjoint y a)).card < U.card - 1 := by
         have := hnone y hyP; dsimp only [Hit4] at this; rw [mem_filter] at this; push Not at this; exact this hyHU
       have hz_lt : (U.filter (fun a => ¬ Disjoint z a)).card < U.card - 1 := by
         have := hnone z hzP; dsimp only [Hit4] at this; rw [mem_filter] at this; push Not at this; exact this hzHU
       have hDy2 : 2 ≤ (U.filter (fun a => Disjoint y a)).card := by
         have := card_filter_add_card_filter_not (s := U) (p := fun a => Disjoint y a); omega
       have hDz2 : 2 ≤ (U.filter (fun a => Disjoint z a)).card := by
         have := card_filter_add_card_filter_not (s := U) (p := fun a => Disjoint z a); omega
       obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (U.filter (fun a => Disjoint y a)).card)
       obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < (U.filter (fun a => Disjoint z a)).card) a
       rw [mem_filter] at ha hb
       set M0 := M.erase P
       have hPya : ({y, a} : Space) ∈ Pairs := hmkPair y ((hP_spec P hP).1 hyP) a (hU_sub_H3 ha.1) ha.2
       have hPzb : ({z, b} : Space) ∈ Pairs := hmkPair z ((hP_spec P hP).1 hzP) b (hU_sub_H3 hb.1) hb.2
       have hdisj_ab : Disjoint ({y, a} : Space) ({z, b} : Space) := by
         rw [disjoint_left]; intro w hw1 hw2; rw [mem_insert, mem_singleton] at hw1 hw2
         rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
         · exact hyz h
         · exact (mem_sdiff.mp hb.1).2 (h ▸ hyV)
         · exact (mem_sdiff.mp ha.1).2 (h.symm ▸ hzV)
         · exact hba h.symm
       have hdisj_M0 : ∀ Q ∈ M0, Disjoint ({y, a} : Space) Q ∧ Disjoint ({z, b} : Space) Q := fun Q hQ => by
         have hQne := ne_of_mem_erase hQ; have hQM := mem_of_mem_erase hQ
         have hPQ := hM_pd hP hQM hQne.symm
         constructor <;> rw [disjoint_left] <;> intro w hw1 hwQ <;> rw [mem_insert, mem_singleton] at hw1
         · rcases hw1 with rfl | rfl
           · exact disjoint_left.mp hPQ hyP hwQ
           · exact (mem_sdiff.mp ha.1).2 (mem_biUnion.mpr ⟨Q, hQM, hwQ⟩)
         · rcases hw1 with rfl | rfl
           · exact disjoint_left.mp hPQ hzP hwQ
           · exact (mem_sdiff.mp hb.1).2 (mem_biUnion.mpr ⟨Q, hQM, hwQ⟩)
       have hya_not : ({y, a} : Space) ∉ insert ({z, b} : Space) M0 := by
         rw [mem_insert]; rintro (h | h)
         · exact disjoint_left.mp hdisj_ab (mem_insert_self y {a}) (h ▸ mem_insert_self y {a})
         · exact disjoint_left.mp (hdisj_M0 _ h).1 (mem_insert_self y {a}) (mem_insert_self y {a})
       have hzb_not : ({z, b} : Space) ∉ M0 := fun h =>
         disjoint_left.mp (hdisj_M0 _ h).2 (mem_insert_self z {b}) (mem_insert_self z {b})
       have hM' : insert ({y, a} : Space) (insert ({z, b} : Space) M0) ∈ Matchings := by
         refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hPya (insert_subset hPzb ((erase_subset P M).trans hM_sub))), ?_⟩
         intro Q₁ h1 Q₂ h2 hne12
         rw [mem_coe, mem_insert, mem_insert] at h1 h2
         rcases h1 with rfl | rfl | h1 <;> rcases h2 with rfl | rfl | h2
         · exact (hne12 rfl).elim
         · exact hdisj_ab
         · exact (hdisj_M0 Q₂ h2).1
         · exact hdisj_ab.symm
         · exact (hne12 rfl).elim
         · exact (hdisj_M0 Q₂ h2).2
         · exact (hdisj_M0 Q₁ h1).1.symm
         · exact (hdisj_M0 Q₁ h1).2.symm
         · exact hM_pd (mem_of_mem_erase h1) (mem_of_mem_erase h2) hne12
       have hle := hM_max _ hM'
       rw [card_insert_of_notMem hya_not, card_insert_of_notMem hzb_not, card_erase_of_mem hP] at hle
       have hMpos : 1 ≤ M.card := card_pos.mpr ⟨P, hP⟩
       omega
     let pick : Space → Block := fun P => if h : P ∈ M then Classical.choose (hex_hit P h) else ∅
     have hpick_mem : ∀ P ∈ M, pick P ∈ Hit4 := fun P hP => by
       dsimp only [pick]; rw [dif_pos hP]; exact (Classical.choose_spec (hex_hit P hP)).2
     have hpick_inj : Set.InjOn pick (M : Set Space) := fun P₁ h1 P₂ h2 heq => by
       by_contra hne
       have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
       have hp1 : pick P₁ ∈ P₁ := by dsimp only [pick]; rw [dif_pos h1']; exact (Classical.choose_spec (hex_hit P₁ h1')).1
       have hp2 : pick P₂ ∈ P₂ := by dsimp only [pick]; rw [dif_pos h2']; exact (Classical.choose_spec (hex_hit P₂ h2')).1
       exact disjoint_left.mp (hM_pd h1 h2 hne) hp1 (heq ▸ hp2)
     exact (card_image_of_injOn hpick_inj).symm.trans_le (card_le_card (image_subset_iff.mpr hpick_mem))
   by_cases hstar : ∃ p : Fin 13, ∀ a ∈ U, p ∈ a
   · obtain ⟨p, hp⟩ := hstar
     have hHit4_p : ∀ y ∈ Hit4, p ∈ y := by
       intro y hy
       by_contra hpy
       have hsub : U.filter (fun a => ¬ Disjoint y a) ⊆ y.biUnion (fun w => inc U w) := by
         intro a ha; rw [mem_filter] at ha
         obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => ha.2 (disjoint_iff_inter_eq_empty.mpr he))
         rw [mem_inter] at hw; exact mem_biUnion.mpr ⟨w, hw.1, mem_filter.mpr ⟨ha.1, hw.2⟩⟩
       have hdeg_le1 : ∀ w ∈ y, (inc U w).card ≤ 1 := fun w hw => by
         have hwp : w ≠ p := fun h => hpy (h ▸ hw)
         by_contra hgt1
         obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (inc U w).card)
         obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < (inc U w).card) a
         rw [inc, mem_filter] at ha hb
         exact hba (pair_eq_block_of_card_le_one hU_inter hwp hb.1 ha.1 hb.2 (hp b hb.1) ha.2 (hp a ha.1))
       have hle3 : (U.filter (fun a => ¬ Disjoint y a)).card ≤ 3 := by
         calc (U.filter (fun a => ¬ Disjoint y a)).card
             ≤ ∑ w ∈ y, (inc U w).card := (card_le_card hsub).trans card_biUnion_le
           _ ≤ ∑ _w ∈ y, 1 := sum_le_sum hdeg_le1
           _ = y.card := by simp
           _ = 3 := hH3_card3 y (mem_sdiff.mp (mem_filter.mp hy).1).1
       have := (mem_filter.mp hy).2; omega
     have hsub_inc : Hit4 ∪ U ⊆ inc H3 p := by
       intro a ha; rw [mem_union] at ha
       rcases ha with ha | ha
       · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ha).1).1, hHit4_p a ha⟩
       · exact mem_filter.mpr ⟨hU_sub_H3 ha, hp a ha⟩
     have hdisj_HU : Disjoint Hit4 U := by
       rw [disjoint_left]; intro a h1 h2; exact (mem_sdiff.mp (mem_filter.mp h1).1).2 h2
     have hdeg6 : (inc H3 p).card ≤ 6 := by
       have h12 := sum_inc_card_sub_one_le_12 (S := H3) hH3_inter p
       have h2 : ∑ a ∈ inc H3 p, (a.card - 1) = 2 * (inc H3 p).card := by
         have hpt : ∀ a ∈ inc H3 p, a.card - 1 = 2 := fun a ha => by have := hH3_card3 a (mem_filter.mp ha).1; omega
         rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
       omega
     have hle6 := (card_union_of_disjoint hdisj_HU).symm.trans_le ((card_le_card hsub_inc).trans hdeg6)
     omega
   ·
     push Not at hstar
     have hdegU_le3 : ∀ x : Fin 13, deg U x ≤ 3 := by
       intro x
       obtain ⟨a₀, ha₀U, hxa₀⟩ := hstar x
       have hhit_pt : ∀ b ∈ inc U x, ∃ w ∈ a₀, w ∈ b := fun b hb => by
         have hbU := (mem_filter.mp hb).1
         obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => hU_hit a₀ ha₀U b hbU (disjoint_iff_inter_eq_empty.mpr he))
         rw [mem_inter] at hw; exact ⟨w, hw.1, hw.2⟩
       let f : Block → Fin 13 := fun b => if h : b ∈ inc U x then Classical.choose (hhit_pt b h) else 0
       have hf_mem : ∀ b ∈ inc U x, f b ∈ a₀ := fun b hb => by
         dsimp only [f]; rw [dif_pos hb]; exact (Classical.choose_spec (hhit_pt b hb)).1
       have hf_inj : Set.InjOn f (inc U x : Set Block) := fun b₁ h1 b₂ h2 heq => by
         have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
         have hs1 : f b₁ ∈ a₀ ∧ f b₁ ∈ b₁ := by dsimp only [f]; rw [dif_pos h1']; exact Classical.choose_spec (hhit_pt b₁ h1')
         have hs2 : f b₂ ∈ a₀ ∧ f b₂ ∈ b₂ := by dsimp only [f]; rw [dif_pos h2']; exact Classical.choose_spec (hhit_pt b₂ h2')
         have hne : x ≠ f b₁ := fun h => hxa₀ (h ▸ hs1.1)
         exact pair_eq_block_of_card_le_one hU_inter hne (mem_filter.mp h1').1 (mem_filter.mp h2').1
           (mem_filter.mp h1').2 hs1.2 (mem_filter.mp h2').2 (heq ▸ hs2.2)
       exact (card_image_of_injOn hf_inj).symm.trans_le ((card_le_card (image_subset_iff.mpr hf_mem)).trans_eq (hH3_card3 a₀ (hU_sub_H3 ha₀U)))
     have hex_deg3 : ∃ x₀ : Fin 13, deg U x₀ = 3 := by
       obtain ⟨a₀, ha₀U⟩ := card_pos.mp (by omega : 0 < U.card)
       have hsub : U.erase a₀ ⊆ a₀.biUnion (fun x => (inc U x).erase a₀) := fun b hb => by
         have hne := ne_of_mem_erase hb; have hbU := mem_of_mem_erase hb
         obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => hU_hit a₀ ha₀U b hbU (disjoint_iff_inter_eq_empty.mpr he))
         rw [mem_inter] at hw; exact mem_biUnion.mpr ⟨w, hw.1, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hbU, hw.2⟩⟩⟩
       have hge4 : 4 ≤ ∑ x ∈ a₀, (deg U x - 1) := by
         have h1 := (card_le_card hsub).trans card_biUnion_le
         rw [card_erase_of_mem ha₀U] at h1
         have heq : ∑ x ∈ a₀, ((inc U x).erase a₀).card = ∑ x ∈ a₀, (deg U x - 1) :=
           sum_congr rfl fun x hx => card_erase_of_mem (mem_filter.mpr ⟨ha₀U, hx⟩)
         rw [heq] at h1; omega
       by_contra hnone; push Not at hnone
       have hle3 : ∑ x ∈ a₀, (deg U x - 1) ≤ 3 := by
         calc ∑ x ∈ a₀, (deg U x - 1) ≤ ∑ _x ∈ a₀, 1 := sum_le_sum fun x _ => by
                 have := hdegU_le3 x; have := hnone x; omega
           _ = a₀.card := by simp
           _ = 3 := hH3_card3 a₀ (hU_sub_H3 ha₀U)
       omega
     obtain ⟨x₀, hx₀3⟩ := hex_deg3
     set S₀ := inc U x₀
     set F := insert x₀ (S₀.biUnion (fun a => a.erase x₀))
     have hS₀_pd : Set.PairwiseDisjoint (S₀ : Set Block) (fun a => a.erase x₀) :=
       pairwiseDisjoint_inc_erase hU_inter x₀
     have hF7 : F.card = 7 := by
       have hnot : x₀ ∉ S₀.biUnion (fun a => a.erase x₀) := by
         rw [mem_biUnion]; rintro ⟨a, _, hx⟩; exact (mem_erase.mp hx).1 rfl
       rw [card_insert_of_notMem hnot, card_biUnion hS₀_pd]
       have hpt : ∀ a ∈ S₀, (a.erase x₀).card = 2 := fun a ha => by
         rw [card_erase_of_mem (mem_filter.mp ha).2, hH3_card3 a (hU_sub_H3 (mem_filter.mp ha).1)]
       have hS₀3 : S₀.card = 3 := hx₀3
       rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hS₀3]
     have hU_sub_F : ∀ b ∈ U, b ⊆ F := by
       intro b hb
       by_cases hx₀b : x₀ ∈ b
       · intro w hw
         by_cases hwx : w = x₀
         · exact hwx ▸ mem_insert_self x₀ _
         · exact mem_insert_of_mem (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb, hx₀b⟩, mem_erase.mpr ⟨hwx, hw⟩⟩)
       ·
         have hhitS₀ : ∀ a ∈ S₀, ∃ w ∈ a.erase x₀, w ∈ b := fun a ha => by
           obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => hU_hit a (mem_filter.mp ha).1 b hb (disjoint_iff_inter_eq_empty.mpr he))
           rw [mem_inter] at hw; exact ⟨w, mem_erase.mpr ⟨fun h => hx₀b (h ▸ hw.2), hw.1⟩, hw.2⟩
         let g : Block → Fin 13 := fun a => if h : a ∈ S₀ then Classical.choose (hhitS₀ a h) else 0
         have hg_mem : ∀ a ∈ S₀, g a ∈ b ∩ F := fun a ha => by
           have hs : g a ∈ a.erase x₀ ∧ g a ∈ b := by dsimp only [g]; rw [dif_pos ha]; exact Classical.choose_spec (hhitS₀ a ha)
           exact mem_inter.mpr ⟨hs.2, mem_insert_of_mem (mem_biUnion.mpr ⟨a, ha, hs.1⟩)⟩
         have hg_inj : Set.InjOn g (S₀ : Set Block) := fun a₁ h1 a₂ h2 heq => by
           by_contra hne
           have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
           have hs1 : g a₁ ∈ a₁.erase x₀ := by dsimp only [g]; rw [dif_pos h1']; exact (Classical.choose_spec (hhitS₀ a₁ h1')).1
           have hs2 : g a₂ ∈ a₂.erase x₀ := by dsimp only [g]; rw [dif_pos h2']; exact (Classical.choose_spec (hhitS₀ a₂ h2')).1
           exact disjoint_left.mp (hS₀_pd h1 h2 hne) hs1 (heq ▸ hs2)
         have hge3 : 3 ≤ (b ∩ F).card := by
           have := (card_image_of_injOn hg_inj).symm.trans_le (card_le_card (image_subset_iff.mpr hg_mem))
           have hS₀3 : S₀.card = 3 := hx₀3
           rw [hS₀3] at this; exact this
         have heq : b ∩ F = b := eq_of_subset_of_card_le inter_subset_left (by rw [hH3_card3 b (hU_sub_H3 hb)]; omega)
         exact heq ▸ inter_subset_right
     have hHit4_ge2 : ∀ y ∈ Hit4, 2 ≤ (y ∩ F).card := by
       intro y hy
       by_contra hlt2
       have hle1 : (y ∩ F).card ≤ 1 := by omega
       have hhit_le3 : (U.filter (fun a => ¬ Disjoint y a)).card ≤ 3 := by
         rcases (by omega : (y ∩ F).card = 0 ∨ (y ∩ F).card = 1) with h0 | h1
         · have hemp : y ∩ F = ∅ := card_eq_zero.mp h0
           have : U.filter (fun a => ¬ Disjoint y a) = ∅ := by
             rw [eq_empty_iff_forall_notMem]; intro a ha; rw [mem_filter] at ha
             obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => ha.2 (disjoint_iff_inter_eq_empty.mpr he))
             rw [mem_inter] at hw; exact notMem_empty w (hemp ▸ mem_inter.mpr ⟨hw.1, hU_sub_F a ha.1 hw.2⟩)
           rw [this, card_empty]; omega
         · obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
           have hsub : U.filter (fun a => ¬ Disjoint y a) ⊆ inc U w := fun a ha => by
             rw [mem_filter] at ha
             obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr (fun he => ha.2 (disjoint_iff_inter_eq_empty.mpr he))
             rw [mem_inter] at hz
             have hzw : z = w := mem_singleton.mp (hw_eq ▸ mem_inter.mpr ⟨hz.1, hU_sub_F a ha.1 hz.2⟩)
             exact mem_filter.mpr ⟨ha.1, hzw ▸ hz.2⟩
           exact (card_le_card hsub).trans (hdegU_le3 w)
       have := (mem_filter.mp hy).2; omega
     have hdisj_UH : Disjoint U Hit4 := by
       rw [disjoint_left]; intro a h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
     have hpair_F := sum_pairs_in_subset (S := U ∪ Hit4) (fun a ha b hb hne => by
       have hsub : U ∪ Hit4 ⊆ H3 := union_subset hU_sub_H3 (fun y hy => (mem_sdiff.mp (mem_filter.mp hy).1).1)
       exact hH3_inter a (hsub ha) b (hsub hb) hne) F
     rw [sum_union hdisj_UH, hF7] at hpair_F
     have hU_pairs : ∑ a ∈ U, (a ∩ F).card * ((a ∩ F).card - 1) = 6 * U.card := by
       have hpt : ∀ a ∈ U, (a ∩ F).card * ((a ∩ F).card - 1) = 6 := fun a ha => by
         rw [inter_eq_left.mpr (hU_sub_F a ha), hH3_card3 a (hU_sub_H3 ha)]
       rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
     have hHit_pairs : 2 * Hit4.card ≤ ∑ y ∈ Hit4, (y ∩ F).card * ((y ∩ F).card - 1) := by
       calc 2 * Hit4.card = ∑ _y ∈ Hit4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
         _ ≤ ∑ y ∈ Hit4, (y ∩ F).card * ((y ∩ F).card - 1) := sum_le_sum fun y hy => by
             have h2 := hHit4_ge2 y hy
             exact Nat.mul_le_mul h2 (by omega : 1 ≤ (y ∩ F).card - 1)
     by_cases hU6 : 6 ≤ U.card
     ·
       omega
     ·
       have hU5eq : U.card = 5 := by omega
       have hnot_deg3 : ∀ z ∈ F, deg U z = 3 → ∀ y ∈ Hit4, z ∉ y := by
         intro z hzF hz3 y hy hzy
         have hFz : insert z ((inc U z).biUnion (fun a => a.erase z)) = F := by
           apply eq_of_subset_of_card_le
           · refine insert_subset hzF (biUnion_subset.mpr fun a ha => ?_)
             exact (erase_subset z a).trans (hU_sub_F a (mem_filter.mp ha).1)
           · have hnotz : z ∉ (inc U z).biUnion (fun a => a.erase z) := by
               rw [mem_biUnion]; rintro ⟨a, _, hw⟩; exact (mem_erase.mp hw).1 rfl
             rw [card_insert_of_notMem hnotz, card_biUnion (pairwiseDisjoint_inc_erase hU_inter z)]
             have hpt : ∀ a ∈ inc U z, (a.erase z).card = 2 := fun a ha => by
               rw [card_erase_of_mem (mem_filter.mp ha).2, hH3_card3 a (hU_sub_H3 (mem_filter.mp ha).1)]
             have hz3' : (inc U z).card = 3 := hz3
             rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hz3', hF7]
         obtain ⟨w, hw, hwz⟩ := exists_mem_ne (by have := hHit4_ge2 y hy; omega : 1 < (y ∩ F).card) z
         rw [mem_inter] at hw
         have hw_bi : w ∈ (inc U z).biUnion (fun a => a.erase z) := by
           have := hFz.symm ▸ hw.2; rw [mem_insert] at this; exact this.resolve_left hwz
         rw [mem_biUnion] at hw_bi; obtain ⟨a, ha, hwa⟩ := hw_bi
         have haU := (mem_filter.mp ha).1; have hyH3 := (mem_sdiff.mp (mem_filter.mp hy).1).1
         have heq : y = a := pair_eq_block_of_card_le_one hH3_inter hwz.symm hyH3 (hU_sub_H3 haU)
           hzy hw.1 (mem_filter.mp ha).2 (mem_of_mem_erase hwa)
         exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (heq ▸ haU)
       have hrem2 : (U \ S₀).card = 2 := by
         have hS₀sub : S₀ ⊆ U := filter_subset _ U
         have hS₀3 : S₀.card = 3 := hx₀3
         rw [card_sdiff, inter_eq_left.mpr hS₀sub, hU5eq, hS₀3]
       obtain ⟨b₁, b₂, hb12, hrem_eq⟩ := card_eq_two.mp hrem2
       have hb₁R : b₁ ∈ U \ S₀ := hrem_eq.symm ▸ mem_insert_self b₁ {b₂}
       have hb₂R : b₂ ∈ U \ S₀ := hrem_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b₂)
       have hb₁U : b₁ ∈ U := (mem_sdiff.mp hb₁R).1; have hb₂U : b₂ ∈ U := (mem_sdiff.mp hb₂R).1
       have hx₀b1 : x₀ ∉ b₁ := fun h => (mem_sdiff.mp hb₁R).2 (mem_filter.mpr ⟨hb₁U, h⟩)
       have hx₀b2 : x₀ ∉ b₂ := fun h => (mem_sdiff.mp hb₂R).2 (mem_filter.mpr ⟨hb₂U, h⟩)
       obtain ⟨x₁, hx₁⟩ := nonempty_iff_ne_empty.mpr (fun he => hU_hit b₁ hb₁U b₂ hb₂U (disjoint_iff_inter_eq_empty.mpr he))
       rw [mem_inter] at hx₁
       have hx₁0 : x₁ ≠ x₀ := fun h => hx₀b1 (h ▸ hx₁.1)
       have hx₁F : x₁ ∈ F := hU_sub_F b₁ hb₁U hx₁.1
       have hx₁_bi : x₁ ∈ S₀.biUnion (fun a => a.erase x₀) := (mem_insert.mp hx₁F).resolve_left hx₁0
       rw [mem_biUnion] at hx₁_bi; obtain ⟨a_s, hasS₀, hx₁as⟩ := hx₁_bi
       have hasU : a_s ∈ U := (mem_filter.mp hasS₀).1
       have hx₀as : x₀ ∈ a_s := (mem_filter.mp hasS₀).2
       have hx₁_deg3 : deg U x₁ = 3 := by
         have hsub3 : ({a_s, b₁, b₂} : Space) ⊆ inc U x₁ := by
           intro a ha; simp only [mem_insert, mem_singleton] at ha
           rcases ha with rfl | rfl | rfl
           · exact mem_filter.mpr ⟨hasU, mem_of_mem_erase hx₁as⟩
           · exact mem_filter.mpr ⟨hb₁U, hx₁.1⟩
           · exact mem_filter.mpr ⟨hb₂U, hx₁.2⟩
         have ha_ne1 : a_s ≠ b₁ := fun h => hx₀b1 (h ▸ hx₀as)
         have ha_ne2 : a_s ≠ b₂ := fun h => hx₀b2 (h ▸ hx₀as)
         have hc3 : ({a_s, b₁, b₂} : Space).card = 3 := by
           rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
           · simp only [mem_singleton]; exact hb12
           · simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha_ne1, ha_ne2⟩
         have hle3 : (inc U x₁).card ≤ 3 := hdegU_le3 x₁
         have hge3 := hc3 ▸ card_le_card hsub3; rw [deg]; omega
       have has_er2 : (a_s.erase x₀).card = 2 := by rw [card_erase_of_mem hx₀as, hH3_card3 a_s (hU_sub_H3 hasU)]
       obtain ⟨o, ho_er, hox1⟩ := exists_mem_ne (by omega : 1 < (a_s.erase x₀).card) x₁
       have hox0 : o ≠ x₀ := (mem_erase.mp ho_er).1
       have ho_as : o ∈ a_s := mem_of_mem_erase ho_er
       have hoF : o ∈ F := hU_sub_F a_s hasU ho_as
       have ho_deg1 : deg U o = 1 := by
         have hsub1 : inc U o ⊆ {a_s} := by
           intro a ha; rw [mem_singleton]; rw [inc, mem_filter] at ha
           by_cases haS : a ∈ S₀
           · exact pair_eq_block_of_card_le_one hU_inter hox0 ha.1 hasU ha.2 (mem_filter.mp haS).2 ho_as hx₀as
           · have haR : a ∈ U \ S₀ := mem_sdiff.mpr ⟨ha.1, haS⟩
             rw [hrem_eq, mem_insert, mem_singleton] at haR
             rcases haR with rfl | rfl
             · exact pair_eq_block_of_card_le_one hU_inter hox1 ha.1 hasU ha.2 hx₁.1 ho_as (mem_of_mem_erase hx₁as)
             · exact pair_eq_block_of_card_le_one hU_inter hox1 ha.1 hasU ha.2 hx₁.2 ho_as (mem_of_mem_erase hx₁as)
         have hge1 : 1 ≤ (inc U o).card := card_pos.mpr ⟨a_s, mem_filter.mpr ⟨hasU, ho_as⟩⟩
         have hle1 := (card_le_card hsub1).trans_eq (card_singleton a_s); rw [deg]; omega
       set F'' := F \ {x₀, x₁, o}
       have hF''4 : F''.card = 4 := by
         have hsub3 : ({x₀, x₁, o} : Block) ⊆ F := by
           intro w hw; simp only [mem_insert, mem_singleton] at hw
           rcases hw with rfl | rfl | rfl
           · exact mem_insert_self w _
           · exact hx₁F
           · exact hoF
         have hc3 : ({x₀, x₁, o} : Block).card = 3 := by
           rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
           · simp only [mem_singleton]; exact hox1.symm
           · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hx₁0.symm, hox0.symm⟩
         rw [card_sdiff, inter_eq_left.mpr hsub3, hF7, hc3]
       have hU_er_in_F'' : ∀ a ∈ U.erase a_s, (a ∩ F'').card = 2 := by
         intro a ha
         have hane := ne_of_mem_erase ha; have haU := mem_of_mem_erase ha
         have ho_not : o ∉ a := fun hoa => hane (by
           have hsub1 : inc U o = {a_s} := by
             obtain ⟨u, hu⟩ := card_eq_one.mp ho_deg1
             have h1 : a_s ∈ ({u} : Space) := hu ▸ mem_filter.mpr ⟨hasU, ho_as⟩
             rw [mem_singleton] at h1; rw [hu, h1]
           exact mem_singleton.mp (hsub1 ▸ mem_filter.mpr ⟨haU, hoa⟩))
         by_cases haS : a ∈ S₀
         · have hx₁_not : x₁ ∉ a := fun h1 => hane (pair_eq_block_of_card_le_one hU_inter hx₁0 haU hasU
             h1 (mem_filter.mp haS).2 (mem_of_mem_erase hx₁as) hx₀as)
           have heq : a ∩ F'' = a.erase x₀ := by
             ext w; simp only [F'', mem_inter, mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
             constructor
             · rintro ⟨hwa, _, h1, _, _⟩; exact ⟨h1, hwa⟩
             · rintro ⟨hwx, hwa⟩; exact ⟨hwa, hU_sub_F a haU hwa, hwx, fun h => hx₁_not (h ▸ hwa), fun h => ho_not (h ▸ hwa)⟩
           rw [heq, card_erase_of_mem (mem_filter.mp haS).2, hH3_card3 a (hU_sub_H3 haU)]
         · have haR : a ∈ U \ S₀ := mem_sdiff.mpr ⟨haU, haS⟩
           rw [hrem_eq, mem_insert, mem_singleton] at haR
           have hx₀_not : x₀ ∉ a := fun h => haS (mem_filter.mpr ⟨haU, h⟩)
           have hx₁_in : x₁ ∈ a := by rcases haR with rfl | rfl; exact hx₁.1; exact hx₁.2
           have heq : a ∩ F'' = a.erase x₁ := by
             ext w; simp only [F'', mem_inter, mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
             constructor
             · rintro ⟨hwa, _, _, h2, _⟩; exact ⟨h2, hwa⟩
             · rintro ⟨hwx, hwa⟩; exact ⟨hwa, hU_sub_F a haU hwa, fun h => hx₀_not (h ▸ hwa), hwx, fun h => ho_not (h ▸ hwa)⟩
           rw [heq, card_erase_of_mem hx₁_in, hH3_card3 a (hU_sub_H3 haU)]
       have hHit4_F'' : ∀ y ∈ Hit4, 2 ≤ (y ∩ F'').card := by
         intro y hy
         have hx₀y : x₀ ∉ y := hnot_deg3 x₀ (mem_insert_self x₀ _) hx₀3 y hy
         have hx₁y : x₁ ∉ y := hnot_deg3 x₁ hx₁F hx₁_deg3 y hy
         have hsub : y ∩ F ⊆ insert o (y ∩ F'') := fun w hw => by
           rw [mem_inter] at hw; by_cases hwo : w = o
           · rw [hwo]; exact mem_insert_self o _
           · exact mem_insert_of_mem (mem_inter.mpr ⟨hw.1, mem_sdiff.mpr ⟨hw.2, by
               simp only [mem_insert, mem_singleton, not_or]
               exact ⟨fun h => hx₀y (h ▸ hw.1), fun h => hx₁y (h ▸ hw.1), hwo⟩⟩⟩)
         by_contra hlt2
         have hge2 := hHit4_ge2 y hy
         have h1 : (y ∩ F'').card = 1 := by
           have := (card_le_card hsub).trans (card_insert_le o (y ∩ F'')); omega
         obtain ⟨z, hz_eq⟩ := card_eq_one.mp h1
         have hz_in : z ∈ y ∩ F'' := hz_eq.symm ▸ mem_singleton_self z
         rw [mem_inter] at hz_in
         have hzF : z ∈ F := (mem_sdiff.mp hz_in.2).1
         have hz_deg2 : deg U z ≤ 2 := by
           have hle3 := hdegU_le3 z
           have hne3 : deg U z ≠ 3 := fun h3 => hnot_deg3 z hzF h3 y hy hz_in.1
           omega
         have hsub_hit : U.filter (fun a => ¬ Disjoint y a) ⊆ inc U o ∪ inc U z := fun a ha => by
           rw [mem_filter] at ha
           obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (fun he => ha.2 (disjoint_iff_inter_eq_empty.mpr he))
           rw [mem_inter] at hw
           have hw1 : w ∈ insert o (y ∩ F'') := hsub (mem_inter.mpr ⟨hw.1, hU_sub_F a ha.1 hw.2⟩)
           rw [hz_eq, mem_insert, mem_singleton] at hw1
           rcases hw1 with rfl | rfl
           · exact mem_union_left _ (mem_filter.mpr ⟨ha.1, hw.2⟩)
           · exact mem_union_right _ (mem_filter.mpr ⟨ha.1, hw.2⟩)
         have hle3 := (card_le_card hsub_hit).trans (card_union_le _ _)
         have hge4 := (mem_filter.mp hy).2
         rw [deg] at ho_deg1 hz_deg2; omega
       have hpair_F'' := sum_pairs_in_subset (S := U ∪ Hit4) (fun a ha b hb hne => by
         have hsub : U ∪ Hit4 ⊆ H3 := union_subset hU_sub_H3 (fun y hy => (mem_sdiff.mp (mem_filter.mp hy).1).1)
         exact hH3_inter a (hsub ha) b (hsub hb) hne) F''
       rw [sum_union hdisj_UH, hF''4] at hpair_F''
       have hU_ge8 : 8 ≤ ∑ a ∈ U, (a ∩ F'').card * ((a ∩ F'').card - 1) := by
         have hsub := sum_le_sum_of_subset_of_nonneg (f := fun a => (a ∩ F'').card * ((a ∩ F'').card - 1))
           (erase_subset a_s U) (fun _ _ _ => Nat.zero_le _)
         have heq8 : ∑ a ∈ U.erase a_s, (a ∩ F'').card * ((a ∩ F'').card - 1) = 8 := by
           have hpt : ∀ a ∈ U.erase a_s, (a ∩ F'').card * ((a ∩ F'').card - 1) = 2 := fun a ha => by
             rw [hU_er_in_F'' a ha]
           rw [sum_congr rfl hpt, sum_const, smul_eq_mul, card_erase_of_mem hasU, hU5eq]
         exact heq8.symm.trans_le hsub
       have hHit_ge : 2 * Hit4.card ≤ ∑ y ∈ Hit4, (y ∩ F'').card * ((y ∩ F'').card - 1) := by
         calc 2 * Hit4.card = ∑ _y ∈ Hit4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
           _ ≤ ∑ y ∈ Hit4, (y ∩ F'').card * ((y ∩ F'').card - 1) := sum_le_sum fun y hy => by
               have h2 := hHit4_F'' y hy
               exact Nat.mul_le_mul h2 (by omega : 1 ≤ (y ∩ F'').card - 1)
       omega
 set Parts : Finset Space := H45.image singleton ∪ (M ∪ U.image singleton)
 have hParts_le : Parts.card ≤ 13 := by
   have h1 := card_union_le (H45.image (singleton : Block → Space)) (M ∪ U.image (singleton : Block → Space))
   have h2 := card_union_le M (U.image (singleton : Block → Space))
   have h3 : (H45.image (singleton : Block → Space)).card ≤ H45.card := card_image_le
   have h4 : (U.image (singleton : Block → Space)).card ≤ U.card := card_image_le
   dsimp only [Parts]; omega
 have hParts_pd : Set.PairwiseDisjoint (Parts : Set Space) id := by
   have hdisj_MU : ∀ P ∈ M, ∀ a ∈ U, Disjoint P {a} := fun P hP a ha => by
     rw [disjoint_singleton_right]; exact fun h => (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨P, hP, h⟩)
   have hdisj_H45 : ∀ b ∈ H45, ∀ Q ∈ M ∪ U.image singleton, Disjoint ({b} : Space) Q := fun b hb Q hQ => by
     rw [disjoint_singleton_left]; intro hbQ
     have hbH3 : b ∈ H3 := by
       rw [mem_union] at hQ
       rcases hQ with hQM | hQU
       · exact (hP_spec Q hQM).1 hbQ
       · obtain ⟨u, huU, rfl⟩ := mem_image.mp hQU; exact (mem_singleton.mp hbQ) ▸ sdiff_subset huU
     exact disjoint_left.mp hsplit.2 hbH3 hb
   intro P hP Q hQ hPQ
   rw [mem_coe, mem_union] at hP hQ
   rcases hP with hP1 | hP2 <;> rcases hQ with hQ1 | hQ2
   · obtain ⟨b₁, _, rfl⟩ := mem_image.mp hP1; obtain ⟨b₂, _, rfl⟩ := mem_image.mp hQ1
     exact disjoint_singleton.mpr fun h => hPQ (congrArg singleton h)
   · obtain ⟨b₁, hb1, rfl⟩ := mem_image.mp hP1; exact hdisj_H45 b₁ hb1 Q hQ2
   · obtain ⟨b₂, hb2, rfl⟩ := mem_image.mp hQ1; exact (hdisj_H45 b₂ hb2 P hP2).symm
   · rw [mem_union] at hP2 hQ2
     rcases hP2 with hPM | hPU <;> rcases hQ2 with hQM | hQU
     · exact hM_pd hPM hQM hPQ
     · obtain ⟨u, huU, rfl⟩ := mem_image.mp hQU; exact hdisj_MU P hPM u huU
     · obtain ⟨u, huU, rfl⟩ := mem_image.mp hPU; exact (hdisj_MU Q hQM u huU).symm
     · obtain ⟨u₁, _, rfl⟩ := mem_image.mp hPU; obtain ⟨u₂, _, rfl⟩ := mem_image.mp hQU
       exact disjoint_singleton.mpr fun h => hPQ (congrArg singleton h)
 let e := Parts.equivFin
 let idx : Space → Fin 13 := fun P => if h : P ∈ Parts then ⟨(e ⟨P, h⟩).val, by have := (e ⟨P, h⟩).isLt; omega⟩ else 0
 have hidx_inj : Set.InjOn idx (Parts : Set Space) := fun P hP Q hQ heq => by
   have hP' := mem_coe.mp hP; have hQ' := mem_coe.mp hQ
   dsimp only [idx] at heq; rw [dif_pos hP', dif_pos hQ'] at heq
   have hval : (e ⟨P, hP'⟩).val = (e ⟨Q, hQ'⟩).val := congrArg (Fin.val : Fin 13 → ℕ) heq
   exact congrArg Subtype.val (e.injective (Fin.ext hval))
 have hcov : ∀ b ∈ L3 L, ∃ P ∈ Parts, b ∈ P := fun b hb => by
   rw [← hsplit.1, mem_union] at hb
   rcases hb with hbH3 | hbH45
   · by_cases hbV : b ∈ V
     · obtain ⟨P, hPM, hbP⟩ := mem_biUnion.mp hbV
       exact ⟨P, mem_union_right _ (mem_union_left _ hPM), hbP⟩
     · exact ⟨{b}, mem_union_right _ (mem_union_right _ (mem_image_of_mem singleton (mem_sdiff.mpr ⟨hbH3, hbV⟩))),
         mem_singleton_self b⟩
   · exact ⟨{b}, mem_union_left _ (mem_image_of_mem singleton hbH45), mem_singleton_self b⟩
 let partOf : Block → Space := fun b => if h : b ∈ L3 L then Classical.choose (hcov b h) else ∅
 have hpart_spec : ∀ b ∈ L3 L, partOf b ∈ Parts ∧ b ∈ partOf b := fun b hb => by
   dsimp only [partOf]; rw [dif_pos hb]; exact Classical.choose_spec (hcov b hb)
 have hpart_uniq : ∀ b ∈ L3 L, ∀ P ∈ Parts, b ∈ P → partOf b = P := fun b hb P hP hbP => by
   by_contra hne
   exact disjoint_left.mp (hParts_pd (hpart_spec b hb).1 hP hne) (hpart_spec b hb).2 hbP
 let c : Block → Fin 13 := fun b => idx (partOf b)
 refine ⟨c, ?_, ?_, ?_⟩
 ·
   intro a ha b hb hne hint heq
   have hPeq : partOf a = partOf b := hidx_inj (hpart_spec a ha).1 (hpart_spec b hb).1 heq
   have hPa := (hpart_spec a ha).1; have haP := (hpart_spec a ha).2; have hbP := hPeq ▸ (hpart_spec b hb).2
   rw [mem_union] at hPa
   rcases hPa with h1 | h2
   · obtain ⟨u, _, hu⟩ := mem_image.mp h1; rw [← hu, mem_singleton] at haP hbP; exact hne (haP.trans hbP.symm)
   · rw [mem_union] at h2
     rcases h2 with hPM | hPU
     · exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp ((hP_spec _ hPM).2.2 a haP b hbP hne)) hint
     · obtain ⟨u, _, hu⟩ := mem_image.mp hPU; rw [← hu, mem_singleton] at haP hbP; exact hne (haP.trans hbP.symm)
 ·
   intro γ
   by_cases hex : ∃ a ∈ L3 L, c a = γ
   · obtain ⟨a, ha, hca⟩ := hex
     have hsub : (L3 L).filter (fun b => c b = γ) ⊆ partOf a := fun b hb => by
       rw [mem_filter] at hb
       have hPeq : partOf b = partOf a := hidx_inj (hpart_spec b hb.1).1 (hpart_spec a ha).1 (hb.2.trans hca.symm)
       exact hPeq ▸ (hpart_spec b hb.1).2
     have hP2 : (partOf a).card ≤ 2 := by
       have hPa := (hpart_spec a ha).1; rw [mem_union] at hPa
       rcases hPa with h1 | h2
       · obtain ⟨u, _, hu⟩ := mem_image.mp h1; rw [← hu, card_singleton]; omega
       · rw [mem_union] at h2
         rcases h2 with hPM | hPU
         · exact (hP_spec _ hPM).2.1.le
         · obtain ⟨u, _, hu⟩ := mem_image.mp hPU; rw [← hu, card_singleton]; omega
     exact (card_le_card hsub).trans hP2
   · push Not at hex
     have hemp : (L3 L).filter (fun b => c b = γ) = ∅ := by
       rw [eq_empty_iff_forall_notMem]; intro b hb; rw [mem_filter] at hb; exact hex b hb.1 hb.2
     rw [hemp, card_empty]; omega
 ·
   intro b hb hb4
   have hbH45 : b ∈ H45 := mem_filter.mpr ⟨(mem_filter.mp hb).1, hb4⟩
   have hPeq : partOf b = {b} := hpart_uniq b hb {b} (mem_union_left _ (mem_image_of_mem singleton hbH45)) (mem_singleton_self b)
   have hsub : (L3 L).filter (fun a => c a = c b) ⊆ {b} := fun a ha => by
     rw [mem_filter] at ha
     have : partOf a = partOf b := hidx_inj (hpart_spec a ha.1).1 (hpart_spec b hb).1 ha.2
     exact hPeq ▸ (this ▸ (hpart_spec a ha.1).2)
   have hge1 : 1 ≤ ((L3 L).filter (fun a => c a = c b)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, rfl⟩⟩
   have hle1 := (card_le_card hsub).trans_eq (card_singleton b); omega
def pair2Cost (s : ℕ) : ℕ :=
 if s ≤ 2 then 0 else if s = 3 then 2 else if s = 4 then 4 else if s = 5 then 8 else 12
lemma pair2Cost_mono {a b : ℕ} (h : a ≤ b) : pair2Cost a ≤ pair2Cost b := by
 unfold pair2Cost; split_ifs <;> omega
lemma bounded6_pair2Cost_bound {L : Space} {c : Block → Fin 13}
   (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c) (X : Block) :
   (∀ γ : Fin 13, (X.filter (fun u => γ ∈ U3 L c u)).card ≤ 6) ∧
   ∑ γ : Fin 13, pair2Cost (X.filter (fun u => γ ∈ U3 L c u)).card ≤ X.card * (X.card - 1) := by
 have hM_card : ∀ γ : Fin 13,
     (X.filter (fun u => γ ∈ U3 L c u)).card =
     ∑ b ∈ (L3 L).filter (fun a => c a = γ), (b ∩ X).card := by
   intro γ
   set Mγ := (L3 L).filter (fun a => c a = γ)
   have hbi : X.filter (fun u => γ ∈ U3 L c u) = Mγ.biUnion (fun b => b ∩ X) := by
     ext u; simp only [U3, inc, Mγ, mem_filter, mem_biUnion, mem_image, mem_inter]
     constructor
     · rintro ⟨huX, ⟨b, ⟨hbL3, hub⟩, hcb⟩⟩; exact ⟨b, ⟨hbL3, hcb⟩, hub, huX⟩
     · rintro ⟨b, ⟨hbL3, hcb⟩, hub, huX⟩; exact ⟨huX, b, ⟨hbL3, hub⟩, hcb⟩
   have hpd : Set.PairwiseDisjoint (Mγ : Set Block) (fun b => b ∩ X) := fun a ha b hb hne => by
     dsimp only [Function.onFun]; rw [disjoint_left]; intro u hua hub
     rw [mem_inter] at hua hub
     have ha' := mem_filter.mp (mem_coe.mp ha); have hb' := mem_filter.mp (mem_coe.mp hb)
     exact hb6.1 a ha'.1 b hb'.1 hne ⟨u, mem_inter.mpr ⟨hua.1, hub.1⟩⟩ (ha'.2.trans hb'.2.symm)
   rw [hbi, card_biUnion hpd]
 have hper_γ : ∀ γ : Fin 13,
     (X.filter (fun u => γ ∈ U3 L c u)).card ≤ 6 ∧
     pair2Cost (X.filter (fun u => γ ∈ U3 L c u)).card ≤
       ∑ b ∈ (L3 L).filter (fun a => c a = γ), (b ∩ X).card * ((b ∩ X).card - 1) := by
   intro γ
   rw [hM_card γ]
   set Mγ := (L3 L).filter (fun a => c a = γ)
   have hle2 : Mγ.card ≤ 2 := hb6.2.1 γ
   rcases (by omega : Mγ.card = 0 ∨ Mγ.card = 1 ∨ Mγ.card = 2) with h0 | h1 | h2
   · rw [card_eq_zero.mp h0, sum_empty, sum_empty]; exact ⟨by omega, by simp [pair2Cost]⟩
   · obtain ⟨b, hb_eq⟩ := card_eq_one.mp h1
     have hbL3 : b ∈ L3 L := (mem_filter.mp (hb_eq.symm ▸ mem_singleton_self b)).1
     have h5 : (b ∩ X).card ≤ 5 := (card_le_card inter_subset_left).trans (hmax b (mem_filter.mp hbL3).1)
     rw [hb_eq, sum_singleton, sum_singleton]
     refine ⟨by omega, ?_⟩
     have haux : ∀ s ≤ 5, pair2Cost s ≤ s * (s - 1) := by intro s hs; interval_cases s <;> decide
     exact haux _ h5
   · obtain ⟨b₁, b₂, hne, hM_eq⟩ := card_eq_two.mp h2
     have h1in : b₁ ∈ Mγ := hM_eq.symm ▸ mem_insert_self b₁ {b₂}
     have h2in : b₂ ∈ Mγ := hM_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b₂)
     have hb1L3 : b₁ ∈ L3 L := (mem_filter.mp h1in).1
     have hb2L3 : b₂ ∈ L3 L := (mem_filter.mp h2in).1
     have h1c3 : b₁.card = 3 := by
       have hge3 := (mem_filter.mp hb1L3).2
       by_contra hne3
       have h1eq := hb6.2.2 b₁ hb1L3 (by omega)
       have : Mγ.card = 1 := by rw [(mem_filter.mp h1in).2] at h1eq; exact h1eq
       omega
     have h2c3 : b₂.card = 3 := by
       have hge3 := (mem_filter.mp hb2L3).2
       by_contra hne3
       have h2eq := hb6.2.2 b₂ hb2L3 (by omega)
       have : Mγ.card = 1 := by rw [(mem_filter.mp h2in).2] at h2eq; exact h2eq
       omega
     have hs1 : (b₁ ∩ X).card ≤ 3 := (card_le_card inter_subset_left).trans_eq h1c3
     have hs2 : (b₂ ∩ X).card ≤ 3 := (card_le_card inter_subset_left).trans_eq h2c3
     rw [hM_eq, sum_pair hne, sum_pair hne]
     refine ⟨by omega, ?_⟩
     have haux : ∀ s₁ ≤ 3, ∀ s₂ ≤ 3, pair2Cost (s₁ + s₂) ≤ s₁ * (s₁ - 1) + s₂ * (s₂ - 1) := by
       intro s₁ hs₁ s₂ hs₂; interval_cases s₁ <;> interval_cases s₂ <;> decide
     exact haux _ hs1 _ hs2
 refine ⟨fun γ => (hper_γ γ).1, ?_⟩
 calc ∑ γ : Fin 13, pair2Cost (X.filter (fun u => γ ∈ U3 L c u)).card
     ≤ ∑ γ : Fin 13, ∑ b ∈ (L3 L).filter (fun a => c a = γ), (b ∩ X).card * ((b ∩ X).card - 1) :=
       sum_le_sum fun γ _ => (hper_γ γ).2
   _ = ∑ b ∈ L3 L, (b ∩ X).card * ((b ∩ X).card - 1) :=
       sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
   _ ≤ X.card * (X.card - 1) := sum_pairs_in_subset
       (fun a ha b hb hne => hL.hinter a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne) X
lemma hall_color_star (N : Block) (F : Finset (Fin 13)) (Blk : Fin 13 → Finset (Fin 13))
   (hHall : ∀ T ⊆ N, T.Nonempty → (F.filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)).card + T.card ≤ F.card) :
   ∃ f : Fin 13 → Fin 13, Set.InjOn f (N : Set (Fin 13)) ∧ ∀ u ∈ N, f u ∈ F ∧ f u ∉ Blk u := by
 let avail : {u // u ∈ N} → Finset (Fin 13) := fun u => F \ Blk u.val
 have hcond : ∀ s : Finset {u // u ∈ N}, s.card ≤ (s.biUnion avail).card := by
   intro s
   by_cases hs : s.Nonempty
   · set T : Block := s.image Subtype.val
     have hTsub : T ⊆ N := image_subset_iff.mpr fun u _ => u.property
     have hTcard : T.card = s.card := card_image_of_injective s Subtype.val_injective
     have hTne : T.Nonempty := hs.image Subtype.val
     have hcompl : F \ (s.biUnion avail) ⊆ F.filter (fun γ => ∀ u ∈ T, γ ∈ Blk u) := by
       intro γ hγ; rw [mem_sdiff] at hγ
       refine mem_filter.mpr ⟨hγ.1, fun u huT => ?_⟩
       obtain ⟨x, hxs, rfl⟩ := mem_image.mp huT
       by_contra hnb
       exact hγ.2 (mem_biUnion.mpr ⟨x, hxs, mem_sdiff.mpr ⟨hγ.1, hnb⟩⟩)
     have hsubF : s.biUnion avail ⊆ F := biUnion_subset.mpr fun _ _ => sdiff_subset
     have hsd : (F \ s.biUnion avail).card = F.card - (s.biUnion avail).card := by
       rw [card_sdiff, inter_eq_left.mpr hsubF]
     have hleF := card_le_card hsubF
     have h1 := card_le_card hcompl
     have h2 := hHall T hTsub hTne
     omega
   · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]; exact Nat.zero_le _
 obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp hcond
 refine ⟨fun u => if h : u ∈ N then g ⟨u, h⟩ else 0, ?_, ?_⟩
 · intro u hu v hv heq
   have hu' := mem_coe.mp hu; have hv' := mem_coe.mp hv
   dsimp only at heq; rw [dif_pos hu', dif_pos hv'] at heq
   exact congrArg Subtype.val (hginj heq)
 · intro u hu; dsimp only; rw [dif_pos hu]; exact mem_sdiff.mp (hgmem ⟨u, hu⟩)
lemma blockers_0prev_le {L : Space} {c : Block → Fin 13}
   (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
   {T : Block} (hTne : T.Nonempty) (hdeg5 : ∀ u ∈ T, deg (L3 L) u ≤ 5) :
   let K := (univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c u)
   (T.card ≤ 2 → K.card ≤ 5) ∧
   (T.card = 3 ∨ T.card = 4 → K.card ≤ 3) ∧
   (T.card = 5 ∨ T.card = 6 → K.card ≤ 2) ∧
   (7 ≤ T.card → K.card = 0) := by
 intro K
 have hpb := bounded6_pair2Cost_bound hL hmax hb6 T
 have hK_hit : ∀ γ ∈ K, (T.filter (fun u => γ ∈ U3 L c u)).card = T.card := fun γ hγ => by
   rw [filter_true_of_mem fun u hu => (mem_filter.mp hγ).2 u hu]
 have hcost : K.card * pair2Cost T.card ≤ T.card * (T.card - 1) := by
   calc K.card * pair2Cost T.card
       = ∑ _γ ∈ K, pair2Cost T.card := by rw [sum_const, smul_eq_mul]
     _ = ∑ γ ∈ K, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := sum_congr rfl fun γ hγ => by rw [hK_hit γ hγ]
     _ ≤ ∑ γ : Fin 13, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
         sum_le_sum_of_subset_of_nonneg (subset_univ K) (fun _ _ _ => Nat.zero_le _)
     _ ≤ T.card * (T.card - 1) := hpb.2
 refine ⟨fun _ => ?_, fun h34 => ?_, fun h56 => ?_, fun h7 => ?_⟩
 · obtain ⟨u, hu⟩ := hTne
   have hsub : K ⊆ U3 L c u := fun γ hγ => (mem_filter.mp hγ).2 u hu
   exact (card_le_card hsub).trans ((card_U3_eq hb6.1 u).le.trans (hdeg5 u hu))
 · rcases h34 with h3 | h4
   · rw [h3] at hcost; norm_num [pair2Cost] at hcost; omega
   · rw [h4] at hcost; norm_num [pair2Cost] at hcost; omega
 · rcases h56 with h5 | h6
   · rw [h5] at hcost; norm_num [pair2Cost] at hcost; omega
   · rw [h6] at hcost; norm_num [pair2Cost] at hcost; omega
 · rw [card_eq_zero, eq_empty_iff_forall_notMem]
   intro γ hγ; have := hpb.1 γ; rw [hK_hit γ hγ] at this; omega
lemma hall_step1_pass {L : Space} {c : Block → Fin 13}
   (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
   (N : Block) (F : Finset (Fin 13)) (hdeg5 : ∀ u ∈ N, deg (L3 L) u ≤ 5)
   (hNF : N.card ≤ F.card) (hF : 8 ≤ F.card ∨ (7 ≤ F.card ∧ N.card ≤ 5)) :
   ∃ f : Fin 13 → Fin 13, Set.InjOn f (N : Set (Fin 13)) ∧ ∀ u ∈ N, f u ∈ F ∧ f u ∉ U3 L c u := by
 apply hall_color_star N F (U3 L c)
 intro T hTN hTne
 have hb := blockers_0prev_le hL hmax hb6 hTne (fun u hu => hdeg5 u (hTN hu))
 have hle : (F.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c u)).card ≤
     ((univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c u)).card :=
   card_le_card (filter_subset_filter _ (subset_univ F))
 have hTNc := card_le_card hTN
 by_cases h7 : 7 ≤ T.card
 · have h0 := hb.2.2.2 h7; omega
 · have h12 := hb.1; have h34 := hb.2.1; have h56 := hb.2.2.1; omega
lemma hall_step1_forbid1_pass {L : Space} {c : Block → Fin 13}
   (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
   (N : Block) (F : Finset (Fin 13)) (u₀ γ₀ : Fin 13)
   (hdeg5 : ∀ u ∈ N, deg (L3 L) u ≤ 5)
   (hreg : (7 ≤ F.card ∧ N.card ≤ 4) ∨ (8 ≤ F.card ∧ N.card ≤ 5) ∨ (9 ≤ F.card ∧ N.card ≤ 6)) :
   ∃ f : Fin 13 → Fin 13, Set.InjOn f (N : Set (Fin 13)) ∧
     ∀ u ∈ N, f u ∈ F ∧ f u ∉ (if u = u₀ then insert γ₀ (U3 L c u) else U3 L c u) := by
 let Blk : Fin 13 → Finset (Fin 13) := fun u => if u = u₀ then insert γ₀ (U3 L c u) else U3 L c u
 apply hall_color_star N F Blk
 intro T hTN hTne
 have hT6 : T.card ≤ 6 := (card_le_card hTN).trans (by rcases hreg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
 have hF7 : 7 ≤ F.card := by rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
 set KF := F.filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)
 have hpb := bounded6_pair2Cost_bound hL hmax hb6 T
 have hKer_hit : ∀ γ ∈ KF.erase γ₀, (T.filter (fun u => γ ∈ U3 L c u)).card = T.card := fun γ hγ => by
   rw [filter_true_of_mem]; intro u hu
   have h1 := (mem_filter.mp (mem_of_mem_erase hγ)).2 u hu
   dsimp only [Blk] at h1; split_ifs at h1
   · exact (mem_insert.mp h1).resolve_left (ne_of_mem_erase hγ)
   · exact h1
 have hcost_ge4 : ∀ (t : ℕ), T.card = t → 4 ≤ t →
     (if γ₀ ∈ KF then pair2Cost (t - 1) + (KF.card - 1) * pair2Cost t else KF.card * pair2Cost t) ≤ t * (t - 1) := by
   intro t ht ht4
   by_cases hγ₀ : γ₀ ∈ KF
   · rw [if_pos hγ₀]
     have hγ0_ge : t - 1 ≤ (T.filter (fun u => γ₀ ∈ U3 L c u)).card := by
       have hsub : T.erase u₀ ⊆ T.filter (fun u => γ₀ ∈ U3 L c u) := fun u hu => by
         have h := (mem_filter.mp hγ₀).2 u (mem_of_mem_erase hu)
         dsimp only [Blk] at h; rw [if_neg (ne_of_mem_erase hu)] at h
         exact mem_filter.mpr ⟨mem_of_mem_erase hu, h⟩
       have h1 := card_le_card hsub; have h2 := pred_card_le_card_erase (s := T) (a := u₀); omega
     have hsum : pair2Cost (T.filter (fun u => γ₀ ∈ U3 L c u)).card +
         ∑ γ ∈ KF.erase γ₀, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card ≤ t * (t - 1) := by
       rw [add_sum_erase KF (fun γ => pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card) hγ₀]
       exact (sum_le_sum_of_subset_of_nonneg (subset_univ KF) (fun _ _ _ => Nat.zero_le _)).trans (ht ▸ hpb.2)
     have heq : ∑ γ ∈ KF.erase γ₀, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card = (KF.erase γ₀).card * pair2Cost t := by
       rw [sum_congr rfl fun γ hγ => by rw [hKer_hit γ hγ, ht], sum_const, smul_eq_mul]
     have hmono := pair2Cost_mono hγ0_ge
     rw [heq, card_erase_of_mem hγ₀] at hsum; omega
   · rw [if_neg hγ₀]
     have hK_hit : ∀ γ ∈ KF, (T.filter (fun u => γ ∈ U3 L c u)).card = t := fun γ hγ =>
       ht ▸ hKer_hit γ (mem_erase.mpr ⟨fun h => hγ₀ (h ▸ hγ), hγ⟩)
     calc KF.card * pair2Cost t
         = ∑ γ ∈ KF, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := by
           rw [sum_congr rfl fun γ hγ => by rw [hK_hit γ hγ], sum_const, smul_eq_mul]
       _ ≤ ∑ γ : Fin 13, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
           sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
       _ ≤ t * (t - 1) := ht ▸ hpb.2
 have hTpos : 1 ≤ T.card := card_pos.mpr hTne
 have hTNc := card_le_card hTN
 rcases (by omega : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 ∨ T.card = 5 ∨ T.card = 6) with h1 | h2 | h3 | h4 | h5 | h6
 · obtain ⟨u, rfl⟩ := card_eq_one.mp h1
   have hsub : KF ⊆ insert γ₀ (U3 L c u) := fun γ hγ => by
     have h := (mem_filter.mp hγ).2 u (mem_singleton_self u); dsimp only [Blk] at h
     split_ifs at h
     · exact h
     · exact mem_insert_of_mem h
   have h6 := (card_le_card hsub).trans (card_insert_le _ _)
   have hU3 := card_U3_eq hb6.1 u; have hd5 := hdeg5 u (hTN (mem_singleton_self u))
   rw [card_singleton]; omega
 · obtain ⟨v, hvT, hvu⟩ := exists_mem_ne (by omega : 1 < T.card) u₀
   have hsub : KF ⊆ U3 L c v := fun γ hγ => by
     have h := (mem_filter.mp hγ).2 v hvT; dsimp only [Blk] at h; rw [if_neg hvu] at h; exact h
   have h5 := (card_le_card hsub).trans ((card_U3_eq hb6.1 v).le.trans (hdeg5 v (hTN hvT)))
   omega
 · have hcost : (KF.erase γ₀).card * 2 ≤ 6 := by
     calc (KF.erase γ₀).card * 2
         = ∑ γ ∈ KF.erase γ₀, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := by
           rw [sum_congr rfl fun γ hγ => by rw [hKer_hit γ hγ, h3], sum_const, smul_eq_mul]; rfl
       _ ≤ ∑ γ : Fin 13, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
           sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
       _ ≤ 6 := by have := hpb.2; rw [h3] at this; exact this
   have hpred := pred_card_le_card_erase (s := KF) (a := γ₀); omega
 · have hc := hcost_ge4 4 h4 (by omega); norm_num [pair2Cost] at hc; split_ifs at hc <;> omega
 · have hc := hcost_ge4 5 h5 (by omega); norm_num [pair2Cost] at hc
   rcases hreg with ⟨_, hN4⟩ | ⟨hF8, _⟩ | ⟨hF9, _⟩
   · omega
   · split_ifs at hc <;> omega
   · split_ifs at hc <;> omega
 · have hc := hcost_ge4 6 h6 (by omega); norm_num [pair2Cost] at hc
   rcases hreg with ⟨_, hN4⟩ | ⟨_, hN5⟩ | ⟨hF9, _⟩
   · omega
   · omega
   · split_ifs at hc <;> omega
lemma blockers_1prev_le {L : Space} {c : Block → Fin 13}
   (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
   {M : Block} {prev : Fin 13 → Fin 13} (hpinj : Set.InjOn prev (M : Set (Fin 13)))
   {T : Block} (hTne : T.Nonempty) (hdeg5 : ∀ u ∈ T, deg (L3 L) u ≤ 5) :
   let Blk := fun u => if u ∈ M then insert (prev u) (U3 L c u) else U3 L c u
   let K := (univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)
   (T.card ≤ 2 → K.card ≤ 6) ∧
   (T.card = 3 → K.card ≤ 3 + min 3 (T ∩ M).card ∧ ((∃ z ∈ T, deg (L3 L) z ≤ 4) → K.card ≤ 5)) ∧
   (T.card = 4 → K.card ≤ 5 ∧ ((T ∩ M).card ≤ 3 → K.card ≤ 4)) ∧
   (T.card = 5 → K.card ≤ 5 ∧ ((T ∩ M).card ≤ 4 → K.card ≤ 4)) ∧
   (T.card = 6 ∨ T.card = 7 → K.card ≤ 3) ∧
   (8 ≤ T.card → K.card = 0) := by
 intro Blk K
 have hpb := bounded6_pair2Cost_bound hL hmax hb6 T
 set K0 := K.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c u)
 set K1 := K \ K0
 have hKsplit : K0.card + K1.card = K.card := by
   have hK0sub : K0 ⊆ K := filter_subset _ K
   have h1 : K1.card = K.card - K0.card := by rw [card_sdiff, inter_eq_left.mpr hK0sub]
   have h2 := card_le_card hK0sub
   omega
 have hK1_sub : K1 ⊆ (T ∩ M).image prev := by
   intro γ hγ; rw [mem_sdiff] at hγ
   have hnot : ¬ ∀ u ∈ T, γ ∈ U3 L c u := fun h => hγ.2 (mem_filter.mpr ⟨hγ.1, h⟩)
   push Not at hnot; obtain ⟨u, huT, huU3⟩ := hnot
   have hbu := (mem_filter.mp hγ.1).2 u huT
   dsimp only [Blk] at hbu
   by_cases huM : u ∈ M
   · rw [if_pos huM, mem_insert] at hbu
     exact mem_image.mpr ⟨u, mem_inter.mpr ⟨huT, huM⟩, (hbu.resolve_right huU3).symm⟩
   · rw [if_neg huM] at hbu; exact (huU3 hbu).elim
 have hK1_le : K1.card ≤ (T ∩ M).card := (card_le_card hK1_sub).trans card_image_le
 have hK0_hit : ∀ γ ∈ K0, (T.filter (fun u => γ ∈ U3 L c u)).card = T.card := fun γ hγ =>
   by rw [filter_true_of_mem fun u hu => (mem_filter.mp hγ).2 u hu]
 have hK1_hit : ∀ γ ∈ K1, T.card - 1 ≤ (T.filter (fun u => γ ∈ U3 L c u)).card := fun γ hγ => by
   obtain ⟨u₀, hu₀, hpu₀⟩ := mem_image.mp (hK1_sub hγ)
   have hsub : T.erase u₀ ⊆ T.filter (fun u => γ ∈ U3 L c u) := fun u hu => by
     have hbu := (mem_filter.mp (mem_sdiff.mp hγ).1).2 u (mem_of_mem_erase hu)
     dsimp only [Blk] at hbu; refine mem_filter.mpr ⟨mem_of_mem_erase hu, ?_⟩
     by_cases huM : u ∈ M
     · rw [if_pos huM, mem_insert] at hbu
       exact hbu.resolve_left fun heq => ne_of_mem_erase hu (hpinj huM (mem_inter.mp hu₀).2 (heq.symm.trans hpu₀.symm))
     · rw [if_neg huM] at hbu; exact hbu
   have h1 := card_le_card hsub
   have h2 := card_erase_of_mem (mem_inter.mp hu₀).1
   omega
 have hcost : K0.card * pair2Cost T.card + K1.card * pair2Cost (T.card - 1) ≤ T.card * (T.card - 1) := by
   have hdisj : Disjoint K0 K1 := disjoint_sdiff
   have hsum0 : K0.card * pair2Cost T.card = ∑ γ ∈ K0, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := by
     rw [sum_congr rfl fun γ hγ => by rw [hK0_hit γ hγ], sum_const, smul_eq_mul]
   have hsum1 : K1.card * pair2Cost (T.card - 1) ≤ ∑ γ ∈ K1, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card := by
     calc K1.card * pair2Cost (T.card - 1) = ∑ _γ ∈ K1, pair2Cost (T.card - 1) := by rw [sum_const, smul_eq_mul]
       _ ≤ ∑ γ ∈ K1, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
           sum_le_sum fun γ hγ => pair2Cost_mono (hK1_hit γ hγ)
   have hsumU : ∑ γ ∈ K0 ∪ K1, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card ≤ T.card * (T.card - 1) :=
     (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans hpb.2
   rw [sum_union hdisj] at hsumU; omega
 have hK_le_deg : ∀ z ∈ T, K.card ≤ deg (L3 L) z + 1 := fun z hz => by
   have hsub : K ⊆ Blk z := fun γ hγ => (mem_filter.mp hγ).2 z hz
   have h1 := card_le_card hsub
   dsimp only [Blk] at h1; split_ifs at h1
   · exact h1.trans ((card_insert_le _ _).trans_eq (by rw [card_U3_eq hb6.1 z]))
   · rw [card_U3_eq hb6.1 z] at h1; omega
 refine ⟨fun _ => ?_, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_, fun h67 => ?_, fun h8 => ?_⟩
 · obtain ⟨u, hu⟩ := hTne; have := hK_le_deg u hu; have := hdeg5 u hu; omega
 · rw [h3] at hcost; norm_num [pair2Cost] at hcost
   have hK1_3 : K1.card ≤ 3 := hK1_le.trans ((card_le_card inter_subset_left).trans_eq h3)
   refine ⟨by omega, ?_⟩
   rintro ⟨z, hzT, hz4⟩; have := hK_le_deg z hzT; omega
 · rw [h4] at hcost; norm_num [pair2Cost] at hcost
   have hK1_4 : K1.card ≤ 4 := hK1_le.trans ((card_le_card inter_subset_left).trans_eq h4)
   exact ⟨by omega, fun hm3 => by omega⟩
 · rw [h5] at hcost; norm_num [pair2Cost] at hcost
   have hK1_5 : K1.card ≤ 5 := hK1_le.trans ((card_le_card inter_subset_left).trans_eq h5)
   exact ⟨by omega, fun hm4 => by omega⟩
 · rcases h67 with h6 | h7
   · rw [h6] at hcost; norm_num [pair2Cost] at hcost; omega
   · have hK0_0 : K0.card = 0 := by
       rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro γ hγ
       have := hpb.1 γ; rw [hK0_hit γ hγ, h7] at this; omega
     rw [h7, hK0_0] at hcost; norm_num [pair2Cost] at hcost; omega
 · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro γ hγ
   by_cases h0 : γ ∈ K0
   · have := hpb.1 γ; rw [hK0_hit γ h0] at this; omega
   · have := hpb.1 γ; have := hK1_hit γ (mem_sdiff.mpr ⟨hγ, h0⟩); omega
lemma hall_step2_pass {L : Space} {c : Block → Fin 13}
   (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
   (N M : Block) (F : Finset (Fin 13)) (prev : Fin 13 → Fin 13)
   (hpinj : Set.InjOn prev (M : Set (Fin 13))) (hdeg5 : ∀ u ∈ N, deg (L3 L) u ≤ 5)
   (hreg : (10 ≤ F.card ∧ N.card ≤ F.card) ∨
           (9 ≤ F.card ∧ N.card ≤ 6 ∧ (N ∩ M).card ≤ 4) ∨
           (8 ≤ F.card ∧ N.card ≤ 4 ∧ (N ∩ M).card ≤ 3 ∧
             ((N ∩ M).filter (fun u => 5 ≤ deg (L3 L) u)).card ≤ 2)) :
   ∃ f : Fin 13 → Fin 13, Set.InjOn f (N : Set (Fin 13)) ∧
     ∀ u ∈ N, f u ∈ F ∧ f u ∉ (if u ∈ M then insert (prev u) (U3 L c u) else U3 L c u) := by
 let Blk := fun u => if u ∈ M then insert (prev u) (U3 L c u) else U3 L c u
 apply hall_color_star N F Blk
 intro T hTN hTne
 have hb := blockers_1prev_le hL hmax hb6 hpinj hTne (fun u hu => hdeg5 u (hTN hu))
 have hle : (F.filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)).card ≤
     ((univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)).card :=
   card_le_card (filter_subset_filter _ (subset_univ F))
 dsimp only [Blk] at hb hle ⊢
 have hTNc := card_le_card hTN
 have hTM_le : (T ∩ M).card ≤ (N ∩ M).card := card_le_card (inter_subset_inter hTN Subset.rfl)
 by_cases h8 : 8 ≤ T.card
 · have h0 := hb.2.2.2.2.2 h8; rcases hreg with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
 · rcases hreg with ⟨hF10, hNF⟩ | ⟨hF9, hN6, hNM4⟩ | ⟨hF8, hN4, hNM3, hNM5⟩
   · have := hb.1; have := hb.2.1; have := hb.2.2.1; have := hb.2.2.2.1; have := hb.2.2.2.2.1; omega
   · have := hb.1; have := hb.2.1; have := hb.2.2.1; have := hb.2.2.2.1; have := hb.2.2.2.2.1; omega
   · by_cases h3 : T.card = 3
     · by_cases hex4 : ∃ z ∈ T, deg (L3 L) z ≤ 4
       · have := (hb.2.1 h3).2 hex4; omega
       · push Not at hex4
         have hsub5 : T ∩ M ⊆ (N ∩ M).filter (fun u => 5 ≤ deg (L3 L) u) := fun u hu => by
           rw [mem_inter] at hu
           have := hex4 u hu.1; exact mem_filter.mpr ⟨mem_inter.mpr ⟨hTN hu.1, hu.2⟩, by omega⟩
         have hTM2 : (T ∩ M).card ≤ 2 := (card_le_card hsub5).trans hNM5
         have := (hb.2.1 h3).1; omega
     · have := hb.1; have := hb.2.2.1; omega
lemma contradict_of_G'_coloring {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L)
   (hnot : ¬ Colorable S' 13) {c3 cG : Block → Fin 13} (hc3 : IsProper (L3 L) 13 c3)
   (hG_ok : ∀ e ∈ S'.filter (fun b => b.card = 2), ∀ u ∈ e, cG e ∉ U3 L c3 u)
   (hG_prop : IsProper (S'.filter (fun b => b.card = 2)) 13 cG) : False := by
 apply hnot
 refine ⟨fun b => if 3 ≤ b.card then c3 b else cG b, ?_⟩
 intro a ha b hb hne hint
 have ha2 := hL.hcard a (hS'L ha); have hb2 := hL.hcard b (hS'L hb)
 by_cases ha3 : 3 ≤ a.card <;> by_cases hb3 : 3 ≤ b.card
 · simp only [ha3, hb3, ↓reduceIte]
   exact hc3 a (mem_filter.mpr ⟨hS'L ha, ha3⟩) b (mem_filter.mpr ⟨hS'L hb, hb3⟩) hne hint
 · simp only [ha3, hb3, ↓reduceIte]
   obtain ⟨w, hw⟩ := hint; rw [mem_inter] at hw
   intro heq
   exact hG_ok b (mem_filter.mpr ⟨hb, by omega⟩) w hw.2
     (heq ▸ mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L ha, ha3⟩, hw.1⟩, rfl⟩)
 · simp only [ha3, hb3, ↓reduceIte]
   obtain ⟨w, hw⟩ := hint; rw [mem_inter] at hw
   intro heq
   exact hG_ok a (mem_filter.mpr ⟨ha, by omega⟩) w hw.1
     (heq.symm ▸ mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L hb, hb3⟩, hw.2⟩, rfl⟩)
 · simp only [ha3, hb3, ↓reduceIte]
   exact hG_prop a (mem_filter.mpr ⟨ha, by omega⟩) b (mem_filter.mpr ⟨hb, by omega⟩) hne hint
lemma pair_eq_of_mem_card2 {e : Block} {h : Fin 13} (he2 : e.card = 2) (hhe : h ∈ e) :
   ∃ u : Fin 13, u ≠ h ∧ e = {h, u} := by
 have h1 : (e.erase h).card = 1 := by rw [card_erase_of_mem hhe, he2]
 obtain ⟨u, hu_eq⟩ := card_eq_one.mp h1
 have hu_er : u ∈ e.erase h := hu_eq.symm ▸ mem_singleton_self u
 refine ⟨u, (mem_erase.mp hu_er).1, ?_⟩
 rw [← insert_erase hhe, hu_eq]
lemma deg_S'_le {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L) (v : Fin 13) :
   deg S' v ≤ deg (L3 L) v + deg (S'.filter (fun b => b.card = 2)) v := by
 have hsub : inc S' v ⊆ inc (L3 L) v ∪ inc (S'.filter (fun b => b.card = 2)) v := fun b hb => by
   rw [inc, mem_filter] at hb
   have h2 := hL.hcard b (hS'L hb.1)
   by_cases h3 : 3 ≤ b.card
   · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hS'L hb.1, h3⟩, hb.2⟩)
   · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb.1, by omega⟩, hb.2⟩)
 exact (card_le_card hsub).trans (card_union_le _ _)
lemma contradict_of_3stars {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L)
   (hnot : ¬ Colorable S' 13)
   {h₁ h₂ h₃ : Fin 13} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e)
   {c3 cIn : Block → Fin 13} (hc3 : IsProper (L3 L) 13 c3)
   {f₁ f₂ f₃ : Fin 13 → Fin 13} :
   let G' := S'.filter (fun b => b.card = 2)
   let H9 : Block := {h₁, h₂, h₃}
   let U : Block := univ \ H9
   let G_in := G'.filter (fun e => (e ∩ H9).card = 2)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   IsProper G_in 13 cIn →
   (∀ e ∈ G_in, ∀ v ∈ e, cIn e ∉ U3 L c3 v) →
   Set.InjOn f₁ (N h₁ : Set (Fin 13)) →
   Set.InjOn f₂ (N h₂ : Set (Fin 13)) →
   Set.InjOn f₃ (N h₃ : Set (Fin 13)) →
   (∀ u ∈ N h₁, f₁ u ∉ U3 L c3 h₁ ∧ f₁ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₁ ∈ e → f₁ u ≠ cIn e) →
   (∀ u ∈ N h₂, f₂ u ∉ U3 L c3 h₂ ∧ f₂ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₂ ∈ e → f₂ u ≠ cIn e) →
   (∀ u ∈ N h₃, f₃ u ∉ U3 L c3 h₃ ∧ f₃ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₃ ∈ e → f₃ u ≠ cIn e) →
   (∀ u ∈ N h₁ ∩ N h₂, f₁ u ≠ f₂ u) →
   (∀ u ∈ N h₁ ∩ N h₃, f₁ u ≠ f₃ u) →
   (∀ u ∈ N h₂ ∩ N h₃, f₂ u ≠ f₃ u) → False := by
 intro G' H9 U G_in N hcIn_prop hcIn_ok hf1_inj hf2_inj hf3_inj hf1 hf2 hf3 h12c h13c h23c
 have hB_decomp : ∀ e ∈ G', e ∉ G_in →
     (h₁ ∈ e ∧ ∃ u ∈ N h₁, e = {h₁, u}) ∨
     (h₂ ∈ e ∧ ∃ u ∈ N h₂, e = {h₂, u}) ∨
     (h₃ ∈ e ∧ ∃ u ∈ N h₃, e = {h₃, u}) := by
   intro e he hnin
   have hmk : ∀ h : Fin 13, h ∈ H9 → h ∈ e → ∃ u ∈ N h, e = {h, u} := fun h hh hhe => by
     obtain ⟨u, huh, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he).2 hhe
     have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u, fun huH => hnin (mem_filter.mpr ⟨he, by
       have hsub : ({h, u} : Block) ⊆ H9 := by
         intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
       rw [inter_eq_left.mpr hsub, card_pair huh.symm]⟩)⟩
     exact ⟨u, mem_filter.mpr ⟨huU, he⟩, rfl⟩
   rcases hG'_hit e he with h1 | h2 | h3
   · exact Or.inl ⟨h1, hmk h₁ (by simp [H9]) h1⟩
   · exact Or.inr (Or.inl ⟨h2, hmk h₂ (by simp [H9]) h2⟩)
   · exact Or.inr (Or.inr ⟨h3, hmk h₃ (by simp [H9]) h3⟩)
 let other : Fin 13 → Block → Fin 13 := fun h e =>
   if hm : e ∈ G' ∧ h ∈ e then Classical.choose (pair_eq_of_mem_card2 (mem_filter.mp hm.1).2 hm.2) else 0
 have hother_ok : ∀ h : Fin 13, h ∈ H9 → ∀ e ∈ G', e ∉ G_in → h ∈ e →
     other h e ∈ N h ∧ e = {h, other h e} := fun h hh e he hnin hhe => by
   dsimp only [other]; rw [dif_pos ⟨he, hhe⟩]
   have hs := Classical.choose_spec (pair_eq_of_mem_card2 (mem_filter.mp he).2 hhe)
   have huU : Classical.choose (pair_eq_of_mem_card2 (mem_filter.mp he).2 hhe) ∈ U :=
     mem_sdiff.mpr ⟨mem_univ _, fun huH => hnin (mem_filter.mpr ⟨he, by
       have hsub : e ⊆ H9 := by
         rw [hs.2]; intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
       rw [inter_eq_left.mpr hsub, (mem_filter.mp he).2]⟩)⟩
   exact ⟨mem_filter.mpr ⟨huU, hs.2 ▸ he⟩, hs.2⟩
 have hnot_two : ∀ e ∈ G', e ∉ G_in →
     (h₁ ∈ e → h₂ ∉ e ∧ h₃ ∉ e) ∧ (h₂ ∈ e → h₃ ∉ e) := fun e he hnin => by
   have hne_both : ∀ a b : Fin 13, a ∈ H9 → b ∈ H9 → a ≠ b → a ∈ e → b ∈ e → False :=
     fun a b ha hb hab hae hbe => hnin (mem_filter.mpr ⟨he, by
       have hsub : ({a, b} : Block) ⊆ e ∩ H9 := by
         intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
       have hge2 := card_pair hab ▸ card_le_card hsub
       have hle2 := (card_le_card (inter_subset_left (s₁ := e) (s₂ := H9))).trans_eq (mem_filter.mp he).2
       omega⟩)
   exact ⟨fun h1 => ⟨hne_both h₁ h₂ (by simp [H9]) (by simp [H9]) h12 h1,
                     hne_both h₁ h₃ (by simp [H9]) (by simp [H9]) h13 h1⟩,
          fun h2 => hne_both h₂ h₃ (by simp [H9]) (by simp [H9]) h23 h2⟩
 let cG : Block → Fin 13 := fun e =>
   if e ∈ G_in then cIn e
   else if h₁ ∈ e then f₁ (other h₁ e)
   else if h₂ ∈ e then f₂ (other h₂ e)
   else f₃ (other h₃ e)
 apply contradict_of_G'_coloring hL hS'L hnot hc3 (cG := cG)
 · intro e he u hu; dsimp only [cG]
   by_cases hin : e ∈ G_in
   · rw [if_pos hin]; exact hcIn_ok e hin u hu
   · rw [if_neg hin]
     by_cases h1e : h₁ ∈ e
     · rw [if_pos h1e]; have hs := hother_ok h₁ (by simp [H9]) e he hin h1e
       rw [hs.2, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
       · exact (hf1 _ hs.1).1
       · exact (hf1 _ hs.1).2.1
     · rw [if_neg h1e]
       by_cases h2e : h₂ ∈ e
       · rw [if_pos h2e]; have hs := hother_ok h₂ (by simp [H9]) e he hin h2e
         rw [hs.2, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
         · exact (hf2 _ hs.1).1
         · exact (hf2 _ hs.1).2.1
       · rw [if_neg h2e]
         have h3e : h₃ ∈ e := ((hG'_hit e he).resolve_left h1e).resolve_left h2e
         have hs := hother_ok h₃ (by simp [H9]) e he hin h3e
         rw [hs.2, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
         · exact (hf3 _ hs.1).1
         · exact (hf3 _ hs.1).2.1
 ·
   have hGin_sub : ∀ e ∈ G_in, e ⊆ H9 := fun e he =>
     (eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9))
       (by rw [(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2])).symm ▸ inter_subset_right
   have hIn_vs_B : ∀ a ∈ G_in, ∀ b ∈ G', b ∉ G_in → (a ∩ b).Nonempty → cG a ≠ cG b := by
     intro a ha b hb hbn ⟨w, hw⟩; rw [mem_inter] at hw
     have hwH : w ∈ H9 := hGin_sub a ha hw.1
     dsimp only [cG]; rw [if_pos ha, if_neg hbn]
     by_cases h1b : h₁ ∈ b
     · rw [if_pos h1b]; have hs := hother_ok h₁ (by simp [H9]) b hb hbn h1b
       have hwh1 : w = h₁ := by
         have hb2 := hs.2 ▸ hw.2; rw [mem_insert, mem_singleton] at hb2
         exact hb2.resolve_right fun h => (mem_sdiff.mp (mem_filter.mp hs.1).1).2 (h ▸ hwH)
       exact ((hf1 _ hs.1).2.2 a ha (hwh1 ▸ hw.1)).symm
     · rw [if_neg h1b]
       by_cases h2b : h₂ ∈ b
       · rw [if_pos h2b]; have hs := hother_ok h₂ (by simp [H9]) b hb hbn h2b
         have hwh2 : w = h₂ := by
           have hb2 := hs.2 ▸ hw.2; rw [mem_insert, mem_singleton] at hb2
           exact hb2.resolve_right fun h => (mem_sdiff.mp (mem_filter.mp hs.1).1).2 (h ▸ hwH)
         exact ((hf2 _ hs.1).2.2 a ha (hwh2 ▸ hw.1)).symm
       · rw [if_neg h2b]
         have h3b : h₃ ∈ b := ((hG'_hit b hb).resolve_left h1b).resolve_left h2b
         have hs := hother_ok h₃ (by simp [H9]) b hb hbn h3b
         have hwh3 : w = h₃ := by
           have hb2 := hs.2 ▸ hw.2; rw [mem_insert, mem_singleton] at hb2
           exact hb2.resolve_right fun h => (mem_sdiff.mp (mem_filter.mp hs.1).1).2 (h ▸ hwH)
         exact ((hf3 _ hs.1).2.2 a ha (hwh3 ▸ hw.1)).symm
   have hdiff_star : ∀ (ha hb : Fin 13), ha ∈ H9 → hb ∈ H9 → ha ≠ hb →
       ∀ a ∈ G', a ∉ G_in → ha ∈ a → ∀ b ∈ G', b ∉ G_in → hb ∈ b → (a ∩ b).Nonempty →
       other ha a = other hb b := fun ha hb hha hhb hab a haG han haa b hbG hbn hbb ⟨w, hw⟩ => by
     rw [mem_inter] at hw
     have hsa := hother_ok ha hha a haG han haa; have hsb := hother_ok hb hhb b hbG hbn hbb
     rw [hsa.2, hsb.2, mem_insert, mem_singleton, mem_insert, mem_singleton] at hw
     rcases hw.1 with rfl | rfl <;> rcases hw.2 with h | h
     · exact (hab h).elim
     · exact ((mem_sdiff.mp (mem_filter.mp hsb.1).1).2 (h ▸ hha)).elim
     · exact ((mem_sdiff.mp (mem_filter.mp hsa.1).1).2 (h.symm ▸ hhb)).elim
     · exact h
   intro a ha b hb hne hint
   by_cases haIn : a ∈ G_in <;> by_cases hbIn : b ∈ G_in
   · dsimp only [cG]; rw [if_pos haIn, if_pos hbIn]; exact hcIn_prop a haIn b hbIn hne hint
   · exact hIn_vs_B a haIn b hb hbIn hint
   · exact (hIn_vs_B b hbIn a ha haIn (inter_comm a b ▸ hint)).symm
   · dsimp only [cG]; rw [if_neg haIn, if_neg hbIn]
     have h1_H : h₁ ∈ H9 := by simp [H9]
     have h2_H : h₂ ∈ H9 := by simp [H9]
     have h3_H : h₃ ∈ H9 := by simp [H9]
     by_cases ha1 : h₁ ∈ a <;> by_cases hb1 : h₁ ∈ b
     · rw [if_pos ha1, if_pos hb1]; intro heq
       have hsa := hother_ok h₁ h1_H a ha haIn ha1; have hsb := hother_ok h₁ h1_H b hb hbIn hb1
       exact hne (hsa.2.trans ((congrArg (fun u => ({h₁, u} : Block)) (hf1_inj hsa.1 hsb.1 heq)).trans hsb.2.symm))
     · rw [if_pos ha1, if_neg hb1]
       have hsa := hother_ok h₁ h1_H a ha haIn ha1
       by_cases hb2 : h₂ ∈ b
       · rw [if_pos hb2]; have hsb := hother_ok h₂ h2_H b hb hbIn hb2
         have hu := hdiff_star h₁ h₂ h1_H h2_H h12 a ha haIn ha1 b hb hbIn hb2 hint
         rw [hu]; exact h12c _ (mem_inter.mpr ⟨hu ▸ hsa.1, hsb.1⟩)
       · rw [if_neg hb2]; have hb3 : h₃ ∈ b := ((hG'_hit b hb).resolve_left hb1).resolve_left hb2
         have hsb := hother_ok h₃ h3_H b hb hbIn hb3
         have hu := hdiff_star h₁ h₃ h1_H h3_H h13 a ha haIn ha1 b hb hbIn hb3 hint
         rw [hu]; exact h13c _ (mem_inter.mpr ⟨hu ▸ hsa.1, hsb.1⟩)
     · rw [if_neg ha1, if_pos hb1]
       have hsb := hother_ok h₁ h1_H b hb hbIn hb1
       by_cases ha2 : h₂ ∈ a
       · rw [if_pos ha2]; have hsa := hother_ok h₂ h2_H a ha haIn ha2
         have hu := hdiff_star h₂ h₁ h2_H h1_H h12.symm a ha haIn ha2 b hb hbIn hb1 hint
         rw [hu]; exact (h12c _ (mem_inter.mpr ⟨hsb.1, hu ▸ hsa.1⟩)).symm
       · rw [if_neg ha2]; have ha3 : h₃ ∈ a := ((hG'_hit a ha).resolve_left ha1).resolve_left ha2
         have hsa := hother_ok h₃ h3_H a ha haIn ha3
         have hu := hdiff_star h₃ h₁ h3_H h1_H h13.symm a ha haIn ha3 b hb hbIn hb1 hint
         rw [hu]; exact (h13c _ (mem_inter.mpr ⟨hsb.1, hu ▸ hsa.1⟩)).symm
     · rw [if_neg ha1, if_neg hb1]
       by_cases ha2 : h₂ ∈ a <;> by_cases hb2 : h₂ ∈ b
       · rw [if_pos ha2, if_pos hb2]; intro heq
         have hsa := hother_ok h₂ h2_H a ha haIn ha2; have hsb := hother_ok h₂ h2_H b hb hbIn hb2
         exact hne (hsa.2.trans ((congrArg (fun u => ({h₂, u} : Block)) (hf2_inj hsa.1 hsb.1 heq)).trans hsb.2.symm))
       · rw [if_pos ha2, if_neg hb2]
         have hsa := hother_ok h₂ h2_H a ha haIn ha2
         have hb3 : h₃ ∈ b := ((hG'_hit b hb).resolve_left hb1).resolve_left hb2
         have hsb := hother_ok h₃ h3_H b hb hbIn hb3
         have hu := hdiff_star h₂ h₃ h2_H h3_H h23 a ha haIn ha2 b hb hbIn hb3 hint
         rw [hu]; exact h23c _ (mem_inter.mpr ⟨hu ▸ hsa.1, hsb.1⟩)
       · rw [if_neg ha2, if_pos hb2]
         have ha3 : h₃ ∈ a := ((hG'_hit a ha).resolve_left ha1).resolve_left ha2
         have hsa := hother_ok h₃ h3_H a ha haIn ha3
         have hsb := hother_ok h₂ h2_H b hb hbIn hb2
         have hu := hdiff_star h₃ h₂ h3_H h2_H h23.symm a ha haIn ha3 b hb hbIn hb2 hint
         rw [hu]; exact (h23c _ (mem_inter.mpr ⟨hsb.1, hu ▸ hsa.1⟩)).symm
       · rw [if_neg ha2, if_neg hb2]; intro heq
         have ha3 : h₃ ∈ a := ((hG'_hit a ha).resolve_left ha1).resolve_left ha2
         have hb3 : h₃ ∈ b := ((hG'_hit b hb).resolve_left hb1).resolve_left hb2
         have hsa := hother_ok h₃ h3_H a ha haIn ha3; have hsb := hother_ok h₃ h3_H b hb hbIn hb3
         exact hne (hsa.2.trans ((congrArg (fun u => ({h₃, u} : Block)) (hf3_inj hsa.1 hsb.1 heq)).trans hsb.2.symm))
lemma blockers_2prev_linear {L : Space} {c : Block → Fin 13}
   (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c)
   {M₁ M₂ : Block} {f₁ f₂ : Fin 13 → Fin 13}
   (hf1 : Set.InjOn f₁ (M₁ : Set (Fin 13))) (hf2 : Set.InjOn f₂ (M₂ : Set (Fin 13)))
   (_hdiff : ∀ u ∈ M₁ ∩ M₂, f₁ u ≠ f₂ u)
   {T : Block} (hTne : T.Nonempty) (F : Finset (Fin 13))
   (hdeg : ∀ u ∈ T, deg (L3 L) u ≤ if u ∈ M₁ ∩ M₂ then 4 else 5) :
   let Blk := fun u => U3 L c u ∪ (if u ∈ M₁ then {f₁ u} else ∅) ∪ (if u ∈ M₂ then {f₂ u} else ∅)
   let K := F.filter (fun γ => ∀ u ∈ T, γ ∈ Blk u)
   let p_of := fun γ => ((T ∩ M₁).filter (fun u => f₁ u = γ)).card + ((T ∩ M₂).filter (fun u => f₂ u = γ)).card
   K.card ≤ 6 ∧
   (∀ γ ∈ K, p_of γ ≤ 2 ∧ T.card - p_of γ ≤ (T.filter (fun u => γ ∈ U3 L c u)).card) ∧
   (∑ γ ∈ K, p_of γ ≤ (T ∩ M₁).card + (T ∩ M₂).card) ∧
   (T.card = 3 → 2 * (K.filter (fun γ => p_of γ = 0)).card ≤ 6 ∧
     (K.filter (fun γ => p_of γ = 0)).card + (K.filter (fun γ => p_of γ = 1)).card +
       (K.filter (fun γ => p_of γ = 2)).card = K.card ∧
     (K.filter (fun γ => p_of γ = 1)).card + 2 * (K.filter (fun γ => p_of γ = 2)).card = ∑ γ ∈ K, p_of γ) ∧
   (T.card = 4 → 4 * K.card ≤ 12 + 2 * ∑ γ ∈ K, p_of γ) ∧
   (T.card = 5 → 7 * K.card ≤ 20 + 3 * ∑ γ ∈ K, p_of γ) ∧
   (T.card = 6 → 12 * K.card ≤ 30 + 4 * ∑ γ ∈ K, p_of γ) := by
 intro Blk K p_of
 have hpb := bounded6_pair2Cost_bound hL hmax hb6 T
 have hK6 : K.card ≤ 6 := by
   obtain ⟨u, hu⟩ := hTne
   have hsub : K ⊆ Blk u := fun γ hγ => (mem_filter.mp hγ).2 u hu
   have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))
   have hd := hdeg u hu; have hU := card_U3_eq hb6.1 u
   by_cases h1m : u ∈ M₁ <;> by_cases h2m : u ∈ M₂
   · have hm : u ∈ M₁ ∩ M₂ := mem_inter.mpr ⟨h1m, h2m⟩
     simp only [h1m, h2m, hm, ↓reduceIte, card_singleton] at h1 hd; omega
   · have hm : u ∉ M₁ ∩ M₂ := fun h => h2m (mem_inter.mp h).2
     simp only [h1m, h2m, hm, ↓reduceIte, card_singleton, card_empty] at h1 hd; omega
   · have hm : u ∉ M₁ ∩ M₂ := fun h => h1m (mem_inter.mp h).1
     simp only [h1m, h2m, hm, ↓reduceIte, card_singleton, card_empty] at h1 hd; omega
   · have hm : u ∉ M₁ ∩ M₂ := fun h => h1m (mem_inter.mp h).1
     simp only [h1m, h2m, hm, ↓reduceIte, card_empty] at h1 hd; omega
 have hp_le1 : ∀ γ : Fin 13, ((T ∩ M₁).filter (fun u => f₁ u = γ)).card ≤ 1 ∧
     ((T ∩ M₂).filter (fun u => f₂ u = γ)).card ≤ 1 := fun γ => by
   constructor
   · rw [card_le_one]; intro a ha b hb; rw [mem_filter, mem_inter] at ha hb
     exact hf1 ha.1.2 hb.1.2 (ha.2.trans hb.2.symm)
   · rw [card_le_one]; intro a ha b hb; rw [mem_filter, mem_inter] at ha hb
     exact hf2 ha.1.2 hb.1.2 (ha.2.trans hb.2.symm)
 have hp_spec : ∀ γ ∈ K, p_of γ ≤ 2 ∧ T.card - p_of γ ≤ (T.filter (fun u => γ ∈ U3 L c u)).card := by
   intro γ hγ
   refine ⟨by have := hp_le1 γ; dsimp only [p_of]; omega, ?_⟩
   set S1 := (T ∩ M₁).filter (fun u => f₁ u = γ)
   set S2 := (T ∩ M₂).filter (fun u => f₂ u = γ)
   have hsub : T \ (S1 ∪ S2) ⊆ T.filter (fun u => γ ∈ U3 L c u) := fun u hu => by
     rw [mem_sdiff, mem_union, not_or] at hu
     have hb := (mem_filter.mp hγ).2 u hu.1; dsimp only [Blk] at hb
     simp only [mem_union] at hb
     refine mem_filter.mpr ⟨hu.1, ?_⟩
     rcases hb with (hU | h1) | h2
     · exact hU
     · exfalso; split_ifs at h1 with hm1
       · exact hu.2.1 (mem_filter.mpr ⟨mem_inter.mpr ⟨hu.1, hm1⟩, (mem_singleton.mp h1).symm⟩)
       · exact notMem_empty γ h1
     · exfalso; split_ifs at h2 with hm2
       · exact hu.2.2 (mem_filter.mpr ⟨mem_inter.mpr ⟨hu.1, hm2⟩, (mem_singleton.mp h2).symm⟩)
       · exact notMem_empty γ h2
   have h1 := card_le_card hsub
   have h2 : T.card - (S1 ∪ S2).card ≤ (T \ (S1 ∪ S2)).card := by
     rw [card_sdiff]; have := card_le_card (inter_subset_left (s₁ := S1 ∪ S2) (s₂ := T)); omega
   have h3 := card_union_le S1 S2
   dsimp only [p_of, S1, S2] at h1 h2 h3 ⊢; omega
 have hsum_p : ∑ γ ∈ K, p_of γ ≤ (T ∩ M₁).card + (T ∩ M₂).card := by
   have hs1 : ∑ γ ∈ K, ((T ∩ M₁).filter (fun u => f₁ u = γ)).card ≤ (T ∩ M₁).card := by
     calc ∑ γ ∈ K, ((T ∩ M₁).filter (fun u => f₁ u = γ)).card
         ≤ ∑ γ : Fin 13, ((T ∩ M₁).filter (fun u => f₁ u = γ)).card :=
           sum_le_sum_of_subset_of_nonneg (subset_univ K) (fun _ _ _ => Nat.zero_le _)
       _ = (T ∩ M₁).card := (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
   have hs2 : ∑ γ ∈ K, ((T ∩ M₂).filter (fun u => f₂ u = γ)).card ≤ (T ∩ M₂).card := by
     calc ∑ γ ∈ K, ((T ∩ M₂).filter (fun u => f₂ u = γ)).card
         ≤ ∑ γ : Fin 13, ((T ∩ M₂).filter (fun u => f₂ u = γ)).card :=
           sum_le_sum_of_subset_of_nonneg (subset_univ K) (fun _ _ _ => Nat.zero_le _)
       _ = (T ∩ M₂).card := (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
   dsimp only [p_of]; rw [sum_add_distrib]; omega
 have hsum_cost : ∑ γ ∈ K, pair2Cost (T.card - p_of γ) ≤ T.card * (T.card - 1) := by
   calc ∑ γ ∈ K, pair2Cost (T.card - p_of γ)
       ≤ ∑ γ ∈ K, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
         sum_le_sum fun γ hγ => pair2Cost_mono (hp_spec γ hγ).2
     _ ≤ ∑ γ : Fin 13, pair2Cost (T.filter (fun u => γ ∈ U3 L c u)).card :=
         sum_le_sum_of_subset_of_nonneg (subset_univ K) (fun _ _ _ => Nat.zero_le _)
     _ ≤ T.card * (T.card - 1) := hpb.2
 have hlin : ∀ (A B : ℕ), (∀ p ≤ 2, A ≤ pair2Cost (T.card - p) + B * p) →
     A * K.card ≤ T.card * (T.card - 1) + B * ∑ γ ∈ K, p_of γ := fun A B hAB => by
   have h1 : A * K.card ≤ ∑ γ ∈ K, (pair2Cost (T.card - p_of γ) + B * p_of γ) := by
     calc A * K.card = ∑ _γ ∈ K, A := by rw [sum_const, smul_eq_mul, mul_comm]
       _ ≤ ∑ γ ∈ K, (pair2Cost (T.card - p_of γ) + B * p_of γ) := sum_le_sum fun γ hγ => hAB (p_of γ) (hp_spec γ hγ).1
   rw [sum_add_distrib, ← mul_sum] at h1; omega
 refine ⟨hK6, hp_spec, hsum_p, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_, fun h6 => ?_⟩
 ·
   set K0 := K.filter (fun γ => p_of γ = 0)
   set K1 := K.filter (fun γ => p_of γ = 1)
   set K2 := K.filter (fun γ => p_of γ = 2)
   have hK0_le : 2 * K0.card ≤ 6 := by
     calc 2 * K0.card = ∑ γ ∈ K0, pair2Cost (T.card - p_of γ) := by
           rw [sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2, h3], sum_const, smul_eq_mul, mul_comm]; rfl
       _ ≤ ∑ γ ∈ K, pair2Cost (T.card - p_of γ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ K) (fun _ _ _ => Nat.zero_le _)
       _ ≤ 6 := by rw [h3] at hsum_cost ⊢; exact hsum_cost
   have hpart_pt : ∀ γ ∈ K, (if p_of γ = 0 then 1 else 0) + (if p_of γ = 1 then 1 else 0) + (if p_of γ = 2 then 1 else 0) = 1 :=
     fun γ hγ => by have := (hp_spec γ hγ).1; interval_cases (p_of γ) <;> rfl
   have hp_pt : ∀ γ ∈ K, (if p_of γ = 1 then 1 else 0) + 2 * (if p_of γ = 2 then 1 else 0) = p_of γ :=
     fun γ hγ => by have := (hp_spec γ hγ).1; interval_cases (p_of γ) <;> rfl
   have hsum1 : K0.card + K1.card + K2.card = K.card := by
     have h := sum_congr rfl hpart_pt
     simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one] at h
     exact h
   have hsum2 : K1.card + 2 * K2.card = ∑ γ ∈ K, p_of γ := by
     have h := sum_congr rfl hp_pt
     simp only [sum_add_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one] at h
     exact h
   exact ⟨hK0_le, hsum1, hsum2⟩
 · have := hlin 4 2 (fun p hp => by rw [h4]; interval_cases p <;> decide)
   rw [h4] at this; exact this
 · have := hlin 7 3 (fun p hp => by rw [h5]; interval_cases p <;> decide)
   rw [h5] at this; exact this
 · have := hlin 12 4 (fun p hp => by rw [h6]; interval_cases p <;> decide)
   rw [h6] at this; exact this
lemma mk_cIn_of_three {L : Space} {c3 : Block → Fin 13} {h₁ h₂ h₃ : Fin 13}
   (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
   {G_in : Space} (hGin_sub : ∀ e ∈ G_in, e = {h₁, h₂} ∨ e = {h₁, h₃} ∨ e = {h₂, h₃})
   {c12 c13 c23 : Fin 13} (h12_13 : c12 ≠ c13) (h12_23 : c12 ≠ c23) (h13_23 : c13 ≠ c23)
   (h12_ok : c12 ∉ U3 L c3 h₁ ∧ c12 ∉ U3 L c3 h₂)
   (h13_ok : c13 ∉ U3 L c3 h₁ ∧ c13 ∉ U3 L c3 h₃)
   (h23_ok : c23 ∉ U3 L c3 h₂ ∧ c23 ∉ U3 L c3 h₃) :
   let cIn : Block → Fin 13 := fun e => if e = {h₁, h₂} then c12 else if e = {h₁, h₃} then c13 else c23
   IsProper G_in 13 cIn ∧ (∀ e ∈ G_in, ∀ v ∈ e, cIn e ∉ U3 L c3 v) ∧
   (∀ e ∈ G_in, (e = {h₁, h₂} ∧ cIn e = c12) ∨ (e = {h₁, h₃} ∧ cIn e = c13) ∨ (e = {h₂, h₃} ∧ cIn e = c23)) := by
 intro cIn
 have hne1 : ({h₁, h₃} : Block) ≠ {h₁, h₂} := fun h => by
   have : h₃ ∈ ({h₁, h₂} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self h₃)
   rw [mem_insert, mem_singleton] at this; rcases this with h' | h' <;> [exact h13 h'.symm; exact h23 h'.symm]
 have hne2 : ({h₂, h₃} : Block) ≠ {h₁, h₂} := fun h => by
   have : h₃ ∈ ({h₁, h₂} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self h₃)
   rw [mem_insert, mem_singleton] at this; rcases this with h' | h' <;> [exact h13 h'.symm; exact h23 h'.symm]
 have hne3 : ({h₂, h₃} : Block) ≠ {h₁, h₃} := fun h => by
   have : h₂ ∈ ({h₁, h₃} : Block) := h ▸ mem_insert_self h₂ {h₃}
   rw [mem_insert, mem_singleton] at this; rcases this with h' | h' <;> [exact h12 h'.symm; exact h23 h']
 have hv12 : cIn {h₁, h₂} = c12 := by simp [cIn]
 have hv13 : cIn {h₁, h₃} = c13 := by dsimp only [cIn]; rw [if_neg hne1, if_pos rfl]
 have hv23 : cIn {h₂, h₃} = c23 := by dsimp only [cIn]; rw [if_neg hne2, if_neg hne3]
 refine ⟨?_, ?_, fun e he => by rcases hGin_sub e he with rfl | rfl | rfl; exact Or.inl ⟨rfl, hv12⟩; exact Or.inr (Or.inl ⟨rfl, hv13⟩); exact Or.inr (Or.inr ⟨rfl, hv23⟩)⟩
 · intro a ha b hb hne _
   rcases hGin_sub a ha with rfl | rfl | rfl <;> rcases hGin_sub b hb with rfl | rfl | rfl
   · exact (hne rfl).elim
   · rw [hv12, hv13]; exact h12_13
   · rw [hv12, hv23]; exact h12_23
   · rw [hv13, hv12]; exact h12_13.symm
   · exact (hne rfl).elim
   · rw [hv13, hv23]; exact h13_23
   · rw [hv23, hv12]; exact h12_23.symm
   · rw [hv23, hv13]; exact h13_23.symm
   · exact (hne rfl).elim
 · intro e he v hv
   rcases hGin_sub e he with rfl | rfl | rfl <;> rw [mem_insert, mem_singleton] at hv
   · rw [hv12]; rcases hv with rfl | rfl; exact h12_ok.1; exact h12_ok.2
   · rw [hv13]; rcases hv with rfl | rfl; exact h13_ok.1; exact h13_ok.2
   · rw [hv23]; rcases hv with rfl | rfl; exact h23_ok.1; exact h23_ok.2
lemma mem_F13 {L : Space} {c : Block → Fin 13} {v γ : Fin 13} :
   γ ∈ F13 L c v ↔ γ ∉ U3 L c v := by simp [F13]
private lemma tperm132 (a b c : Fin 13) : ({a, c, b} : Block) = {a, b, c} := by rw [pair_comm c b]
private lemma tperm213 (a b c : Fin 13) : ({b, a, c} : Block) = {a, b, c} := by rw [insert_comm]
private lemma tperm231 (a b c : Fin 13) : ({b, c, a} : Block) = {a, b, c} := by rw [pair_comm c a, insert_comm]
private lemma tperm312 (a b c : Fin 13) : ({c, a, b} : Block) = {a, b, c} := by rw [insert_comm, pair_comm c b]
lemma injOn_insert_ite {S : Block} {a val : Fin 13} {f : Fin 13 → Fin 13}
   (hf : Set.InjOn f (S : Set (Fin 13))) (hnot : ∀ u ∈ S, val ≠ f u) :
   Set.InjOn (fun u => if u = a then val else f u) ((insert a S : Block) : Set (Fin 13)) := by
 intro x hx y hy heq
 dsimp only at heq
 have hx' := mem_insert.mp (mem_coe.mp hx); have hy' := mem_insert.mp (mem_coe.mp hy)
 by_cases hxa : x = a <;> by_cases hya : y = a
 · exact hxa.trans hya.symm
 · rw [if_pos hxa, if_neg hya] at heq; exact (hnot y (hy'.resolve_left hya) heq).elim
 · rw [if_neg hxa, if_pos hya] at heq; exact (hnot x (hx'.resolve_left hxa) heq.symm).elim
 · rw [if_neg hxa, if_neg hya] at heq; exact hf (hx'.resolve_left hxa) (hy'.resolve_left hya) heq
lemma h9_3_common {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
   (hdeg_bal : ∀ v : Fin 13, 2 * deg (L3 L) v + deg (S'.filter (fun b => b.card = 2)) v ≤ 12)
   (hH9_deg : ∀ v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v),
     6 ≤ deg (S'.filter (fun b => b.card = 2)) v ∧ deg (L3 L) v ≤ 3)
   (hedge : ∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ S'.filter (fun b => b.card = 2) →
     (u ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) ∨
       v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)) ∧
     ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
     ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ (S'.filter (fun b => b.card = 2)).card))
   {h₁ h₂ h₃ : Fin 13} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
   (hH9_eq : (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) = {h₁, h₂, h₃})
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e)
   (hall3 : ∀ b ∈ L3 L, b.card = 3) :
   let G' := S'.filter (fun b => b.card = 2)
   let H9 : Block := {h₁, h₂, h₃}
   let U : Block := univ \ H9
   let G_in := G'.filter (fun e => (e ∩ H9).card = 2)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   let Z := U.filter (fun u => deg G' u = 3)
   (∀ e ∈ G_in, e = {h₁, h₂} ∨ e = {h₁, h₃} ∨ e = {h₂, h₃}) ∧
   G_in.card ≤ 3 ∧
   (E2 L).card ≤ 18 ∧
   G'.card ≤ (E2 L).card ∧
   (univ.filter (fun v : Fin 13 => deg G' v % 2 = 1)).card ≤ 2 * (18 - G'.card) ∧
   deg G' h₁ + deg G' h₂ + deg G' h₃ = G'.card + G_in.card ∧
   deg G_in h₁ + deg G_in h₂ + deg G_in h₃ = 2 * G_in.card ∧
   (∀ h ∈ H9, (N h).card + deg G_in h = deg G' h) ∧
   (∀ u ∈ U, deg G' u ≤ 3 ∧ deg G' u = (if u ∈ N h₁ then 1 else 0) + (if u ∈ N h₂ then 1 else 0) + (if u ∈ N h₃ then 1 else 0)) ∧
   Z = N h₁ ∩ N h₂ ∩ N h₃ ∧
   (∀ h ∈ H9, deg G' h ≤ 7 → ∀ u ∈ N h, 2 ≤ deg G' u) := by
 intro G' H9 U G_in N Z
 have h1H : h₁ ∈ H9 := by simp [H9]
 have h2H : h₂ ∈ H9 := by simp [H9]
 have h3H : h₃ ∈ H9 := by simp [H9]
 have hGin_sub : ∀ e ∈ G_in, e = {h₁, h₂} ∨ e = {h₁, h₃} ∨ e = {h₂, h₃} := fun e he => by
   have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
   have heH : e ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := e) (s₂ := H9))
     (by rw [(mem_filter.mp he).2, he2])).symm ▸ inter_subset_right
   obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
   have hx := heH (mem_insert_self x {y}); have hy := heH (mem_insert_of_mem (mem_singleton_self y))
   simp only [H9, mem_insert, mem_singleton] at hx hy
   rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
   · exact (hxy rfl).elim
   · exact Or.inl rfl
   · exact Or.inr (Or.inl rfl)
   · rw [pair_comm]; exact Or.inl rfl
   · exact (hxy rfl).elim
   · exact Or.inr (Or.inr rfl)
   · rw [pair_comm]; exact Or.inr (Or.inl rfl)
   · rw [pair_comm]; exact Or.inr (Or.inr rfl)
   · exact (hxy rfl).elim
 have hGin_le3 : G_in.card ≤ 3 :=
   (card_le_card (show G_in ⊆ {{h₁, h₂}, {h₁, h₃}, {h₂, h₃}} from fun e he => by
     rcases hGin_sub e he with rfl | rfl | rfl <;> simp)).trans (card_insert_le3 _ _ _)
 have hE2_even : ∀ v : Fin 13, 2 * deg (L3 L) v + deg (E2 L) v = 12 := fun v => by
   have h12' := sum_inc_card_sub_one_eq_12 hL v
   have hsp : inc (L3 L) v ∪ inc (E2 L) v = inc L v ∧ Disjoint (inc (L3 L) v) (inc (E2 L) v) := by
     refine ⟨?_, ?_⟩
     · ext a; simp only [inc, L3, E2, mem_union, mem_filter]
       exact ⟨fun h => by rcases h with ⟨⟨h, _⟩, hv⟩ | ⟨⟨h, _⟩, hv⟩ <;> exact ⟨h, hv⟩,
              fun ⟨ha, hv⟩ => by have := hL.hcard a ha; by_cases h3 : 3 ≤ a.card; exact Or.inl ⟨⟨ha, h3⟩, hv⟩; exact Or.inr ⟨⟨ha, by omega⟩, hv⟩⟩
     · rw [disjoint_left]; intro a h1 h2; have := (mem_filter.mp (mem_filter.mp h1).1).2; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
   rw [← hsp.1, sum_union hsp.2] at h12'
   have h3s : ∑ a ∈ inc (L3 L) v, (a.card - 1) = 2 * deg (L3 L) v := by
     rw [sum_congr rfl fun a ha => by rw [hall3 a (mem_filter.mp ha).1], sum_const, smul_eq_mul, mul_comm, deg]
   have h2s : ∑ a ∈ inc (E2 L) v, (a.card - 1) = deg (E2 L) v := by
     rw [sum_congr rfl fun a ha => show a.card - 1 = 1 by have := (mem_filter.mp (mem_filter.mp ha).1).2; omega,
       sum_const, smul_eq_mul, mul_one, deg]
   omega
 have hbud := pair_budget_le_five hL hmax
 have hE2_le18 : (E2 L).card ≤ 18 := by omega
 have hG'subE2 : G' ⊆ E2 L := fun e he => mem_filter.mpr ⟨hS'L (mem_filter.mp he).1, (mem_filter.mp he).2⟩
 have hG'_le_E2 : G'.card ≤ (E2 L).card := card_le_card hG'subE2
 have hodd_le : (univ.filter (fun v : Fin 13 => deg G' v % 2 = 1)).card ≤ 2 * (18 - G'.card) := by
   have hsum_deg : ∀ S : Space, (∀ e ∈ S, e.card = 2) → ∑ v : Fin 13, deg S v = 2 * S.card := fun S h2 => by
     trans ∑ v : Fin 13, ∑ e ∈ S, (if v ∈ e then 1 else 0)
     · refine sum_congr rfl fun v _ => by rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
     · rw [sum_comm]; refine (sum_congr rfl fun e he => by
         rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter, h2 e he]).trans ?_
       rw [sum_const, smul_eq_mul, mul_comm]
   have hle : ∀ v : Fin 13, deg G' v ≤ deg (E2 L) v := fun v => card_le_card (filter_subset_filter _ hG'subE2)
   have hadd : ∑ v : Fin 13, (deg (E2 L) v - deg G' v) + ∑ v : Fin 13, deg G' v = ∑ v : Fin 13, deg (E2 L) v := by
     rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => Nat.sub_add_cancel (hle v)
   rw [hsum_deg G' (fun e he => (mem_filter.mp he).2), hsum_deg (E2 L) (fun e he => (mem_filter.mp he).2)] at hadd
   have hge : (univ.filter (fun v : Fin 13 => deg G' v % 2 = 1)).card ≤ ∑ v : Fin 13, (deg (E2 L) v - deg G' v) := by
     calc (univ.filter (fun v : Fin 13 => deg G' v % 2 = 1)).card
         = ∑ _v ∈ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1), 1 := by simp
       _ ≤ ∑ v ∈ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1), (deg (E2 L) v - deg G' v) := sum_le_sum fun v hv => by
           have h1 := (mem_filter.mp hv).2; have h2 := hE2_even v; have h3 := hle v; omega
       _ ≤ ∑ v : Fin 13, (deg (E2 L) v - deg G' v) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
   omega
 have hsumG_H9 : ∑ h ∈ H9, deg G' h = G'.card + G_in.card := by
   trans ∑ e ∈ G', (e ∩ H9).card
   · trans ∑ h ∈ H9, ∑ e ∈ G', (if h ∈ e then 1 else 0)
     · refine sum_congr rfl fun h _ => by rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
     · rw [sum_comm]; refine sum_congr rfl fun e _ => by
         rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
   · have hpt : ∀ e ∈ G', (e ∩ H9).card = 1 + if e ∈ G_in then 1 else 0 := fun e he => by
       have hpos : 1 ≤ (e ∩ H9).card := by
         rcases hG'_hit e he with h | h | h
         · exact card_pos.mpr ⟨h₁, mem_inter.mpr ⟨h, h1H⟩⟩
         · exact card_pos.mpr ⟨h₂, mem_inter.mpr ⟨h, h2H⟩⟩
         · exact card_pos.mpr ⟨h₃, mem_inter.mpr ⟨h, h3H⟩⟩
       have hle2 : (e ∩ H9).card ≤ 2 := (card_le_card (inter_subset_left (s₁ := e) (s₂ := H9))).trans_eq (mem_filter.mp he).2
       by_cases hin : e ∈ G_in
       · rw [if_pos hin, (mem_filter.mp hin).2]
       · rw [if_neg hin]; have hne2 : (e ∩ H9).card ≠ 2 := fun h2 => hin (mem_filter.mpr ⟨he, h2⟩); omega
     rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
       sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
     congr 2; ext e; simp only [G_in, mem_filter]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩
 have hsumG : deg G' h₁ + deg G' h₂ + deg G' h₃ = G'.card + G_in.card := by
   rw [show H9 = {h₁, h₂, h₃} from rfl, sum_insert, sum_insert, sum_singleton] at hsumG_H9
   · omega
   · simp only [mem_singleton]; exact h23
   · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩
 have hsum_in : deg G_in h₁ + deg G_in h₂ + deg G_in h₃ = 2 * G_in.card := by
   have hs : ∑ h ∈ H9, deg G_in h = 2 * G_in.card := by
     trans ∑ e ∈ G_in, (e ∩ H9).card
     · trans ∑ h ∈ H9, ∑ e ∈ G_in, (if h ∈ e then 1 else 0)
       · refine sum_congr rfl fun h _ => by rw [deg, inc, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
       · rw [sum_comm]; refine sum_congr rfl fun e _ => by
           rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
     · rw [sum_congr rfl fun e he => (mem_filter.mp he).2, sum_const, smul_eq_mul, mul_comm]
   rw [show H9 = {h₁, h₂, h₃} from rfl, sum_insert, sum_insert, sum_singleton] at hs
   · omega
   · simp only [mem_singleton]; exact h23
   · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩
 have hN_card : ∀ h ∈ H9, (N h).card + deg G_in h = deg G' h := fun h hh => by
   have himg : (N h).image (fun u => ({h, u} : Block)) = inc G' h \ inc G_in h := by
     ext e; simp only [N, inc, mem_image, mem_filter, mem_sdiff]
     constructor
     · rintro ⟨u, ⟨huU, he⟩, rfl⟩
       refine ⟨⟨he, mem_insert_self _ _⟩, fun hin => (mem_sdiff.mp huU).2 ?_⟩
       have heH : ({h, u} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {h, u}) (s₂ := H9))
         (by rw [(mem_filter.mp hin.1).2, (mem_filter.mp he).2])).symm ▸ inter_subset_right
       exact heH (mem_insert_of_mem (mem_singleton_self u))
     · rintro ⟨⟨he, hhe⟩, hnin⟩
       obtain ⟨u, huh, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he).2 hhe
       have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u, fun huH => hnin ⟨mem_filter.mpr ⟨he, by
         have hs : ({h, u} : Block) ⊆ H9 := by intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
         rw [inter_eq_left.mpr hs, card_pair huh.symm]⟩, hhe⟩⟩
       exact ⟨u, ⟨huU, he⟩, rfl⟩
   have hinj : Set.InjOn (fun u => ({h, u} : Block)) ((N h : Finset _) : Set _) := fun u₁ h1 u₂ h2 heq => by
     dsimp only at heq
     have hne : u₁ ≠ h := fun he => (mem_sdiff.mp (mem_filter.mp (mem_coe.mp h1)).1).2 (he ▸ hh)
     have hm : u₁ ∈ ({h, u₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
     rw [mem_insert, mem_singleton] at hm; exact hm.resolve_left hne
   have hsub : inc G_in h ⊆ inc G' h := filter_subset_filter _ (filter_subset _ G')
   have hc : (N h).card = deg G' h - deg G_in h := by
     rw [← card_image_of_injOn hinj, himg, card_sdiff, inter_eq_left.mpr hsub, deg, deg]
   have := card_le_card hsub; rw [deg, deg] at *; omega
 have hdegU_le3 : ∀ u ∈ U, deg G' u ≤ 3 ∧ deg G' u = (if u ∈ N h₁ then 1 else 0) + (if u ∈ N h₂ then 1 else 0) + (if u ∈ N h₃ then 1 else 0) := by
   intro u hu
   have huH : u ∉ H9 := (mem_sdiff.mp hu).2
   have heq : inc G' u = (H9.filter (fun h => u ∈ N h)).image (fun h => ({h, u} : Block)) := by
     ext e; simp only [inc, N, mem_image, mem_filter]
     constructor
     · rintro ⟨he, hue⟩
       obtain ⟨w, hwu, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp he).2 hue
       have hwH : w ∈ H9 := by
         have := (hedge u w hwu.symm he).1; rw [hH9_eq] at this; exact this.resolve_left huH
       exact ⟨w, ⟨hwH, hu, pair_comm u w ▸ he⟩, pair_comm w u⟩
     · rintro ⟨h, ⟨_, _, he⟩, rfl⟩; exact ⟨he, mem_insert_of_mem (mem_singleton_self u)⟩
   have hinj : Set.InjOn (fun h => ({h, u} : Block)) ((H9.filter (fun h => u ∈ N h) : Finset _) : Set _) := fun a ha b hb hpair => by
     dsimp only at hpair
     have hau : a ≠ u := fun h => huH (h ▸ (mem_filter.mp (mem_coe.mp ha)).1)
     have hm : a ∈ ({b, u} : Block) := hpair ▸ mem_insert_self a {u}
     rw [mem_insert, mem_singleton] at hm; exact hm.resolve_right hau
   have hcard : deg G' u = (H9.filter (fun h => u ∈ N h)).card := by rw [deg, heq, card_image_of_injOn hinj]
   have hsum : (H9.filter (fun h => u ∈ N h)).card = (if u ∈ N h₁ then 1 else 0) + (if u ∈ N h₂ then 1 else 0) + (if u ∈ N h₃ then 1 else 0) := by
     have hs : (H9.filter (fun h => u ∈ N h)).card = ∑ h ∈ H9, (if u ∈ N h then 1 else 0) := by
       rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
     rw [hs, show H9 = {h₁, h₂, h₃} from rfl, sum_insert, sum_insert, sum_singleton]
     · omega
     · simp only [mem_singleton]; exact h23
     · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩
   rw [hcard, hsum]; split_ifs <;> omega
 have hZ_eq : Z = N h₁ ∩ N h₂ ∩ N h₃ := by
   ext u; simp only [Z, mem_filter, mem_inter]
   constructor
   · rintro ⟨huU, hu3⟩
     have hd := (hdegU_le3 u huU).2; rw [hu3] at hd
     by_cases h1 : u ∈ N h₁ <;> by_cases h2 : u ∈ N h₂ <;> by_cases h3 : u ∈ N h₃ <;> simp only [h1, h2, h3, ↓reduceIte] at hd <;> first | exact ⟨⟨h1, h2⟩, h3⟩ | omega
   · rintro ⟨⟨h1, h2⟩, h3⟩
     have huU := (mem_filter.mp h1).1; have hd := (hdegU_le3 u huU).2
     rw [if_pos h1, if_pos h2, if_pos h3] at hd; exact ⟨huU, hd⟩
 have hno_deg1 : ∀ h ∈ H9, deg G' h ≤ 7 → ∀ u ∈ N h, 2 ≤ deg G' u := by
   intro h hh hle7 u hu
   have huU := (mem_filter.mp hu).1; have heG := (mem_filter.mp hu).2
   have huh : u ≠ h := fun heq => (mem_sdiff.mp huU).2 (heq ▸ hh)
   have hhH9 : h ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) := hH9_eq.symm ▸ hh
   have hS'h_ge9 : 9 ≤ deg S' h := (mem_filter.mp hhH9).2
   have hS'h_le9 : deg S' h ≤ 9 := by have := deg_S'_le hL hS'L h; have := hdeg_bal h; have := (hH9_deg h hhH9).1; dsimp only [G'] at hle7; omega
   have hkb := kempe_edge_bounds hL hmax hS'L hnot hmin huh (mem_filter.mp (pair_comm h u ▸ heG)).1
   have hno69 := (hedge u h huh (pair_comm h u ▸ heG)).2.1
   have hS'u_ge7 : 7 ≤ deg S' u := by have : deg S' u ≠ 6 := fun h6 => hno69 ⟨h6, by omega⟩; omega
   have := deg_S'_le hL hS'L u; have := hdeg_bal u; dsimp only [G']; omega
 exact ⟨hGin_sub, hGin_le3, hE2_le18, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩
lemma three_set_venn (N₁ N₂ N₃ : Block) :
   N₁.card = (N₁ \ (N₂ ∪ N₃)).card + ((N₁ ∩ N₂) \ N₃).card + ((N₁ ∩ N₃) \ N₂).card + (N₁ ∩ N₂ ∩ N₃).card ∧
   N₂.card = (N₂ \ (N₁ ∪ N₃)).card + ((N₁ ∩ N₂) \ N₃).card + ((N₂ ∩ N₃) \ N₁).card + (N₁ ∩ N₂ ∩ N₃).card ∧
   N₃.card = (N₃ \ (N₁ ∪ N₂)).card + ((N₁ ∩ N₃) \ N₂).card + ((N₂ ∩ N₃) \ N₁).card + (N₁ ∩ N₂ ∩ N₃).card ∧
   (N₁ ∩ N₂).card = ((N₁ ∩ N₂) \ N₃).card + (N₁ ∩ N₂ ∩ N₃).card ∧
   (N₁ ∩ N₃).card = ((N₁ ∩ N₃) \ N₂).card + (N₁ ∩ N₂ ∩ N₃).card ∧
   (N₂ ∩ N₃).card = ((N₂ ∩ N₃) \ N₁).card + (N₁ ∩ N₂ ∩ N₃).card := by
 set Z := N₁ ∩ N₂ ∩ N₃
 have hpart : ∀ (A B C : Block), A.card = (A \ (B ∪ C)).card + ((A ∩ B) \ C).card + ((A ∩ C) \ B).card + (A ∩ B ∩ C).card := by
   intro A B C
   have h1 : A = (A \ (B ∪ C)) ∪ ((A ∩ B) \ C) ∪ ((A ∩ C) \ B) ∪ (A ∩ B ∩ C) := by ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
   have hd1 : Disjoint (A \ (B ∪ C)) ((A ∩ B) \ C) := by rw [disjoint_left]; intro x h1 h2; simp only [mem_sdiff, mem_union, mem_inter] at h1 h2; tauto
   have hd2 : Disjoint ((A \ (B ∪ C)) ∪ ((A ∩ B) \ C)) ((A ∩ C) \ B) := by rw [disjoint_left]; intro x h1 h2; simp only [mem_union, mem_sdiff, mem_inter] at h1 h2; tauto
   have hd3 : Disjoint ((A \ (B ∪ C)) ∪ ((A ∩ B) \ C) ∪ ((A ∩ C) \ B)) (A ∩ B ∩ C) := by rw [disjoint_left]; intro x h1 h2; simp only [mem_union, mem_sdiff, mem_inter] at h1 h2; tauto
   conv_lhs => rw [h1]
   rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
 have hp2 : ∀ (A B C : Block), (A ∩ B).card = ((A ∩ B) \ C).card + (A ∩ B ∩ C).card := fun A B C =>
   (card_sdiff_add_card_inter (A ∩ B) C).symm
 have h1 := hpart N₁ N₂ N₃; have h2 := hpart N₂ N₁ N₃; have h3 := hpart N₃ N₁ N₂
 have hz2 : N₂ ∩ N₁ ∩ N₃ = Z := by dsimp only [Z]; rw [inter_comm N₂ N₁]
 have hz3 : N₃ ∩ N₁ ∩ N₂ = Z := by dsimp only [Z]; rw [inter_comm N₃ N₁, inter_assoc, inter_comm N₃ N₂, ← inter_assoc]
 have hz13 : N₁ ∩ N₃ ∩ N₂ = Z := by dsimp only [Z]; rw [inter_assoc, inter_comm N₃ N₂, ← inter_assoc]
 have hz23 : N₂ ∩ N₃ ∩ N₁ = Z := by dsimp only [Z]; rw [inter_comm _ N₁, ← inter_assoc]
 rw [inter_comm N₂ N₁] at h2; rw [inter_comm N₃ N₁, inter_comm N₃ N₂, hz13] at h3
 have p12 := hp2 N₁ N₂ N₃; have p13 := hp2 N₁ N₃ N₂; rw [hz13] at p13; have p23 := hp2 N₂ N₃ N₁; rw [hz23] at p23
 exact ⟨h1, h2, h3, p12, p13, p23⟩
lemma h9_3_D_empty_perm {G' : Space} {U : Block} {N : Fin 13 → Block} (x y z : Fin 13)
   (hN : ∀ u ∈ N x, u ∈ U)
   (hdeg : ∀ u ∈ U, deg G' u = (if u ∈ N x then 1 else 0) + (if u ∈ N y then 1 else 0) + (if u ∈ N z then 1 else 0))
   (hno1 : ∀ u ∈ N x, 2 ≤ deg G' u) :
   (N x \ (N y ∪ N z)).card = 0 := by
 rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
 rw [mem_sdiff, mem_union, not_or] at hu
 have hd := hdeg u (hN u hu.1)
 rw [if_pos hu.1, if_neg hu.2.1, if_neg hu.2.2] at hd
 have := hno1 u hu.1; omega
lemma case_H9_3_a0_ein01 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
   (hdeg_bal : ∀ v : Fin 13, 2 * deg (L3 L) v + deg (S'.filter (fun b => b.card = 2)) v ≤ 12)
   (hH9_deg : ∀ v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v),
     6 ≤ deg (S'.filter (fun b => b.card = 2)) v ∧ deg (L3 L) v ≤ 3)
   (hedge : ∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ S'.filter (fun b => b.card = 2) →
     (u ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) ∨
       v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)) ∧
     ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
     ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ (S'.filter (fun b => b.card = 2)).card))
   {a₁ a₂ a₃ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hH9_eq : (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) = {a₁, a₂, a₃})
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   (hall3 : ∀ b ∈ L3 L, b.card = 3)
   (hZ0 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 0)
   (hGin : (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2) = ∅ ∨
     (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2) = {{a₁, a₂}}) : False := by
 obtain ⟨_, _, _, hG'_le_E2, hodd_le, hsumG, _, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {a₁, a₂, a₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 have h1H : a₁ ∈ H9 := by simp [H9]
 have h2H : a₂ ∈ H9 := by simp [H9]
 have h3H : a₃ ∈ H9 := by simp [H9]
 have hd1 := hH9_deg a₁ (hH9_eq.symm ▸ h1H); have hd2 := hH9_deg a₂ (hH9_eq.symm ▸ h2H); have hd3 := hH9_deg a₃ (hH9_eq.symm ▸ h3H)
 have hG'le18 : G'.card ≤ 18 := by have := pair_budget_le_five hL hmax; omega
 have hGin_le1 : G_in.card ≤ 1 := by rcases hGin with h | h <;> simp [G_in, G', h]
 have hdG6 : deg G' a₁ = 6 ∧ deg G' a₂ = 6 ∧ deg G' a₃ = 6 := by
   by_cases h18 : G'.card = 18
   · have hev : ∀ h ∈ H9, deg G' h % 2 = 0 := fun h _ => by
       by_contra hodd; have : 1 ≤ (univ.filter (fun v : Fin 13 => deg G' v % 2 = 1)).card := card_pos.mpr ⟨h, mem_filter.mpr ⟨mem_univ h, by omega⟩⟩; omega
     have := hev a₁ h1H; have := hev a₂ h2H; have := hev a₃ h3H; omega
   · omega
 have hdisj : Disjoint (N a₃ ∩ N a₁) (N a₃ ∩ N a₂) := by
   rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2
   rw [card_eq_zero] at hZ0; exact notMem_empty u (hZ0 ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1.2, h2.2⟩, h1.1⟩)
 have hdeg5N : ∀ h ∈ H9, ∀ u ∈ N h, deg (L3 L) u ≤ 5 := fun h _ u hu => by
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{h, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
   have := hdeg_bal u; omega
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
 obtain ⟨γ_in, hγ1, hγ2⟩ : ∃ γ_in, γ_in ∉ U3 L c3 a₁ ∧ γ_in ∉ U3 L c3 a₂ := by
   have hle6 : (U3 L c3 a₁ ∪ U3 L c3 a₂).card ≤ 6 := (card_union_le _ _).trans (Nat.add_le_add ((card_U3_eq hb6.1 _).le.trans hd1.2) ((card_U3_eq hb6.1 _).le.trans hd2.2))
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega : 0 < (univ \ (U3 L c3 a₁ ∪ U3 L c3 a₂)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 let cIn : Block → Fin 13 := fun _ => γ_in
 let F1 : Finset (Fin 13) := if G_in = ∅ then F13 L c3 a₁ else (F13 L c3 a₁).erase γ_in
 let F2 : Finset (Fin 13) := if G_in = ∅ then F13 L c3 a₂ else (F13 L c3 a₂).erase γ_in
 let F3 : Finset (Fin 13) := F13 L c3 a₃
 have hdin3 : deg G_in a₃ = 0 := by
   rcases hGin with h | h
   · rw [deg, inc, show G_in = ∅ from h, filter_empty, card_empty]
   · have : inc G_in a₃ = ∅ := by ext e; simp only [inc, show G_in = {{a₁, a₂}} from h, mem_filter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; simp [ha13.symm, ha23.symm]
     rw [deg, this, card_empty]
 have hN3c : (N a₃).card = 6 := by have := hN_card a₃ h3H; omega
 have hF3c : 10 ≤ F3.card := by dsimp only [F3]; rw [card_F13_eq hb6.1]; omega
 have hF1_ok : (N a₁).card ≤ F1.card ∧ 9 ≤ F1.card := by
   have hN1 := hN_card a₁ h1H
   rcases hGin with h | h
   · have h0 : deg G_in a₁ = 0 := by rw [deg, inc, show G_in = ∅ from h, filter_empty, card_empty]
     dsimp only [F1]; rw [if_pos h, card_F13_eq hb6.1]; omega
   · have h1 : deg G_in a₁ = 1 := by
       have : inc G_in a₁ = {{a₁, a₂}} := by ext e; simp only [inc, show G_in = {{a₁, a₂}} from h, mem_filter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; simp
       rw [deg, this, card_singleton]
     have hne : G_in ≠ ∅ := by rw [show G_in = {{a₁, a₂}} from h]; exact singleton_ne_empty _
     dsimp only [F1]; rw [if_neg hne, card_erase_of_mem (mem_F13.mpr hγ1), card_F13_eq hb6.1]; omega
 obtain ⟨f₁, hf1i, hf1m⟩ := hall_step1_pass hL hmax hb6 (N a₁) F1 (fun u hu => hdeg5N a₁ h1H u hu) hF1_ok.1 (Or.inl (by omega))
 have hstep2_reg : (10 ≤ F2.card ∧ (N a₂).card ≤ F2.card) ∨ (9 ≤ F2.card ∧ (N a₂).card ≤ 6 ∧ (N a₂ ∩ N a₁).card ≤ 4) := by
   have hN2 := hN_card a₂ h2H
   rcases hGin with h | h
   · have h0 : deg G_in a₂ = 0 := by rw [deg, inc, show G_in = ∅ from h, filter_empty, card_empty]
     dsimp only [F2]; rw [if_pos h, card_F13_eq hb6.1]; exact Or.inl ⟨by omega, by omega⟩
   · have h1 : deg G_in a₂ = 1 := by
       have : inc G_in a₂ = {{a₁, a₂}} := by ext e; simp only [inc, show G_in = {{a₁, a₂}} from h, mem_filter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; simp
       rw [deg, this, card_singleton]
     have hne : G_in ≠ ∅ := by rw [show G_in = {{a₁, a₂}} from h]; exact singleton_ne_empty _
     have hD3 := h9_3_D_empty_perm a₃ a₁ a₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := (hdegU_le3 u hu).2; omega) (fun u hu => hno_deg1 a₃ h3H (by omega) u hu)
     have hvenn := three_set_venn (N a₁) (N a₂) (N a₃); rw [← hZ_eq, hZ0] at hvenn
     have hN1 := hN_card a₁ h1H
     have h1' : deg G_in a₁ = 1 := by
       have : inc G_in a₁ = {{a₁, a₂}} := by ext e; simp only [inc, show G_in = {{a₁, a₂}} from h, mem_filter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; simp
       rw [deg, this, card_singleton]
     dsimp only [F2]; rw [if_neg hne, card_erase_of_mem (mem_F13.mpr hγ2), card_F13_eq hb6.1]
     exact Or.inr ⟨by omega, by omega, by rw [inter_comm]; omega⟩
 obtain ⟨f₂, hf2i, hf2m⟩ := hall_step2_pass hL hmax hb6 (N a₂) (N a₁) F2 f₁ hf1i (fun u hu => hdeg5N a₂ h2H u hu)
   (by rcases hstep2_reg with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
 have h12d : ∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u := fun u hu => by rw [mem_inter] at hu; have h := (hf2m u hu.2).2; rw [if_pos hu.1, mem_insert, not_or] at h; exact (Ne.symm h.1)
 let Blk3 := fun u => U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅)
 obtain ⟨f₃, hf3i, hf3m⟩ := hall_color_star (N a₃) F3 Blk3 (by
   intro T hTN hTne
   have hT6 : T.card ≤ 6 := (card_le_card hTN).trans_eq hN3c
   have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d hTne F3 (fun u hu => by
     have hnb : u ∉ N a₁ ∩ N a₂ := fun hm => disjoint_left.mp hdisj (mem_inter.mpr ⟨hTN hu, (mem_inter.mp hm).1⟩) (mem_inter.mpr ⟨hTN hu, (mem_inter.mp hm).2⟩)
     rw [if_neg hnb]; exact hdeg5N a₃ h3H u (hTN hu))
   have hdisjT : Disjoint (T ∩ N a₁) (T ∩ N a₂) := by rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2; exact disjoint_left.mp hdisj (mem_inter.mpr ⟨hTN h1.1, h1.2⟩) (mem_inter.mpr ⟨hTN h1.1, h2.2⟩)
   have hsumT : (T ∩ N a₁).card + (T ∩ N a₂).card ≤ T.card := by rw [← card_union_of_disjoint hdisjT]; exact card_le_card (union_subset inter_subset_left inter_subset_left)
   have h1 := hbl.1; have h2 := hbl.2.2.1; have h4 := hbl.2.2.2.2.1; have h5 := hbl.2.2.2.2.2.1; have h6 := hbl.2.2.2.2.2.2
   dsimp only [Blk3] at h1 h2 h4 h5 h6 ⊢
   by_cases ht6 : T.card = 6; · have := h6 ht6; omega
   · by_cases ht5 : T.card = 5; · have := h5 ht5; omega
     · by_cases ht4 : T.card = 4; · have := h4 ht4; omega
       · omega)
 refine contradict_of_3stars hL hS'L hnot ha12 ha13 ha23 hG'_hit hb6.1 (cIn := cIn) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃)
   (fun a ha b hb hne _ => by change a ∈ G_in at ha; change b ∈ G_in at hb; rcases hGin with h | h; rw [show G_in = ∅ from h] at ha; exact (notMem_empty a ha).elim; rw [show G_in = {{a₁, a₂}} from h, mem_singleton] at ha hb; exact (hne (ha.trans hb.symm)).elim)
   (fun e he v hv => by change e ∈ G_in at he; rcases hGin with h | h; rw [show G_in = ∅ from h] at he; exact (notMem_empty e he).elim; rw [show G_in = {{a₁, a₂}} from h, mem_singleton] at he; rw [he, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
   hf1i hf2i hf3i
   (fun u hu => by have hm := hf1m u hu; rcases hGin with h | h
                   · dsimp only [F1] at hm; rw [if_pos h, mem_F13] at hm; exact ⟨hm.1, hm.2, fun e he _ => (notMem_empty e (h ▸ he)).elim⟩
                   · have hne : G_in ≠ ∅ := by rw [show G_in = {{a₁, a₂}} from h]; exact singleton_ne_empty _
                     dsimp only [F1] at hm; rw [if_neg hne, mem_erase, mem_F13] at hm; exact ⟨hm.1.2, hm.2, fun _ _ _ => hm.1.1⟩)
   (fun u hu => by have hm := hf2m u hu; rcases hGin with h | h
                   · dsimp only [F2] at hm; rw [if_pos h, mem_F13] at hm; exact ⟨hm.1, fun hU => hm.2 (by split_ifs; exact mem_insert_of_mem hU; exact hU), fun e he _ => (notMem_empty e (h ▸ he)).elim⟩
                   · have hne : G_in ≠ ∅ := by rw [show G_in = {{a₁, a₂}} from h]; exact singleton_ne_empty _
                     dsimp only [F2] at hm; rw [if_neg hne, mem_erase, mem_F13] at hm; exact ⟨hm.1.2, fun hU => hm.2 (by split_ifs; exact mem_insert_of_mem hU; exact hU), fun _ _ _ => hm.1.1⟩)
   (fun u hu => by have hm := hf3m u hu; dsimp only [F3] at hm; rw [mem_F13] at hm
                   refine ⟨hm.1, fun hU => hm.2 (mem_union_left _ (mem_union_left _ hU)), fun e he h3e => ?_⟩
                   change e ∈ G_in at he; rcases hGin with h | h; exact (notMem_empty e (h ▸ he)).elim
                   rw [show G_in = {{a₁, a₂}} from h, mem_singleton] at he; rw [he, mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact (ha13 h'.symm).elim; exact (ha23 h'.symm).elim])
   h12d
   (fun u hu => by rw [mem_inter] at hu; intro heq; exact (hf3m u hu.2).2 (mem_union_left _ (mem_union_right _ (by rw [if_pos hu.1, mem_singleton]; exact heq.symm))))
   (fun u hu => by rw [mem_inter] at hu; intro heq; exact (hf3m u hu.2).2 (mem_union_right _ (by rw [if_pos hu.1, mem_singleton]; exact heq.symm)))
lemma case_H9_3_a0_3B {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   (hdeg_bal : ∀ v : Fin 13, 2 * deg (L3 L) v + deg (S'.filter (fun b => b.card = 2)) v ≤ 12)
   {a₁ a₂ a₃ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   {c3 cIn : Block → Fin 13} (hb6 : IsBounded6 L c3) :
   let G' := S'.filter (fun b => b.card = 2)
   let H9 : Block := {a₁, a₂, a₃}
   let U : Block := univ \ H9
   let G_in := G'.filter (fun e => (e ∩ H9).card = 2)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   let F1 := F13 L c3 a₁ \ (inc G_in a₁).image cIn
   let F2 := F13 L c3 a₂ \ (inc G_in a₂).image cIn
   let F3 := F13 L c3 a₃ \ (inc G_in a₃).image cIn
   IsProper G_in 13 cIn →
   (∀ e ∈ G_in, ∀ v ∈ e, cIn e ∉ U3 L c3 v) →
   Disjoint (N a₃ ∩ N a₁) (N a₃ ∩ N a₂) →
   (N a₃).card = 5 → 9 ≤ F3.card →
   (N a₁ ∩ N a₃).Nonempty →
   8 ≤ F1.card → (N a₁).card ≤ F1.card → (9 ≤ F1.card ∨ (N a₁).card ≤ 6) →
   ((10 ≤ F2.card ∧ (N a₂).card ≤ F2.card) ∨ (9 ≤ F2.card ∧ (N a₂).card ≤ 6 ∧ (N a₂ ∩ N a₁).card ≤ 4)) → False := by
 intro G' H9 U G_in N F1 F2 F3 hcIn_p hcIn_o hdisj hN3c hF3c h13ne hF1_8 hN1F hF1_er hF2_reg
 have hdeg5N : ∀ h ∈ H9, ∀ u ∈ N h, deg (L3 L) u ≤ 5 := fun h _ u hu => by
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{h, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
   have := hdeg_bal u; dsimp only [G'] at hpos; omega
 have h1H : a₁ ∈ H9 := by simp [H9]
 have h2H : a₂ ∈ H9 := by simp [H9]
 have h3H : a₃ ∈ H9 := by simp [H9]
 set X := N a₃
 obtain ⟨v₁, hv1⟩ := h13ne; rw [mem_inter] at hv1
 have hv1_n2 : v₁ ∉ N a₂ := fun h2 => disjoint_left.mp hdisj (mem_inter.mpr ⟨hv1.2, hv1.1⟩) (mem_inter.mpr ⟨hv1.2, h2⟩)
 have hFv1 : 8 ≤ (F13 L c3 v₁).card := by rw [card_F13_eq hb6.1]; have := hdeg5N a₁ h1H v₁ hv1.1; omega
 set B3 := (univ : Finset (Fin 13)).filter (fun γ => 3 ≤ (X.filter (fun u => γ ∈ U3 L c3 u)).card)
 have hfin : ∀ (f₁ f₂ : Fin 13 → Fin 13), Set.InjOn f₁ (N a₁ : Set (Fin 13)) → Set.InjOn f₂ (N a₂ : Set (Fin 13)) →
     (∀ u ∈ N a₁, f₁ u ∈ F1 ∧ f₁ u ∉ U3 L c3 u) → (∀ u ∈ N a₂, f₂ u ∈ F2 ∧ f₂ u ∉ U3 L c3 u) →
     (∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u) →
     ((F3.filter (fun γ => ∀ u ∈ X, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))).card ≤ 4) → False := by
   intro f₁ f₂ hf1i hf2i hf1m hf2m h12d hK5
   let Blk3 := fun u => U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅)
   obtain ⟨f₃, hf3i, hf3m⟩ := hall_color_star X F3 Blk3 (by
     intro T hTX hTne
     have hT5 : T.card ≤ 5 := (card_le_card hTX).trans_eq hN3c
     by_cases h5 : T.card = 5
     · rw [eq_of_subset_of_card_le hTX (by omega)]; dsimp only [Blk3]; omega
     · have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d hTne F3 (fun u hu => by
         have hnb : u ∉ N a₁ ∩ N a₂ := fun hm => disjoint_left.mp hdisj (mem_inter.mpr ⟨hTX hu, (mem_inter.mp hm).1⟩) (mem_inter.mpr ⟨hTX hu, (mem_inter.mp hm).2⟩)
         rw [if_neg hnb]; exact hdeg5N a₃ h3H u (hTX hu))
       have hdisjT : Disjoint (T ∩ N a₁) (T ∩ N a₂) := by rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2; exact disjoint_left.mp hdisj (mem_inter.mpr ⟨hTX h1.1, h1.2⟩) (mem_inter.mpr ⟨hTX h1.1, h2.2⟩)
       have hsumT : (T ∩ N a₁).card + (T ∩ N a₂).card ≤ T.card := by rw [← card_union_of_disjoint hdisjT]; exact card_le_card (union_subset inter_subset_left inter_subset_left)
       have h1 := hbl.1; have h2 := hbl.2.2.1; have h4 := hbl.2.2.2.2.1; dsimp only [Blk3] at h1 h2 h4 ⊢
       by_cases ht4 : T.card = 4; · have := h4 ht4; omega
       · omega)
   refine contradict_of_3stars hL hS'L hnot ha12 ha13 ha23 hG'_hit hb6.1 (cIn := cIn) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃)
     hcIn_p hcIn_o hf1i hf2i hf3i
     (fun u hu => by have h := hf1m u hu; dsimp only [F1] at h; rw [mem_sdiff] at h; exact ⟨mem_F13.mp h.1.1, h.2, fun e he h1e heq => h.1.2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, h1e⟩, heq.symm⟩)⟩)
     (fun u hu => by have h := hf2m u hu; dsimp only [F2] at h; rw [mem_sdiff] at h; exact ⟨mem_F13.mp h.1.1, h.2, fun e he h2e heq => h.1.2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, h2e⟩, heq.symm⟩)⟩)
     (fun u hu => by have h := hf3m u hu; dsimp only [F3] at h; rw [mem_sdiff] at h; exact ⟨mem_F13.mp h.1.1, fun hU => h.2 (mem_union_left _ (mem_union_left _ hU)), fun e he h3e heq => h.1.2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, h3e⟩, heq.symm⟩)⟩)
     h12d
     (fun u hu => by rw [mem_inter] at hu; intro heq; exact (hf3m u hu.2).2 (mem_union_left _ (mem_union_right _ (by rw [if_pos hu.1, mem_singleton]; exact heq.symm))))
     (fun u hu => by rw [mem_inter] at hu; intro heq; exact (hf3m u hu.2).2 (mem_union_right _ (by rw [if_pos hu.1, mem_singleton]; exact heq.symm)))
 by_cases hsafe : ((F1 ∩ F13 L c3 v₁) \ B3).Nonempty
 · obtain ⟨γs, hγs⟩ := hsafe; rw [mem_sdiff, mem_inter] at hγs
   obtain ⟨f₁', hf1'i, hf1'm⟩ := hall_step1_pass hL hmax hb6 ((N a₁).erase v₁) (F1.erase γs)
     (fun u hu => hdeg5N a₁ h1H u (mem_of_mem_erase hu))
     (by rw [card_erase_of_mem hv1.1, card_erase_of_mem hγs.1.1]; omega)
     (by rw [card_erase_of_mem hv1.1, card_erase_of_mem hγs.1.1]; rcases hF1_er with h9 | h6; exact Or.inl (by omega); exact Or.inr ⟨by omega, by omega⟩)
   let f₁ : Fin 13 → Fin 13 := fun u => if u = v₁ then γs else f₁' u
   have hf1i : Set.InjOn f₁ (N a₁ : Set (Fin 13)) :=
     (injOn_insert_ite hf1'i fun u hu heq => (mem_erase.mp (hf1'm u hu).1).1 heq.symm).mono fun u hu => by
       by_cases h : u = v₁; exact mem_coe.mpr (h ▸ mem_insert_self _ _); exact mem_coe.mpr (mem_insert_of_mem (mem_erase.mpr ⟨h, mem_coe.mp hu⟩))
   have hf1m : ∀ u ∈ N a₁, f₁ u ∈ F1 ∧ f₁ u ∉ U3 L c3 u := fun u hu => by
     dsimp only [f₁]; by_cases h : u = v₁; rw [if_pos h, h]; exact ⟨hγs.1.1, mem_F13.mp hγs.1.2⟩
     rw [if_neg h]; have hm := hf1'm u (mem_erase.mpr ⟨h, hu⟩); exact ⟨mem_of_mem_erase hm.1, hm.2⟩
   obtain ⟨f₂, hf2i, hf2m⟩ := hall_step2_pass hL hmax hb6 (N a₂) (N a₁) F2 f₁ hf1i (fun u hu => hdeg5N a₂ h2H u hu)
     (by rcases hF2_reg with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
   have h12d : ∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u := fun u hu => by rw [mem_inter] at hu; have h := (hf2m u hu.2).2; rw [if_pos hu.1, mem_insert, not_or] at h; exact (Ne.symm h.1)
   apply hfin f₁ f₂ hf1i hf2i hf1m (fun u hu => ⟨(hf2m u hu).1, fun hU => (hf2m u hu).2 (by split_ifs; exact mem_insert_of_mem hU; exact hU)⟩) h12d
   have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d (card_pos.mp (by omega : 0 < X.card)) F3 (fun u hu => by
     have hnb : u ∉ N a₁ ∩ N a₂ := fun hm => disjoint_left.mp hdisj (mem_inter.mpr ⟨hu, (mem_inter.mp hm).1⟩) (mem_inter.mpr ⟨hu, (mem_inter.mp hm).2⟩)
     rw [if_neg hnb]; exact hdeg5N a₃ h3H u hu)
   set K5 := F3.filter (fun γ => ∀ u ∈ X, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   have hγs_nK : γs ∉ K5 := fun hK => hγs.2 (mem_filter.mpr ⟨mem_univ γs, by have := hbl.2.1 γs hK; omega⟩)
   have hsumX : (X ∩ N a₁).card + (X ∩ N a₂).card ≤ 5 := by rw [← card_union_of_disjoint hdisj]; exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq hN3c
   have hsum4 : ∑ γ ∈ K5, (((X ∩ N a₁).filter (fun u => f₁ u = γ)).card + ((X ∩ N a₂).filter (fun u => f₂ u = γ)).card) ≤ 4 := by
     have hs1 : ∑ γ ∈ K5, ((X ∩ N a₁).filter (fun u => f₁ u = γ)).card ≤ (X ∩ N a₁).card - 1 := by
       have hle := sum_le_sum_of_subset_of_nonneg (f := fun γ => ((X ∩ N a₁).filter (fun u => f₁ u = γ)).card) (show K5 ⊆ univ.erase γs from fun γ hγ => mem_erase.mpr ⟨fun h => hγs_nK (h ▸ hγ), mem_univ γ⟩) (fun _ _ _ => Nat.zero_le _)
       have htot := (card_eq_sum_card_fiberwise (f := f₁) (s := X ∩ N a₁) (t := univ) fun _ _ => mem_univ _).symm
       rw [← add_sum_erase univ _ (mem_univ γs)] at htot
       have hpos : 1 ≤ ((X ∩ N a₁).filter (fun u => f₁ u = γs)).card := card_pos.mpr ⟨v₁, mem_filter.mpr ⟨mem_inter.mpr ⟨hv1.2, hv1.1⟩, by simp [f₁]⟩⟩
       omega
     have hs2 : ∑ γ ∈ K5, ((X ∩ N a₂).filter (fun u => f₂ u = γ)).card ≤ (X ∩ N a₂).card :=
       (sum_le_sum_of_subset_of_nonneg (subset_univ K5) (fun _ _ _ => Nat.zero_le _)).trans_eq (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
     have hv1_pos : 1 ≤ (X ∩ N a₁).card := card_pos.mpr ⟨v₁, mem_inter.mpr ⟨hv1.2, hv1.1⟩⟩
     rw [sum_add_distrib]; omega
   have h7 := hbl.2.2.2.2.2.1 hN3c; dsimp only at h7; dsimp only [K5] at hsum4 ⊢; omega
 ·
   have hB3v_3 : 3 ≤ (B3 ∩ F13 L c3 v₁).card := by
     have hsub : F1 ∩ F13 L c3 v₁ ⊆ B3 ∩ F13 L c3 v₁ := fun γ hγ => mem_inter.mpr ⟨by by_contra hn; exact hsafe ⟨γ, mem_sdiff.mpr ⟨hγ, hn⟩⟩, (mem_inter.mp hγ).2⟩
     have hci := card_union_add_card_inter F1 (F13 L c3 v₁); have h13' : (F1 ∪ F13 L c3 v₁).card ≤ 13 := (card_le_univ _).trans_eq (Fintype.card_fin 13)
     exact (by omega : 3 ≤ (F1 ∩ F13 L c3 v₁).card).trans (card_le_card hsub)
   obtain ⟨f₁, hf1i, hf1m⟩ := hall_step1_pass hL hmax hb6 (N a₁) F1 (fun u hu => hdeg5N a₁ h1H u hu) hN1F (Or.inl hF1_8)
   obtain ⟨f₂, hf2i, hf2m⟩ := hall_step2_pass hL hmax hb6 (N a₂) (N a₁) F2 f₁ hf1i (fun u hu => hdeg5N a₂ h2H u hu)
     (by rcases hF2_reg with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
   have h12d : ∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u := fun u hu => by rw [mem_inter] at hu; have h := (hf2m u hu.2).2; rw [if_pos hu.1, mem_insert, not_or] at h; exact (Ne.symm h.1)
   apply hfin f₁ f₂ hf1i hf2i hf1m (fun u hu => ⟨(hf2m u hu).1, fun hU => (hf2m u hu).2 (by split_ifs; exact mem_insert_of_mem hU; exact hU)⟩) h12d
   by_contra hge5; push Not at hge5
   set K5 := F3.filter (fun γ => ∀ u ∈ X, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   let p_of := fun γ => ((X ∩ N a₁).filter (fun u => f₁ u = γ)).card + ((X ∩ N a₂).filter (fun u => f₂ u = γ)).card
   have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d (card_pos.mp (by omega : 0 < X.card)) F3 (fun u hu => by
     have hnb : u ∉ N a₁ ∩ N a₂ := fun hm => disjoint_left.mp hdisj (mem_inter.mpr ⟨hu, (mem_inter.mp hm).1⟩) (mem_inter.mpr ⟨hu, (mem_inter.mp hm).2⟩)
     rw [if_neg hnb]; exact hdeg5N a₃ h3H u hu)
   have hsumX : (X ∩ N a₁).card + (X ∩ N a₂).card ≤ 5 := by rw [← card_union_of_disjoint hdisj]; exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq hN3c
   have hsp5 : ∑ γ ∈ K5, p_of γ ≤ 5 := hbl.2.2.1.trans hsumX
   have hK_cost : 20 ≤ ∑ γ ∈ K5, pair2Cost (X.filter (fun u => γ ∈ U3 L c3 u)).card := by
     have hlin : 7 * K5.card ≤ ∑ γ ∈ K5, (pair2Cost (5 - p_of γ) + 3 * p_of γ) := by
       calc 7 * K5.card = ∑ _γ ∈ K5, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
         _ ≤ ∑ γ ∈ K5, (pair2Cost (5 - p_of γ) + 3 * p_of γ) := sum_le_sum fun γ hγ => by have hp2 : p_of γ ≤ 2 := (hbl.2.1 γ hγ).1; interval_cases p_of γ <;> decide
     have hmono : ∑ γ ∈ K5, pair2Cost (5 - p_of γ) ≤ ∑ γ ∈ K5, pair2Cost (X.filter (fun u => γ ∈ U3 L c3 u)).card :=
       sum_le_sum fun γ hγ => pair2Cost_mono (hN3c ▸ (hbl.2.1 γ hγ).2)
     rw [sum_add_distrib, ← mul_sum] at hlin; omega
   have hKv1_le1 : (K5 ∩ F13 L c3 v₁).card ≤ 1 := by
     have hsub : K5 ∩ F13 L c3 v₁ ⊆ {f₁ v₁} := fun γ hγ => by
       rw [mem_inter] at hγ; have hblk := (mem_filter.mp hγ.1).2 v₁ hv1.2
       simp only [hv1.1, hv1_n2, ↓reduceIte, mem_union, mem_singleton, notMem_empty, or_false] at hblk
       exact mem_singleton.mpr (hblk.resolve_left (mem_F13.mp hγ.2))
     exact (card_le_card hsub).trans_eq (card_singleton _)
   have hpos_ex : 0 < ((B3 ∩ F13 L c3 v₁) \ K5).card := by
     rw [card_sdiff]
     have hle : (K5 ∩ (B3 ∩ F13 L c3 v₁)).card ≤ (K5 ∩ F13 L c3 v₁).card := card_le_card (inter_subset_inter Subset.rfl inter_subset_right)
     omega
   obtain ⟨γ₀, hγ0⟩ := card_pos.mp hpos_ex; rw [mem_sdiff, mem_inter] at hγ0
   have hγ0_cost : 2 ≤ pair2Cost (X.filter (fun u => γ₀ ∈ U3 L c3 u)).card :=
     (show 2 = pair2Cost 3 from rfl).trans_le (pair2Cost_mono (mem_filter.mp hγ0.1.1).2)
   have hpb := (bounded6_pair2Cost_bound hL hmax hb6 X).2; rw [hN3c] at hpb
   have h22 : 22 ≤ ∑ γ ∈ insert γ₀ K5, pair2Cost (X.filter (fun u => γ ∈ U3 L c3 u)).card := by rw [sum_insert hγ0.2]; omega
   have hle20 := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert γ₀ K5)) (fun _ _ _ => Nat.zero_le _)).trans hpb
   omega
private lemma a0_3C_step12 {L : Space} {c3 : Block → Fin 13}
   (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c3)
   {N1 N2 N3 : Block}
   (hN2c : N2.card = 4) (hS12_le3 : (N1 ∩ N2).card ≤ 3) (hdisj12 : Disjoint (N1 ∩ N2) (N1 ∩ N3))
   (hdeg2 : ∀ u ∈ N2, deg (L3 L) u ≤ 5)
   (F1 F2 : Finset (Fin 13)) (P : Block) (fp : Fin 13 → Fin 13)
   (hPsub : P ⊆ N1 ∩ N3) (hfpi : Set.InjOn fp (P : Set (Fin 13)))
   (hfpm : ∀ u ∈ P, fp u ∈ F1 ∧ fp u ∉ U3 L c3 u) (hF2_8 : 8 ≤ F2.card)
   (hf1' : ∃ f₁' : Fin 13 → Fin 13, Set.InjOn f₁' ((N1 \ P : Block) : Set (Fin 13)) ∧
     (∀ u ∈ N1 \ P, f₁' u ∈ F1 \ P.image fp ∧ f₁' u ∉ U3 L c3 u) ∧
     ((N1 ∩ N2).card = 3 → ∃ u₁ ∈ N1 ∩ N2, ∀ u₂ u₃ : Fin 13,
       (N1 ∩ N2).erase u₁ = {u₂, u₃} →
       ∀ γ₀ : Fin 13, ((U3 L c3 u₂ ∩ U3 L c3 u₃) \ U3 L c3 u₁) = {γ₀} → f₁' u₁ ≠ γ₀)) :
   ∃ f₁ f₂ : Fin 13 → Fin 13, Set.InjOn f₁ (N1 : Set (Fin 13)) ∧ Set.InjOn f₂ (N2 : Set (Fin 13)) ∧
     (∀ u ∈ N1, f₁ u ∈ F1 ∧ f₁ u ∉ U3 L c3 u) ∧ (∀ u ∈ N2, f₂ u ∈ F2 ∧ f₂ u ∉ U3 L c3 u) ∧
     (∀ u ∈ N1 ∩ N2, f₁ u ≠ f₂ u) ∧ (∀ u ∈ P, f₁ u = fp u) := by
 obtain ⟨f₁', hf1'i, hf1'm, hforb⟩ := hf1'
 let f₁ : Fin 13 → Fin 13 := fun u => if u ∈ P then fp u else f₁' u
 have hf1i : Set.InjOn f₁ (N1 : Set (Fin 13)) := fun x hx y hy heq => by
   dsimp only [f₁] at heq; by_cases hxp : x ∈ P <;> by_cases hyp : y ∈ P
   · rw [if_pos hxp, if_pos hyp] at heq; exact hfpi hxp hyp heq
   · rw [if_pos hxp, if_neg hyp] at heq; exact ((mem_sdiff.mp (hf1'm y (mem_sdiff.mpr ⟨hy, hyp⟩)).1).2 (mem_image.mpr ⟨x, hxp, heq⟩)).elim
   · rw [if_neg hxp, if_pos hyp] at heq; exact ((mem_sdiff.mp (hf1'm x (mem_sdiff.mpr ⟨hx, hxp⟩)).1).2 (mem_image.mpr ⟨y, hyp, heq.symm⟩)).elim
   · rw [if_neg hxp, if_neg hyp] at heq; exact hf1'i (mem_sdiff.mpr ⟨hx, hxp⟩) (mem_sdiff.mpr ⟨hy, hyp⟩) heq
 have hf1m : ∀ u ∈ N1, f₁ u ∈ F1 ∧ f₁ u ∉ U3 L c3 u := fun u hu => by
   dsimp only [f₁]; by_cases hup : u ∈ P; rw [if_pos hup]; exact hfpm u hup
   rw [if_neg hup]; have hm := hf1'm u (mem_sdiff.mpr ⟨hu, hup⟩); exact ⟨(mem_sdiff.mp hm.1).1, hm.2⟩
 let Blk2 := fun u => if u ∈ N1 then insert (f₁ u) (U3 L c3 u) else U3 L c3 u
 obtain ⟨f₂, hf2i, hf2m⟩ := hall_color_star N2 F2 Blk2 (by
   intro T hTN hTne
   have hT4 : T.card ≤ 4 := (card_le_card hTN).trans_eq hN2c
   have hb := blockers_1prev_le hL hmax hb6 hf1i hTne (fun u hu => hdeg2 u (hTN hu))
   have hle : (F2.filter (fun γ => ∀ u ∈ T, γ ∈ Blk2 u)).card ≤ ((univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ T, γ ∈ Blk2 u)).card :=
     card_le_card (filter_subset_filter _ (subset_univ F2))
   have hTM_le : (T ∩ N1).card ≤ (N1 ∩ N2).card := by rw [inter_comm N1 N2]; exact card_le_card (inter_subset_inter hTN Subset.rfl)
   by_cases ht3 : T.card = 3
   · by_cases htm2 : (T ∩ N1).card ≤ 2
     · have := (hb.2.1 ht3).1; dsimp only [Blk2] at this hle ⊢; omega
     · have hS3 : (N1 ∩ N2).card = 3 := by
         have : (T ∩ N1).card ≤ 3 := (card_le_card inter_subset_left).trans_eq ht3; omega
       have hTeq : T = N1 ∩ N2 := eq_of_subset_of_card_le (fun u hu => mem_inter.mpr ⟨by
         have hsub : T ∩ N1 = T := eq_of_subset_of_card_le inter_subset_left (by omega)
         exact (mem_inter.mp (hsub.symm ▸ hu)).2, hTN hu⟩) (by omega)
       obtain ⟨u₁, hu1S, hforb_u1⟩ := hforb hS3
       obtain ⟨u₂, u₃, hu23, hSerase⟩ := card_eq_two.mp (by rw [card_erase_of_mem hu1S, hS3])
       have hu2_er : u₂ ∈ (N1 ∩ N2).erase u₁ := hSerase.symm ▸ mem_insert_self u₂ {u₃}
       have hu3_er : u₃ ∈ (N1 ∩ N2).erase u₁ := hSerase.symm ▸ mem_insert_of_mem (mem_singleton_self u₃)
       have hu12 : u₁ ≠ u₂ := (ne_of_mem_erase hu2_er).symm
       have hu13 : u₁ ≠ u₃ := (ne_of_mem_erase hu3_er).symm
       have hu_in_T : u₁ ∈ T ∧ u₂ ∈ T ∧ u₃ ∈ T := ⟨hTeq.symm ▸ hu1S, hTeq.symm ▸ mem_of_mem_erase hu2_er, hTeq.symm ▸ mem_of_mem_erase hu3_er⟩
       by_contra hbad
       set K := F2.filter (fun γ => ∀ u ∈ T, γ ∈ Blk2 u)
       have hK6 : 6 ≤ K.card := by omega
       set K0 := K.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u)
       set K1 := K \ K0
       have hK0_3 : K0.card ≤ 3 := (card_le_card (show K0 ⊆ univ.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u) from fun γ hγ => mem_filter.mpr ⟨mem_univ γ, (mem_filter.mp hγ).2⟩)).trans
         ((blockers_0prev_le hL hmax hb6 hTne fun u hu => hdeg2 u (hTN hu)).2.1 (Or.inl ht3))
       have hK1_sub : K1 ⊆ T.image f₁ := fun γ hγ => by
         rw [mem_sdiff] at hγ; have hn : ¬ ∀ u ∈ T, γ ∈ U3 L c3 u := fun h => hγ.2 (mem_filter.mpr ⟨hγ.1, h⟩)
         push Not at hn; obtain ⟨u, huT, huU⟩ := hn
         have hb' := (mem_filter.mp hγ.1).2 u huT; dsimp only [Blk2] at hb'
         rw [if_pos (mem_inter.mp (hTeq ▸ huT)).1, mem_insert] at hb'
         exact mem_image.mpr ⟨u, huT, (hb'.resolve_right huU).symm⟩
       have hK1_3 : K1.card ≤ 3 := (card_le_card hK1_sub).trans (card_image_le.trans_eq ht3)
       have hKsplit : K0.card + K1.card = K.card := by dsimp only [K1]; rw [card_sdiff, inter_eq_left.mpr (filter_subset _ K)]; have := card_le_card (filter_subset (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u) K); dsimp only [K0]; omega
       have hK0_eq3 : K0.card = 3 := by omega
       have hK1_eq : K1 = T.image f₁ := eq_of_subset_of_card_le hK1_sub ((card_image_le.trans_eq ht3).trans (by omega))
       have hf_mem : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → f₁ u ∈ U3 L c3 v := fun u hu v hv huv => by
         have hfK : f₁ u ∈ K := (mem_sdiff.mp (hK1_eq.symm ▸ mem_image_of_mem f₁ hu)).1
         have hb' := (mem_filter.mp hfK).2 v hv; dsimp only [Blk2] at hb'
         rw [if_pos (mem_inter.mp (hTeq ▸ hv)).1, mem_insert] at hb'
         exact hb'.resolve_left fun heq => huv (hf1i (mem_inter.mp (hTeq ▸ hu)).1 (mem_inter.mp (hTeq ▸ hv)).1 heq)
       set D₁ := (U3 L c3 u₂ ∩ U3 L c3 u₃) \ U3 L c3 u₁
       set D₂ := (U3 L c3 u₁ ∩ U3 L c3 u₃) \ U3 L c3 u₂
       have hfu1_D1 : f₁ u₁ ∈ D₁ := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hf_mem u₁ hu_in_T.1 u₂ hu_in_T.2.1 hu12, hf_mem u₁ hu_in_T.1 u₃ hu_in_T.2.2 hu13⟩, (hf1m u₁ (mem_inter.mp (hTeq ▸ hu_in_T.1)).1).2⟩
       have hfu2_D2 : f₁ u₂ ∈ D₂ := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hf_mem u₂ hu_in_T.2.1 u₁ hu_in_T.1 hu12.symm, hf_mem u₂ hu_in_T.2.1 u₃ hu_in_T.2.2 hu23⟩, (hf1m u₂ (mem_inter.mp (hTeq ▸ hu_in_T.2.1)).1).2⟩
       have hD12_sub : D₁ ∪ D₂ ⊆ U3 L c3 u₃ \ K0 := union_subset
         (fun γ hγ => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hγ).1).2, fun h0 => (mem_sdiff.mp hγ).2 ((mem_filter.mp h0).2 u₁ hu_in_T.1)⟩)
         (fun γ hγ => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hγ).1).2, fun h0 => (mem_sdiff.mp hγ).2 ((mem_filter.mp h0).2 u₂ hu_in_T.2.1)⟩)
       have hD12_disj : Disjoint D₁ D₂ := by rw [disjoint_left]; intro γ h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp (mem_sdiff.mp h2).1).1
       have hK0_sub3 : K0 ⊆ U3 L c3 u₃ := fun γ hγ => (mem_filter.mp hγ).2 u₃ hu_in_T.2.2
       have hU3_5 : (U3 L c3 u₃).card ≤ 5 := (card_U3_eq hb6.1 u₃).le.trans (hdeg2 u₃ (hTN hu_in_T.2.2))
       have hD1_1 : D₁.card = 1 := by
         have h1 := card_le_card hD12_sub; rw [card_union_of_disjoint hD12_disj] at h1; have h2 : (U3 L c3 u₃ \ K0).card = (U3 L c3 u₃).card - K0.card := by rw [card_sdiff, inter_eq_left.mpr hK0_sub3]
         have := card_pos.mpr ⟨f₁ u₁, hfu1_D1⟩; have := card_pos.mpr ⟨f₁ u₂, hfu2_D2⟩; omega
       have hD1_eq : D₁ = {f₁ u₁} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hfu1_D1) (by rw [card_singleton]; omega) |>.symm
       have hu1_nP : u₁ ∉ P := fun hP => disjoint_left.mp hdisj12 hu1S (hPsub hP)
       have hne_forb := hforb_u1 u₂ u₃ hSerase (f₁ u₁) hD1_eq
       dsimp only [f₁] at hne_forb; rw [if_neg hu1_nP] at hne_forb; exact hne_forb rfl
   · have h1 := hb.1; have h4 := hb.2.2.1; dsimp only [Blk2] at h1 h4 hle ⊢
     have hTM3 : (T ∩ N1).card ≤ 3 := hTM_le.trans hS12_le3
     by_cases ht4 : T.card = 4; · have := (h4 ht4).2 hTM3; omega
     · omega)
 exact ⟨f₁, f₂, hf1i, hf2i, hf1m, fun u hu => ⟨(hf2m u hu).1, fun hU => (hf2m u hu).2 (by dsimp only [Blk2]; split_ifs; exact mem_insert_of_mem hU; exact hU)⟩,
   fun u hu => by rw [mem_inter] at hu; have h := (hf2m u hu.2).2; dsimp only [Blk2] at h; rw [if_pos hu.1, mem_insert, not_or] at h; exact (Ne.symm h.1),
   fun u hu => by dsimp only [f₁]; rw [if_pos hu]⟩
private lemma a0_3C_mk_f1' {L : Space} {c3 : Block → Fin 13}
   (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5) (hb6 : IsBounded6 L c3)
   {N1 N2 : Block} (hdeg1 : ∀ u ∈ N1, deg (L3 L) u ≤ 5)
   (F1' : Finset (Fin 13)) (R : Block) (hRsub : R ⊆ N1) (hS12R : N1 ∩ N2 ⊆ R)
   (hreg : (7 ≤ F1'.card ∧ R.card ≤ 4) ∨ (8 ≤ F1'.card ∧ R.card ≤ 5) ∨ (9 ≤ F1'.card ∧ R.card ≤ 6)) :
   ∃ f₁' : Fin 13 → Fin 13, Set.InjOn f₁' (R : Set (Fin 13)) ∧ (∀ u ∈ R, f₁' u ∈ F1' ∧ f₁' u ∉ U3 L c3 u) ∧
     ((N1 ∩ N2).card = 3 → ∃ u₁ ∈ N1 ∩ N2, ∀ u₂ u₃ : Fin 13,
       (N1 ∩ N2).erase u₁ = {u₂, u₃} →
       ∀ γ₀ : Fin 13, ((U3 L c3 u₂ ∩ U3 L c3 u₃) \ U3 L c3 u₁) = {γ₀} → f₁' u₁ ≠ γ₀) := by
 by_cases h3 : (N1 ∩ N2).card = 3
 · obtain ⟨u₁, hu1S⟩ := card_pos.mp (by omega : 0 < (N1 ∩ N2).card)
   obtain ⟨u₂, u₃, _, hSerase⟩ := card_eq_two.mp (by rw [card_erase_of_mem hu1S, h3])
   have hpair_inter : ∀ v w : Fin 13, (N1 ∩ N2).erase u₁ = {v, w} →
       U3 L c3 v ∩ U3 L c3 w = U3 L c3 u₂ ∩ U3 L c3 u₃ := fun v w hvw => by
     have hv : v = u₂ ∨ v = u₃ := by have := hSerase ▸ hvw.symm ▸ mem_insert_self v {w}; simpa using this
     have hw : w = u₂ ∨ w = u₃ := by have := hSerase ▸ hvw.symm ▸ mem_insert_of_mem (mem_singleton_self w); simpa using this
     have hne : v ≠ w := fun heq => by
       have hc : ({v, w} : Block).card = 2 := by rw [← hvw, card_erase_of_mem hu1S, h3]
       rw [heq, pair_eq_singleton, card_singleton] at hc; omega
     rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
     · exact (hne rfl).elim
     · rfl
     · exact inter_comm _ _
     · exact (hne rfl).elim
   by_cases hD1 : ((U3 L c3 u₂ ∩ U3 L c3 u₃) \ U3 L c3 u₁).card = 1
   · obtain ⟨γ₀, hγ0⟩ := card_eq_one.mp hD1
     obtain ⟨f, hfi, hfm⟩ := hall_step1_forbid1_pass hL hmax hb6 R F1' u₁ γ₀ (fun u hu => hdeg1 u (hRsub hu)) hreg
     refine ⟨f, hfi, fun u hu => ⟨(hfm u hu).1, fun hU => (hfm u hu).2 (by split_ifs; exact mem_insert_of_mem hU; exact hU)⟩,
       fun _ => ⟨u₁, hu1S, fun v w hvw γ' hD' => ?_⟩⟩
     rw [hpair_inter v w hvw, hγ0] at hD'
     have hγeq : γ' = γ₀ := (mem_singleton.mp (hD' ▸ mem_singleton_self γ₀)).symm
     have hm1 := (hfm u₁ (hS12R hu1S)).2; rw [if_pos rfl, mem_insert, not_or] at hm1
     exact hγeq ▸ hm1.1
   · obtain ⟨f, hfi, hfm⟩ := hall_step1_pass hL hmax hb6 R F1' (fun u hu => hdeg1 u (hRsub hu))
       (by rcases hreg with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega) (by rcases hreg with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, by omega⟩; exact Or.inl a; exact Or.inl (by omega))
     refine ⟨f, hfi, hfm, fun _ => ⟨u₁, hu1S, fun v w hvw γ' hD' => ?_⟩⟩
     rw [hpair_inter v w hvw] at hD'; exfalso; exact hD1 (by rw [hD', card_singleton])
 · obtain ⟨f, hfi, hfm⟩ := hall_step1_pass hL hmax hb6 R F1' (fun u hu => hdeg1 u (hRsub hu))
     (by rcases hreg with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega) (by rcases hreg with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, by omega⟩; exact Or.inl a; exact Or.inl (by omega))
   exact ⟨f, hfi, hfm, fun h => (h3 h).elim⟩
private lemma a0_3C_finish {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   {a₁ a₂ a₃ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   {c3 : Block → Fin 13} (hb6 : IsBounded6 L c3)
   (hGin_sub : ∀ e ∈ (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2),
     e = {a₁, a₂} ∨ e = {a₁, a₃} ∨ e = {a₂, a₃})
   (hU3_3 : (U3 L c3 a₃).card ≤ 3) :
   let G' := S'.filter (fun b => b.card = 2)
   let U : Block := univ \ ({a₁, a₂, a₃} : Block)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   (N a₃).card = 4 → Disjoint (N a₃ ∩ N a₁) (N a₃ ∩ N a₂) → (∀ u ∈ N a₃, deg (L3 L) u ≤ 5) →
   ∀ (c12 c13 c23 : Fin 13), c12 ≠ c13 → c12 ≠ c23 → c13 ≠ c23 →
     (c12 ∉ U3 L c3 a₁ ∧ c12 ∉ U3 L c3 a₂) → (c13 ∉ U3 L c3 a₁ ∧ c13 ∉ U3 L c3 a₃) → (c23 ∉ U3 L c3 a₂ ∧ c23 ∉ U3 L c3 a₃) →
     ∀ (f₁ f₂ : Fin 13 → Fin 13), Set.InjOn f₁ (N a₁ : Set (Fin 13)) → Set.InjOn f₂ (N a₂ : Set (Fin 13)) →
     (∀ u ∈ N a₁, f₁ u ∈ ((F13 L c3 a₁).erase c12).erase c13 ∧ f₁ u ∉ U3 L c3 u) →
     (∀ u ∈ N a₂, f₂ u ∈ ((F13 L c3 a₂).erase c12).erase c23 ∧ f₂ u ∉ U3 L c3 u) →
     (∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u) →
     (∀ T ⊆ N a₃, T.card = 3 → (((((F13 L c3 a₃).erase c13).erase c23)).filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))).card ≤ 5) →
     (((((F13 L c3 a₃).erase c13).erase c23)).filter (fun γ => ∀ u ∈ N a₃, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))).card ≤ 4 → False := by
 intro G' U N hN3c hdisj hdeg3 c12 c13 c23 h123a h123b h123c h12u h13u h23u f₁ f₂ hf1i hf2i hf1m hf2m h12d hT3_ok hT4_ok
 set G_in := G'.filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)
 set X := N a₃
 let F3 := ((F13 L c3 a₃).erase c13).erase c23
 let Blk3 := fun u => U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅)
 have hF3c : 8 ≤ F3.card := by dsimp only [F3]; rw [card_erase_of_mem (mem_erase.mpr ⟨h123c.symm, mem_F13.mpr h23u.2⟩), card_erase_of_mem (mem_F13.mpr h13u.2), card_F13_eq hb6.1]; have := card_U3_eq hb6.1 a₃; omega
 obtain ⟨f₃, hf3i, hf3m⟩ := hall_color_star X F3 Blk3 (by
   intro T hTX hTne
   have hT4 : T.card ≤ 4 := (card_le_card hTX).trans_eq hN3c
   by_cases ht4 : T.card = 4
   · rw [eq_of_subset_of_card_le hTX (by omega)]; have := hT4_ok; change (F3.filter (fun γ => ∀ u ∈ X, γ ∈ Blk3 u)).card ≤ 4 at this; omega
   · by_cases ht3 : T.card = 3
     · have := hT3_ok T hTX ht3; change (F3.filter (fun γ => ∀ u ∈ T, γ ∈ Blk3 u)).card ≤ 5 at this; omega
     · have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d hTne F3 (fun u hu => by
         have hnb : u ∉ N a₁ ∩ N a₂ := fun hm => disjoint_left.mp hdisj (mem_inter.mpr ⟨hTX hu, (mem_inter.mp hm).1⟩) (mem_inter.mpr ⟨hTX hu, (mem_inter.mp hm).2⟩)
         rw [if_neg hnb]; exact hdeg3 u (hTX hu))
       have h1 := hbl.1; dsimp only [Blk3] at h1 ⊢; omega)
 have hcIn_all := mk_cIn_of_three ha12 ha13 ha23 hGin_sub h123a h123b h123c h12u h13u h23u
 let cIn : Block → Fin 13 := fun e => if e = {a₁, a₂} then c12 else if e = {a₁, a₃} then c13 else c23
 refine contradict_of_3stars hL hS'L hnot ha12 ha13 ha23 hG'_hit hb6.1 (cIn := cIn) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃)
   hcIn_all.1 hcIn_all.2.1 hf1i hf2i hf3i
   (fun u hu => by have hm := hf1m u hu; rw [mem_erase, mem_erase, mem_F13] at hm
                   refine ⟨hm.1.2.2, hm.2, fun e he h1e => ?_⟩
                   change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; rw [show cIn e = c12 from h]; exact hm.1.2.1; rw [show cIn e = c13 from h]; exact hm.1.1; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h'])
   (fun u hu => by have hm := hf2m u hu; rw [mem_erase, mem_erase, mem_F13] at hm
                   refine ⟨hm.1.2.2, hm.2, fun e he h2e => ?_⟩
                   change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; rw [show cIn e = c12 from h]; exact hm.1.2.1; exfalso; rw [mem_insert, mem_singleton] at h2e; rcases h2e with h' | h' <;> [exact ha12 h'.symm; exact ha23 h']; rw [show cIn e = c23 from h]; exact hm.1.1)
   (fun u hu => by have hm := hf3m u hu; dsimp only [F3] at hm; rw [mem_erase, mem_erase, mem_F13] at hm
                   refine ⟨hm.1.2.2, fun hU => hm.2 (mem_union_left _ (mem_union_left _ hU)), fun e he h3e => ?_⟩
                   change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; rw [show cIn e = c13 from h]; exact hm.1.2.1; rw [show cIn e = c23 from h]; exact hm.1.1)
   h12d
   (fun u hu => by rw [mem_inter] at hu; intro heq; exact (hf3m u hu.2).2 (mem_union_left _ (mem_union_right _ (by rw [if_pos hu.1, mem_singleton]; exact heq.symm))))
   (fun u hu => by rw [mem_inter] at hu; intro heq; exact (hf3m u hu.2).2 (mem_union_right _ (by rw [if_pos hu.1, mem_singleton]; exact heq.symm)))
private lemma a0_3C_subA {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   {a₁ a₂ a₃ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   {c3 : Block → Fin 13} (hb6 : IsBounded6 L c3)
   (hGin_sub : ∀ e ∈ (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2),
     e = {a₁, a₂} ∨ e = {a₁, a₃} ∨ e = {a₂, a₃})
   (hd1_or : deg (S'.filter (fun b => b.card = 2)) a₁ = 6 ∨ deg (S'.filter (fun b => b.card = 2)) a₁ = 8)
   (hU1_c : (U3 L c3 a₁).card ≤ if deg (S'.filter (fun b => b.card = 2)) a₁ = 6 then 3 else 2)
   (hU2_3 : (U3 L c3 a₂).card ≤ 3) (hU3_3 : (U3 L c3 a₃).card ≤ 3) :
   let G' := S'.filter (fun b => b.card = 2)
   let U : Block := univ \ ({a₁, a₂, a₃} : Block)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   (N a₁).card = deg G' a₁ - 2 → (N a₂).card = 4 → (N a₃).card = 4 → (N a₁ ∩ N a₂).card ≤ 3 →
   Disjoint (N a₃ ∩ N a₁) (N a₃ ∩ N a₂) → Disjoint (N a₁ ∩ N a₂) (N a₁ ∩ N a₃) →
   (∀ u ∈ N a₁, deg (L3 L) u ≤ 5) → (∀ u ∈ N a₂, deg (L3 L) u ≤ 5) → (∀ u ∈ N a₃, deg (L3 L) u ≤ 5) →
   9 ≤ ((F13 L c3 a₃).filter (fun γ => 2 ≤ ((N a₃).filter (fun u => γ ∈ U3 L c3 u)).card)).card → False := by
 intro G' U N hN1c hN2c hN3c hS12_le3 hdisj hdisj12 hdeg1 hdeg2 hdeg3 hB0_9
 change deg G' a₁ = 6 ∨ deg G' a₁ = 8 at hd1_or
 change (U3 L c3 a₁).card ≤ if deg G' a₁ = 6 then 3 else 2 at hU1_c
 set X := N a₃
 set B₀ := (F13 L c3 a₃).filter (fun γ => 2 ≤ (X.filter (fun u => γ ∈ U3 L c3 u)).card)
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 obtain ⟨c12, h12a, h12b⟩ := hpick2 (U3 L c3 a₁) (U3 L c3 a₂) (by rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hU1_c; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hU1_c] <;> omega)
 obtain ⟨c13, h13a', h13b⟩ := hpick2 (insert c12 (U3 L c3 a₁)) (U3 L c3 a₃) (by have := card_insert_le c12 (U3 L c3 a₁); rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hU1_c; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hU1_c] <;> omega)
 rw [mem_insert, not_or] at h13a'
 obtain ⟨c23, h23a', h23b⟩ := hpick2 (insert c12 (insert c13 (U3 L c3 a₂))) (U3 L c3 a₃) (by
   have := (card_insert_le c12 (insert c13 (U3 L c3 a₂))).trans (Nat.succ_le_succ (card_insert_le c13 (U3 L c3 a₂))); omega)
 rw [mem_insert, not_or, mem_insert, not_or] at h23a'
 let F1 := ((F13 L c3 a₁).erase c12).erase c13
 let F2 := ((F13 L c3 a₂).erase c12).erase c23
 let F3 := ((F13 L c3 a₃).erase c13).erase c23
 have hF1c : (if deg G' a₁ = 6 then 8 else 9) ≤ F1.card := by
   dsimp only [F1]; rw [card_erase_of_mem (mem_erase.mpr ⟨h13a'.1, mem_F13.mpr h13a'.2⟩), card_erase_of_mem (mem_F13.mpr h12a), card_F13_eq hb6.1]
   have := card_U3_eq hb6.1 a₁
   rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hU1_c ⊢; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hU1_c ⊢] <;> omega
 have hF2c : 8 ≤ F2.card := by dsimp only [F2]; rw [card_erase_of_mem (mem_erase.mpr ⟨h23a'.1, mem_F13.mpr h23a'.2.2⟩), card_erase_of_mem (mem_F13.mpr h12b), card_F13_eq hb6.1]; have := card_U3_eq hb6.1 a₂; omega
 obtain ⟨f₁, f₂, hf1i, hf2i, hf1m, hf2m, h12d, _⟩ := a0_3C_step12 hL hmax hb6 hN2c hS12_le3 hdisj12 hdeg2 F1 F2 ∅ (fun _ => 0) (empty_subset _) (by simp) (by simp) hF2c (by
   rw [sdiff_empty, image_empty, sdiff_empty]
   exact a0_3C_mk_f1' hL hmax hb6 (N1 := N a₁) (N2 := N a₂) hdeg1 F1 (N a₁) Subset.rfl inter_subset_left (by
     rcases hd1_or with hd6 | hd8
     · simp only [hd6, ↓reduceIte] at hF1c; exact Or.inl ⟨by omega, by omega⟩
     · simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hF1c; exact Or.inr (Or.inr ⟨by omega, by omega⟩)))
 have hsum_s20 : ∑ γ ∈ B₀, (X.filter (fun u => γ ∈ U3 L c3 u)).card ≤ 20 := by
   calc ∑ γ ∈ B₀, (X.filter (fun u => γ ∈ U3 L c3 u)).card
       ≤ ∑ γ : Fin 13, (X.filter (fun u => γ ∈ U3 L c3 u)).card := sum_le_sum_of_subset_of_nonneg (subset_univ B₀) (fun _ _ _ => Nat.zero_le _)
     _ = ∑ u ∈ X, (U3 L c3 u).card := by
         trans ∑ γ : Fin 13, ∑ u ∈ X, (if γ ∈ U3 L c3 u then 1 else 0)
         · refine sum_congr rfl fun γ _ => by rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
         · rw [sum_comm]; refine sum_congr rfl fun u _ => by rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]; congr 1; ext γ; simp
     _ ≤ ∑ _u ∈ X, 5 := sum_le_sum fun u hu => (card_U3_eq hb6.1 u).le.trans (hdeg3 u hu)
     _ = 20 := by rw [sum_const, smul_eq_mul, hN3c]
 refine a0_3C_finish hL hmax hS'L hnot ha12 ha13 ha23 hG'_hit hb6 hGin_sub hU3_3 hN3c hdisj hdeg3
   c12 c13 c23 (Ne.symm h13a'.1) (Ne.symm h23a'.1) (Ne.symm h23a'.2.1) ⟨h12a, h12b⟩ ⟨h13a'.2, h13b⟩ ⟨h23a'.2.2, h23b⟩
   f₁ f₂ hf1i hf2i hf1m hf2m h12d ?_ ?_
 · intro T hTX hT3; by_contra hge6; push Not at hge6
   set K := F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   let p_of := fun γ => ((T ∩ N a₁).filter (fun u => f₁ u = γ)).card + ((T ∩ N a₂).filter (fun u => f₂ u = γ)).card
   have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d (card_pos.mp (by omega : 0 < T.card)) F3 (fun u hu => by
     have hnb : u ∉ N a₁ ∩ N a₂ := fun hm => disjoint_left.mp hdisj (mem_inter.mpr ⟨hTX hu, (mem_inter.mp hm).1⟩) (mem_inter.mpr ⟨hTX hu, (mem_inter.mp hm).2⟩)
     rw [if_neg hnb]; exact hdeg3 u (hTX hu))
   have hdisjT : Disjoint (T ∩ N a₁) (T ∩ N a₂) := by rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2; exact disjoint_left.mp hdisj (mem_inter.mpr ⟨hTX h1.1, h1.2⟩) (mem_inter.mpr ⟨hTX h1.1, h2.2⟩)
   have hsp3 : ∑ γ ∈ K, p_of γ ≤ 3 := hbl.2.2.1.trans (by rw [← card_union_of_disjoint hdisjT]; exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq hT3)
   have ht3 := hbl.2.2.2.1 hT3
   change 2 * (K.filter (fun γ => p_of γ = 0)).card ≤ 6 ∧
     (K.filter (fun γ => p_of γ = 0)).card + (K.filter (fun γ => p_of γ = 1)).card + (K.filter (fun γ => p_of γ = 2)).card = K.card ∧
     (K.filter (fun γ => p_of γ = 1)).card + 2 * (K.filter (fun γ => p_of γ = 2)).card = ∑ γ ∈ K, p_of γ at ht3
   change 6 ≤ K.card at hge6
   set K0 := K.filter (fun γ => p_of γ = 0)
   have hK0_3 : K0.card = 3 := by omega
   have hK0_sub : K0 ⊆ B₀ := fun γ hγ => mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp (mem_filter.mp hγ).1).1), by
     have h1 := (hbl.2.1 γ (mem_filter.mp hγ).1).2; change T.card - p_of γ ≤ (T.filter (fun u => γ ∈ U3 L c3 u)).card at h1
     have h0 := (mem_filter.mp hγ).2
     have h2 : (T.filter (fun u => γ ∈ U3 L c3 u)).card ≤ (X.filter (fun u => γ ∈ U3 L c3 u)).card := card_le_card (filter_subset_filter (fun u => γ ∈ U3 L c3 u) hTX)
     omega⟩
   have hsum21 : 21 ≤ ∑ γ ∈ B₀, (X.filter (fun u => γ ∈ U3 L c3 u)).card := by
     rw [← sum_sdiff hK0_sub]
     have h1 : 3 * K0.card ≤ ∑ γ ∈ K0, (X.filter (fun u => γ ∈ U3 L c3 u)).card := by
       rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun γ hγ => by
         have h1' := (hbl.2.1 γ (mem_filter.mp hγ).1).2; change T.card - p_of γ ≤ (T.filter (fun u => γ ∈ U3 L c3 u)).card at h1'
         have h0 := (mem_filter.mp hγ).2
         have h2' : (T.filter (fun u => γ ∈ U3 L c3 u)).card ≤ (X.filter (fun u => γ ∈ U3 L c3 u)).card := card_le_card (filter_subset_filter (fun u => γ ∈ U3 L c3 u) hTX)
         omega
     have h2 : 2 * (B₀ \ K0).card ≤ ∑ γ ∈ B₀ \ K0, (X.filter (fun u => γ ∈ U3 L c3 u)).card := by
       rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun γ hγ => (mem_filter.mp (mem_sdiff.mp hγ).1).2
     have hsd : (B₀ \ K0).card = B₀.card - K0.card := by rw [card_sdiff, inter_eq_left.mpr hK0_sub]
     omega
   omega
 · by_contra hge5; push Not at hge5
   set K := F3.filter (fun γ => ∀ u ∈ X, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   let p_of := fun γ => ((X ∩ N a₁).filter (fun u => f₁ u = γ)).card + ((X ∩ N a₂).filter (fun u => f₂ u = γ)).card
   have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d (card_pos.mp (by omega : 0 < X.card)) F3 (fun u hu => by
     have hnb : u ∉ N a₁ ∩ N a₂ := fun hm => disjoint_left.mp hdisj (mem_inter.mpr ⟨hu, (mem_inter.mp hm).1⟩) (mem_inter.mpr ⟨hu, (mem_inter.mp hm).2⟩)
     rw [if_neg hnb]; exact hdeg3 u hu)
   have hsp4 : ∑ γ ∈ K, p_of γ ≤ 4 := hbl.2.2.1.trans (by rw [← card_union_of_disjoint hdisj]; exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq hN3c)
   change 5 ≤ K.card at hge5
   have hK_sub : K ⊆ B₀ := fun γ hγ => mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hγ).1), by have := hbl.2.1 γ hγ; omega⟩
   have hsum24 : 24 ≤ ∑ γ ∈ B₀, (X.filter (fun u => γ ∈ U3 L c3 u)).card := by
     rw [← sum_sdiff hK_sub]
     have h1 : 4 * K.card ≤ (∑ γ ∈ K, (X.filter (fun u => γ ∈ U3 L c3 u)).card) + ∑ γ ∈ K, p_of γ := by
       rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun γ hγ => by
         have := hbl.2.1 γ hγ; change p_of γ ≤ 2 ∧ X.card - p_of γ ≤ (X.filter (fun u => γ ∈ U3 L c3 u)).card at this; omega
     have h2 : 2 * (B₀ \ K).card ≤ ∑ γ ∈ B₀ \ K, (X.filter (fun u => γ ∈ U3 L c3 u)).card := by
       rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun γ hγ => (mem_filter.mp (mem_sdiff.mp hγ).1).2
     have hsd : (B₀ \ K).card = B₀.card - K.card := by rw [card_sdiff, inter_eq_left.mpr hK_sub]
     have hK_le : K.card ≤ B₀.card := card_le_card hK_sub
     omega
   omega
private lemma a0_3C_Bbad_kill {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   {a₁ a₂ a₃ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   {c3 : Block → Fin 13} (hb6 : IsBounded6 L c3)
   (hGin_sub : ∀ e ∈ (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2),
     e = {a₁, a₂} ∨ e = {a₁, a₃} ∨ e = {a₂, a₃})
   (hU3_3 : (U3 L c3 a₃).card ≤ 3) :
   let G' := S'.filter (fun b => b.card = 2)
   let U : Block := univ \ ({a₁, a₂, a₃} : Block)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   let X := N a₃
   let B₀ := (F13 L c3 a₃).filter (fun γ => 2 ≤ (X.filter (fun u => γ ∈ U3 L c3 u)).card)
   X.card = 4 → Disjoint (X ∩ N a₁) (X ∩ N a₂) → (∀ u ∈ X, deg (L3 L) u ≤ 5) →
   ∀ (c12 c13 c23 : Fin 13), c12 ≠ c13 → c12 ≠ c23 → c13 ≠ c23 →
     (c12 ∉ U3 L c3 a₁ ∧ c12 ∉ U3 L c3 a₂) → (c13 ∉ U3 L c3 a₁ ∧ c13 ∉ U3 L c3 a₃) → (c23 ∉ U3 L c3 a₂ ∧ c23 ∉ U3 L c3 a₃) →
     (B₀ ∩ ((F13 L c3 a₃).erase c13).erase c23).card ≤ 6 →
     ∀ (f₁ f₂ : Fin 13 → Fin 13), Set.InjOn f₁ (N a₁ : Set (Fin 13)) → Set.InjOn f₂ (N a₂ : Set (Fin 13)) →
       (∀ u ∈ N a₁, f₁ u ∈ ((F13 L c3 a₁).erase c12).erase c13 ∧ f₁ u ∉ U3 L c3 u) →
       (∀ u ∈ N a₂, f₂ u ∈ ((F13 L c3 a₂).erase c12).erase c23 ∧ f₂ u ∉ U3 L c3 u) →
       (∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u) →
       (∀ T ⊆ X, T.card = 3 → (∃ v ∈ T ∩ N a₁, f₁ v ∉ B₀ ∩ ((F13 L c3 a₃).erase c13).erase c23) ∨
         (∃ v ∈ T, 2 ≤ ((B₀ ∩ ((F13 L c3 a₃).erase c13).erase c23) ∩ F13 L c3 v).card)) →
       ((∃ v ∈ X ∩ N a₁, f₁ v ∉ B₀ ∩ ((F13 L c3 a₃).erase c13).erase c23) ∨
         (∃ v ∈ X, 3 ≤ ((B₀ ∩ ((F13 L c3 a₃).erase c13).erase c23) ∩ F13 L c3 v).card)) → False := by
 intro G' U N X B₀ hN3c hdisj hdeg3 c12 c13 c23 h12c13 h12c23 h13c23 h12u h13u h23u hBbad_le6 f₁ f₂ hf1i hf2i hf1m hf2m h12d hk3 hk4
 let F3 := ((F13 L c3 a₃).erase c13).erase c23
 set B_bad := B₀ ∩ F3
 have hKv_le1 : ∀ (T : Block) (v : Fin 13), T ⊆ X → v ∈ T →
     ((F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))) ∩ F13 L c3 v).card ≤ 1 := fun T v hTX hvT => by
   by_cases hv1 : v ∈ N a₁
   · have hv2 : v ∉ N a₂ := fun h2 => disjoint_left.mp hdisj (mem_inter.mpr ⟨hTX hvT, hv1⟩) (mem_inter.mpr ⟨hTX hvT, h2⟩)
     have hsub : (F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))) ∩ F13 L c3 v ⊆ {f₁ v} := fun γ hγ => by
       rw [mem_inter] at hγ; have hb := (mem_filter.mp hγ.1).2 v hvT
       simp only [hv1, hv2, ↓reduceIte, mem_union, mem_singleton, notMem_empty, or_false] at hb
       exact mem_singleton.mpr (hb.resolve_left (mem_F13.mp hγ.2))
     exact (card_le_card hsub).trans_eq (card_singleton _)
   · by_cases hv2 : v ∈ N a₂
     · have hsub : (F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))) ∩ F13 L c3 v ⊆ {f₂ v} := fun γ hγ => by
         rw [mem_inter] at hγ; have hb := (mem_filter.mp hγ.1).2 v hvT
         simp only [hv1, hv2, ↓reduceIte, mem_union, mem_singleton, notMem_empty, or_false] at hb
         exact mem_singleton.mpr (hb.resolve_left (mem_F13.mp hγ.2))
       exact (card_le_card hsub).trans_eq (card_singleton _)
     · have hsub : (F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))) ∩ F13 L c3 v ⊆ ∅ := fun γ hγ => by
         rw [mem_inter] at hγ; have hb := (mem_filter.mp hγ.1).2 v hvT
         simp only [hv1, hv2, ↓reduceIte, mem_union, notMem_empty, or_false] at hb
         exact (mem_F13.mp hγ.2 hb).elim
       exact (card_le_card hsub).trans (by simp)
 have hK_imm : ∀ (T : Block) (v : Fin 13), T ⊆ X → v ∈ T →
     F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅)) ⊆ B_bad →
     (F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))).card + (B_bad ∩ F13 L c3 v).card ≤ 7 := fun T v hTX hvT hKB => by
   set K := F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   have hsub : K ⊆ (K ∩ F13 L c3 v) ∪ (B_bad \ F13 L c3 v) := fun γ hγ => by
     by_cases h : γ ∈ F13 L c3 v; exact mem_union_left _ (mem_inter.mpr ⟨hγ, h⟩); exact mem_union_right _ (mem_sdiff.mpr ⟨hKB hγ, h⟩)
   have h1 := (card_le_card hsub).trans (card_union_le _ _)
   have h2 := hKv_le1 T v hTX hvT
   change (K ∩ F13 L c3 v).card ≤ 1 at h2
   have h3 : (B_bad \ F13 L c3 v).card = B_bad.card - (B_bad ∩ F13 L c3 v).card := by rw [card_sdiff, inter_comm]
   have h4 := card_le_card (inter_subset_left (s₁ := B_bad) (s₂ := F13 L c3 v))
   change B_bad.card ≤ 6 at hBbad_le6
   omega
 have hsp_drop : ∀ (T : Block) (v : Fin 13), T ⊆ X → v ∈ T ∩ N a₁ →
     f₁ v ∉ F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅)) →
     ∑ γ ∈ F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅)),
       (((T ∩ N a₁).filter (fun u => f₁ u = γ)).card + ((T ∩ N a₂).filter (fun u => f₂ u = γ)).card) + 1 ≤ T.card := fun T v hTX hv1 hfv => by
   set K := F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   have hdisjT : Disjoint (T ∩ N a₁) (T ∩ N a₂) := by rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2; exact disjoint_left.mp hdisj (mem_inter.mpr ⟨hTX h1.1, h1.2⟩) (mem_inter.mpr ⟨hTX h1.1, h2.2⟩)
   have hsumT : (T ∩ N a₁).card + (T ∩ N a₂).card ≤ T.card := by rw [← card_union_of_disjoint hdisjT]; exact card_le_card (union_subset inter_subset_left inter_subset_left)
   have hs1 : ∑ γ ∈ K, ((T ∩ N a₁).filter (fun u => f₁ u = γ)).card + 1 ≤ (T ∩ N a₁).card := by
     have hle := sum_le_sum_of_subset_of_nonneg (f := fun γ => ((T ∩ N a₁).filter (fun u => f₁ u = γ)).card) (show K ⊆ univ.erase (f₁ v) from fun γ hγ => mem_erase.mpr ⟨fun h => hfv (h ▸ hγ), mem_univ γ⟩) (fun _ _ _ => Nat.zero_le _)
     have htot := (card_eq_sum_card_fiberwise (f := f₁) (s := T ∩ N a₁) (t := univ) fun _ _ => mem_univ _).symm
     rw [← add_sum_erase univ _ (mem_univ (f₁ v))] at htot
     have hpos : 1 ≤ ((T ∩ N a₁).filter (fun u => f₁ u = f₁ v)).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv1, rfl⟩⟩
     omega
   have hs2 : ∑ γ ∈ K, ((T ∩ N a₂).filter (fun u => f₂ u = γ)).card ≤ (T ∩ N a₂).card :=
     (sum_le_sum_of_subset_of_nonneg (subset_univ K) (fun _ _ _ => Nat.zero_le _)).trans_eq (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
   rw [sum_add_distrib]; omega
 refine a0_3C_finish hL hmax hS'L hnot ha12 ha13 ha23 hG'_hit hb6 hGin_sub hU3_3 hN3c hdisj hdeg3
   c12 c13 c23 h12c13 h12c23 h13c23 h12u h13u h23u f₁ f₂ hf1i hf2i hf1m hf2m h12d ?_ ?_
 · intro T hTX hT3; by_contra hge6; push Not at hge6
   set K := F3.filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   let p_of := fun γ => ((T ∩ N a₁).filter (fun u => f₁ u = γ)).card + ((T ∩ N a₂).filter (fun u => f₂ u = γ)).card
   have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d (card_pos.mp (by omega : 0 < T.card)) F3 (fun u hu => by
     have hnb : u ∉ N a₁ ∩ N a₂ := fun hm => disjoint_left.mp hdisj (mem_inter.mpr ⟨hTX hu, (mem_inter.mp hm).1⟩) (mem_inter.mpr ⟨hTX hu, (mem_inter.mp hm).2⟩)
     rw [if_neg hnb]; exact hdeg3 u (hTX hu))
   have hdisjT : Disjoint (T ∩ N a₁) (T ∩ N a₂) := by rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2; exact disjoint_left.mp hdisj (mem_inter.mpr ⟨hTX h1.1, h1.2⟩) (mem_inter.mpr ⟨hTX h1.1, h2.2⟩)
   have hsp3 : ∑ γ ∈ K, p_of γ ≤ 3 := hbl.2.2.1.trans (by rw [← card_union_of_disjoint hdisjT]; exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq hT3)
   have ht3 := hbl.2.2.2.1 hT3
   change 2 * (K.filter (fun γ => p_of γ = 0)).card ≤ 6 ∧
     (K.filter (fun γ => p_of γ = 0)).card + (K.filter (fun γ => p_of γ = 1)).card + (K.filter (fun γ => p_of γ = 2)).card = K.card ∧
     (K.filter (fun γ => p_of γ = 1)).card + 2 * (K.filter (fun γ => p_of γ = 2)).card = ∑ γ ∈ K, p_of γ at ht3
   change 6 ≤ K.card at hge6
   have hK2_0 : (K.filter (fun γ => p_of γ = 2)).card = 0 := by omega
   have hKB : K ⊆ B_bad := fun γ hγ => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hγ).1), by
     have h1 := hbl.2.1 γ hγ; change p_of γ ≤ 2 ∧ T.card - p_of γ ≤ (T.filter (fun u => γ ∈ U3 L c3 u)).card at h1
     have hne2 : p_of γ ≠ 2 := fun h2 => by have : 0 < (K.filter (fun γ => p_of γ = 2)).card := card_pos.mpr ⟨γ, mem_filter.mpr ⟨hγ, h2⟩⟩; omega
     have h2 : (T.filter (fun u => γ ∈ U3 L c3 u)).card ≤ (X.filter (fun u => γ ∈ U3 L c3 u)).card := card_le_card (filter_subset_filter (fun u => γ ∈ U3 L c3 u) hTX)
     omega⟩, (mem_filter.mp hγ).1⟩
   rcases hk3 T hTX hT3 with ⟨v, hv1, hfv⟩ | ⟨v, hvT, hv2⟩
   · have hdrop := hsp_drop T v hTX hv1 (fun hK => hfv (hKB hK)); change (∑ γ ∈ K, p_of γ) + 1 ≤ T.card at hdrop; omega
   · have himm := hK_imm T v hTX hvT hKB; change K.card + (B_bad ∩ F13 L c3 v).card ≤ 7 at himm; omega
 · by_contra hge5; push Not at hge5
   set K := F3.filter (fun γ => ∀ u ∈ X, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   let p_of := fun γ => ((X ∩ N a₁).filter (fun u => f₁ u = γ)).card + ((X ∩ N a₂).filter (fun u => f₂ u = γ)).card
   have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d (card_pos.mp (by omega : 0 < X.card)) F3 (fun u hu => by
     have hnb : u ∉ N a₁ ∩ N a₂ := fun hm => disjoint_left.mp hdisj (mem_inter.mpr ⟨hu, (mem_inter.mp hm).1⟩) (mem_inter.mpr ⟨hu, (mem_inter.mp hm).2⟩)
     rw [if_neg hnb]; exact hdeg3 u hu)
   have hKB : K ⊆ B_bad := fun γ hγ => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hγ).1), by have := hbl.2.1 γ hγ; omega⟩, (mem_filter.mp hγ).1⟩
   have h4 := hbl.2.2.2.2.1 hN3c
   change 4 * K.card ≤ 12 + 2 * ∑ γ ∈ K, p_of γ at h4
   change 5 ≤ K.card at hge5
   rcases hk4 with ⟨v, hv1, hfv⟩ | ⟨v, hvX, hv3⟩
   · have hdrop := hsp_drop X v Subset.rfl hv1 (fun hK => hfv (hKB hK)); change (∑ γ ∈ K, p_of γ) + 1 ≤ X.card at hdrop; omega
   · have himm := hK_imm X v Subset.rfl hvX hKB; change K.card + (B_bad ∩ F13 L c3 v).card ≤ 7 at himm; omega
private lemma a0_3C_subB {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   {a₁ a₂ a₃ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   {c3 : Block → Fin 13} (hb6 : IsBounded6 L c3)
   (hGin_sub : ∀ e ∈ (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2),
     e = {a₁, a₂} ∨ e = {a₁, a₃} ∨ e = {a₂, a₃})
   (hd1_or : deg (S'.filter (fun b => b.card = 2)) a₁ = 6 ∨ deg (S'.filter (fun b => b.card = 2)) a₁ = 8)
   (hU1_c : (U3 L c3 a₁).card ≤ if deg (S'.filter (fun b => b.card = 2)) a₁ = 6 then 3 else 2)
   (hU2_3 : (U3 L c3 a₂).card ≤ 3) (hU3_3 : (U3 L c3 a₃).card ≤ 3) :
   let G' := S'.filter (fun b => b.card = 2)
   let U : Block := univ \ ({a₁, a₂, a₃} : Block)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   (N a₁).card = deg G' a₁ - 2 → (N a₂).card = 4 → (N a₃).card = 4 →
   (N a₁ \ (N a₂ ∪ N a₃)).card ≤ (if deg G' a₁ = 6 then 0 else 2) →
   2 ≤ (N a₁ ∩ N a₂).card ∧ (N a₁ ∩ N a₂).card ≤ (if deg G' a₁ = 6 then 2 else 3) ∧ 2 ≤ (N a₁ ∩ N a₃).card →
   Disjoint (N a₃ ∩ N a₁) (N a₃ ∩ N a₂) → Disjoint (N a₁ ∩ N a₂) (N a₁ ∩ N a₃) →
   (∀ u ∈ N a₁, deg (L3 L) u ≤ 5) → (∀ u ∈ N a₂, deg (L3 L) u ≤ 5) → (∀ u ∈ N a₃, deg (L3 L) u ≤ 5) →
   ((F13 L c3 a₃).filter (fun γ => 2 ≤ ((N a₃).filter (fun u => γ ∈ U3 L c3 u)).card)).card ≤ 8 → False := by
 intro G' U N hN1c hN2c hN3c hD1_bound hS12_bounds hdisj hdisj12 hdeg1 hdeg2 hdeg3 hB0_le8
 change deg G' a₁ = 6 ∨ deg G' a₁ = 8 at hd1_or
 change (U3 L c3 a₁).card ≤ if deg G' a₁ = 6 then 3 else 2 at hU1_c
 set X := N a₃
 set B₀ := (F13 L c3 a₃).filter (fun γ => 2 ≤ (X.filter (fun u => γ ∈ U3 L c3 u)).card)
 have hS12_le3 : (N a₁ ∩ N a₂).card ≤ 3 := by rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hS12_bounds; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hS12_bounds] <;> omega
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 obtain ⟨c13, c23, h13c23, h13u1, h13u3, h23u2, h23u3, hBbad_le6⟩ :
     ∃ c13 c23 : Fin 13, c13 ≠ c23 ∧ c13 ∉ U3 L c3 a₁ ∧ c13 ∉ U3 L c3 a₃ ∧
       c23 ∉ U3 L c3 a₂ ∧ c23 ∉ U3 L c3 a₃ ∧ (B₀ ∩ ((F13 L c3 a₃).erase c13).erase c23).card ≤ 6 := by
   by_cases h7 : 7 ≤ B₀.card
   · have hpos1 : 0 < (B₀ \ U3 L c3 a₁).card := by
       rw [card_sdiff]; have hle := card_le_card (inter_subset_left (s₁ := U3 L c3 a₁) (s₂ := B₀))
       rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hU1_c; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hU1_c] <;> omega
     obtain ⟨c13, hc13⟩ := card_pos.mp hpos1; rw [mem_sdiff] at hc13
     have hpos2 : 0 < ((B₀ \ U3 L c3 a₂).erase c13).card := by
       have h1 : 4 ≤ (B₀ \ U3 L c3 a₂).card := by rw [card_sdiff]; have := card_le_card (inter_subset_left (s₁ := U3 L c3 a₂) (s₂ := B₀)); omega
       have := pred_card_le_card_erase (s := B₀ \ U3 L c3 a₂) (a := c13); omega
     obtain ⟨c23, hc23⟩ := card_pos.mp hpos2; rw [mem_erase, mem_sdiff] at hc23
     refine ⟨c13, c23, hc23.1.symm, hc13.2, mem_F13.mp (mem_filter.mp hc13.1).1, hc23.2.2, mem_F13.mp (mem_filter.mp hc23.2.1).1, ?_⟩
     have hsub : B₀ ∩ ((F13 L c3 a₃).erase c13).erase c23 ⊆ (B₀.erase c13).erase c23 := fun γ hγ => by
       rw [mem_inter, mem_erase, mem_erase] at hγ; exact mem_erase.mpr ⟨hγ.2.1, mem_erase.mpr ⟨hγ.2.2.1, hγ.1⟩⟩
     exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_erase.mpr ⟨hc23.1, hc23.2.1⟩), card_erase_of_mem hc13.1]; omega)
   · obtain ⟨c13, h13a, h13b⟩ := hpick2 (U3 L c3 a₁) (U3 L c3 a₃) (by rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hU1_c; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hU1_c] <;> omega)
     obtain ⟨c23, h23a', h23b⟩ := hpick2 (insert c13 (U3 L c3 a₂)) (U3 L c3 a₃) (by have := card_insert_le c13 (U3 L c3 a₂); omega)
     rw [mem_insert, not_or] at h23a'
     exact ⟨c13, c23, (Ne.symm h23a'.1), h13a, h13b, h23a'.2, h23b, (card_le_card inter_subset_left).trans (by omega)⟩
 obtain ⟨c12, h12c13, h12c23, h12u1, h12u2, hQ4⟩ :
     ∃ c12 : Fin 13, c12 ≠ c13 ∧ c12 ≠ c23 ∧ c12 ∉ U3 L c3 a₁ ∧ c12 ∉ U3 L c3 a₂ ∧
       (deg G' a₁ = 6 → ∀ u₁ u₂ : Fin 13, N a₁ ∩ N a₂ = {u₁, u₂} →
         ((((F13 L c3 a₁).erase c12).erase c13) ∩ U3 L c3 u₁ ∩ U3 L c3 u₂).card ≤ 4) := by
   by_cases hd6 : deg G' a₁ = 6
   · have hS12_2 : (N a₁ ∩ N a₂).card = 2 := by simp only [hd6, ↓reduceIte] at hS12_bounds; omega
     obtain ⟨u₁, u₂, _, hSeq⟩ := card_eq_two.mp hS12_2
     set Q := (F13 L c3 a₁).erase c13 ∩ U3 L c3 u₁ ∩ U3 L c3 u₂
     have hpair_eq : ∀ v w : Fin 13, N a₁ ∩ N a₂ = {v, w} → U3 L c3 v ∩ U3 L c3 w = U3 L c3 u₁ ∩ U3 L c3 u₂ := fun v w hvw => by
       have hv : v = u₁ ∨ v = u₂ := by have := hSeq ▸ hvw.symm ▸ mem_insert_self v {w}; simpa using this
       have hw : w = u₁ ∨ w = u₂ := by have := hSeq ▸ hvw.symm ▸ mem_insert_of_mem (mem_singleton_self w); simpa using this
       have hne : v ≠ w := fun heq => by
         have hc : ({v, w} : Block).card = 2 := by rw [← hvw, hS12_2]
         rw [heq, pair_eq_singleton, card_singleton] at hc; omega
       rcases hv with rfl | rfl <;> rcases hw with rfl | rfl; exact (hne rfl).elim; rfl; exact inter_comm _ _; exact (hne rfl).elim
     by_cases hQ5 : Q.card = 5
     · have hpos : 0 < (Q \ insert c23 (U3 L c3 a₂)).card := by
         rw [card_sdiff]; have h1 := (card_le_card (inter_subset_left (s₁ := insert c23 (U3 L c3 a₂)) (s₂ := Q))).trans (card_insert_le c23 (U3 L c3 a₂)); omega
       obtain ⟨c12, hc12⟩ := card_pos.mp hpos; rw [mem_sdiff, mem_insert, not_or] at hc12
       have hc12' := mem_erase.mp (mem_inter.mp (mem_inter.mp hc12.1).1).1
       refine ⟨c12, hc12'.1, hc12.2.1, mem_F13.mp hc12'.2, hc12.2.2, fun _ v w hvw => ?_⟩
       have hsub : (((F13 L c3 a₁).erase c12).erase c13) ∩ U3 L c3 v ∩ U3 L c3 w ⊆ Q.erase c12 := fun γ hγ => by
         rw [inter_assoc, hpair_eq v w hvw, ← inter_assoc, mem_inter, mem_inter, mem_erase, mem_erase] at hγ
         exact mem_erase.mpr ⟨hγ.1.1.2.1, mem_inter.mpr ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨hγ.1.1.1, hγ.1.1.2.2⟩, hγ.1.2⟩, hγ.2⟩⟩
       exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc12.1, hQ5])
     · obtain ⟨c12, h12a', h12b⟩ := hpick2 (insert c13 (insert c23 (U3 L c3 a₁))) (U3 L c3 a₂) (by
         have := (card_insert_le c13 (insert c23 (U3 L c3 a₁))).trans (Nat.succ_le_succ (card_insert_le c23 (U3 L c3 a₁))); simp only [hd6, ↓reduceIte] at hU1_c; omega)
       rw [mem_insert, not_or, mem_insert, not_or] at h12a'
       have hQle4 : Q.card ≤ 4 := by
         have hu1N : u₁ ∈ N a₁ := (mem_inter.mp (hSeq.symm ▸ mem_insert_self u₁ {u₂})).1
         have hle5 : Q.card ≤ 5 := (card_le_card (inter_subset_left.trans inter_subset_right)).trans ((card_U3_eq hb6.1 u₁).le.trans (hdeg1 u₁ hu1N))
         omega
       refine ⟨c12, h12a'.1, h12a'.2.1, h12a'.2.2, h12b, fun _ v w hvw => ?_⟩
       have hsub : (((F13 L c3 a₁).erase c12).erase c13) ∩ U3 L c3 v ∩ U3 L c3 w ⊆ Q := fun γ hγ => by
         rw [inter_assoc, hpair_eq v w hvw, ← inter_assoc, mem_inter, mem_inter, mem_erase, mem_erase] at hγ
         exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨hγ.1.1.1, hγ.1.1.2.2⟩, hγ.1.2⟩, hγ.2⟩
       exact (card_le_card hsub).trans hQle4
   · obtain ⟨c12, h12a', h12b⟩ := hpick2 (insert c13 (insert c23 (U3 L c3 a₁))) (U3 L c3 a₂) (by
       have := (card_insert_le c13 (insert c23 (U3 L c3 a₁))).trans (Nat.succ_le_succ (card_insert_le c23 (U3 L c3 a₁))); simp only [hd6, ↓reduceIte] at hU1_c; omega)
     rw [mem_insert, not_or, mem_insert, not_or] at h12a'
     exact ⟨c12, h12a'.1, h12a'.2.1, h12a'.2.2, h12b, fun h => (hd6 h).elim⟩
 let F1 := ((F13 L c3 a₁).erase c12).erase c13
 let F2 := ((F13 L c3 a₂).erase c12).erase c23
 let F3 := ((F13 L c3 a₃).erase c13).erase c23
 set B_bad := B₀ ∩ F3
 have hF1c : (if deg G' a₁ = 6 then 8 else 9) ≤ F1.card := by
   dsimp only [F1]; rw [card_erase_of_mem (mem_erase.mpr ⟨h12c13.symm, mem_F13.mpr h13u1⟩), card_erase_of_mem (mem_F13.mpr h12u1), card_F13_eq hb6.1]
   have := card_U3_eq hb6.1 a₁
   rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hU1_c ⊢; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hU1_c ⊢] <;> omega
 have hF1_8 : 8 ≤ F1.card := by rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hF1c; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hF1c] <;> omega
 have hF2c : 8 ≤ F2.card := by dsimp only [F2]; rw [card_erase_of_mem (mem_erase.mpr ⟨h12c23.symm, mem_F13.mpr h23u2⟩), card_erase_of_mem (mem_F13.mpr h12u2), card_F13_eq hb6.1]; have := card_U3_eq hb6.1 a₂; omega
 have hkill := a0_3C_Bbad_kill hL hmax hS'L hnot ha12 ha13 ha23 hG'_hit hb6 hGin_sub hU3_3 hN3c hdisj hdeg3
   c12 c13 c23 h12c13 h12c23 h13c23 ⟨h12u1, h12u2⟩ ⟨h13u1, h13u3⟩ ⟨h23u2, h23u3⟩ hBbad_le6
 obtain ⟨v₁, hv1⟩ := card_pos.mp (by omega : 0 < (N a₁ ∩ X).card)
 obtain ⟨v₂, hv2⟩ := card_pos.mp (by rw [card_erase_of_mem hv1]; omega : 0 < ((N a₁ ∩ X).erase v₁).card)
 have hv12 : v₁ ≠ v₂ := (ne_of_mem_erase hv2).symm
 have hv2' : v₂ ∈ N a₁ ∩ X := mem_of_mem_erase hv2
 have hT3_hit : ∀ T ⊆ X, T.card = 3 → v₁ ∈ T ∨ v₂ ∈ T := fun T hTX hT3 => by
   by_contra h; push Not at h
   have hsub : insert v₁ (insert v₂ T) ⊆ X := insert_subset (mem_inter.mp hv1).2 (insert_subset (mem_inter.mp hv2').2 hTX)
   have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hv12, h.1]), card_insert_of_notMem h.2, hT3, hN3c] at hc; omega
 have hpre1 : ∀ (v c : Fin 13), v ∈ N a₁ ∩ X → c ∈ (F1 ∩ F13 L c3 v) \ B_bad →
     ∃ f₁ f₂ : Fin 13 → Fin 13, Set.InjOn f₁ (N a₁ : Set (Fin 13)) ∧ Set.InjOn f₂ (N a₂ : Set (Fin 13)) ∧
       (∀ u ∈ N a₁, f₁ u ∈ F1 ∧ f₁ u ∉ U3 L c3 u) ∧ (∀ u ∈ N a₂, f₂ u ∈ F2 ∧ f₂ u ∉ U3 L c3 u) ∧
       (∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u) ∧ f₁ v = c := fun v c hv hc => by
   rw [mem_sdiff, mem_inter] at hc
   obtain ⟨f₁, f₂, hf1i, hf2i, hf1m, hf2m, h12d, hfp⟩ := a0_3C_step12 hL hmax hb6 hN2c hS12_le3 hdisj12 hdeg2 F1 F2 {v} (fun _ => c)
     (singleton_subset_iff.mpr hv) (by simp) (fun u hu => by rw [mem_singleton.mp hu]; exact ⟨hc.1.1, mem_F13.mp hc.1.2⟩) hF2c (by
     refine a0_3C_mk_f1' hL hmax hb6 (N1 := N a₁) (N2 := N a₂) hdeg1 (F1 \ ({v} : Block).image (fun _ => c)) (N a₁ \ {v}) sdiff_subset
       (fun u hu => mem_sdiff.mpr ⟨(mem_inter.mp hu).1, fun h => disjoint_left.mp hdisj12 hu (mem_singleton.mp h ▸ hv)⟩) ?_
     have hFc : F1.card - 1 ≤ (F1 \ ({v} : Block).image (fun _ => c)).card := by rw [image_singleton, card_sdiff]; have := card_le_card (inter_subset_left (s₁ := {c}) (s₂ := F1)); rw [card_singleton] at this; omega
     have hRc : (N a₁ \ {v}).card = (N a₁).card - 1 := by rw [card_sdiff, inter_eq_left.mpr (singleton_subset_iff.mpr (mem_inter.mp hv).1), card_singleton]
     rcases hd1_or with hd6 | hd8
     · simp only [hd6, ↓reduceIte] at hF1c; exact Or.inl ⟨by omega, by omega⟩
     · simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hF1c; exact Or.inr (Or.inl ⟨by omega, by omega⟩))
   exact ⟨f₁, f₂, hf1i, hf2i, hf1m, hf2m, h12d, hfp v (mem_singleton_self v)⟩
 set S₁ := (F1 ∩ F13 L c3 v₁) \ B_bad
 set S₂ := (F1 ∩ F13 L c3 v₂) \ B_bad
 have hBbad_lb : ∀ v ∈ N a₁ ∩ X, 3 ≤ ((F1 ∩ F13 L c3 v) \ B_bad).card + (B_bad ∩ F13 L c3 v).card := fun v hv => by
   have hFv : 8 ≤ (F13 L c3 v).card := by rw [card_F13_eq hb6.1]; have := hdeg1 v (mem_inter.mp hv).1; omega
   have hci := card_union_add_card_inter F1 (F13 L c3 v); have h13' : (F1 ∪ F13 L c3 v).card ≤ 13 := (card_le_univ _).trans_eq (Fintype.card_fin 13)
   have h2 := card_sdiff_add_card_inter (F1 ∩ F13 L c3 v) B_bad
   have h3 : (F1 ∩ F13 L c3 v ∩ B_bad).card ≤ (B_bad ∩ F13 L c3 v).card := card_le_card fun γ hγ => by rw [mem_inter, mem_inter] at hγ; exact mem_inter.mpr ⟨hγ.2, hγ.1.2⟩
   omega
 have hsolve_empty : ∀ (v w : Fin 13), v ≠ w → v ∈ N a₁ ∩ X → w ∈ N a₁ ∩ X →
     ((F1 ∩ F13 L c3 v) \ B_bad) = ∅ → False := fun v w hvw hv hw hSv0 => by
   have hv_imm3 : 3 ≤ (B_bad ∩ F13 L c3 v).card := by have := hBbad_lb v hv; rw [hSv0, card_empty] at this; omega
   have hT3_vw : ∀ T ⊆ X, T.card = 3 → v ∈ T ∨ w ∈ T := fun T hTX hT3 => by
     by_contra h; push Not at h
     have hc := card_le_card (insert_subset (mem_inter.mp hv).2 (insert_subset (mem_inter.mp hw).2 hTX))
     rw [card_insert_of_notMem (by simp [hvw, h.1]), card_insert_of_notMem h.2, hT3, hN3c] at hc; omega
   by_cases hSw : ((F1 ∩ F13 L c3 w) \ B_bad).Nonempty
   · obtain ⟨cw, hcw⟩ := hSw
     obtain ⟨f₁, f₂, hf1i, hf2i, hf1m, hf2m, h12d, hfw⟩ := hpre1 w cw hw hcw
     exact hkill f₁ f₂ hf1i hf2i hf1m hf2m h12d
       (fun T hTX hT3 => by rcases hT3_vw T hTX hT3 with hvT | hwT; exact Or.inr ⟨v, hvT, by change 2 ≤ (B_bad ∩ F13 L c3 v).card; omega⟩; exact Or.inl ⟨w, mem_inter.mpr ⟨hwT, (mem_inter.mp hw).1⟩, hfw ▸ (mem_sdiff.mp hcw).2⟩)
       (Or.inr ⟨v, (mem_inter.mp hv).2, hv_imm3⟩)
   · have hw_imm3 : 3 ≤ (B_bad ∩ F13 L c3 w).card := by have := hBbad_lb w hw; rw [not_nonempty_iff_eq_empty.mp hSw, card_empty] at this; omega
     obtain ⟨f₁, f₂, hf1i, hf2i, hf1m, hf2m, h12d, _⟩ := a0_3C_step12 hL hmax hb6 hN2c hS12_le3 hdisj12 hdeg2 F1 F2 ∅ (fun _ => 0) (empty_subset _) (by simp) (by simp) hF2c (by
       rw [sdiff_empty, image_empty, sdiff_empty]
       exact a0_3C_mk_f1' hL hmax hb6 (N1 := N a₁) (N2 := N a₂) hdeg1 F1 (N a₁) Subset.rfl inter_subset_left (by
         rcases hd1_or with hd6 | hd8
         · rw [if_pos hd6] at hF1c; exact Or.inl ⟨by omega, by omega⟩
         · rw [if_neg (by omega)] at hF1c; exact Or.inr (Or.inr ⟨by omega, by omega⟩)))
     exact hkill f₁ f₂ hf1i hf2i hf1m hf2m h12d
       (fun T hTX hT3 => by rcases hT3_vw T hTX hT3 with hvT | hwT; exact Or.inr ⟨v, hvT, by change 2 ≤ (B_bad ∩ F13 L c3 v).card; omega⟩; exact Or.inr ⟨w, hwT, by change 2 ≤ (B_bad ∩ F13 L c3 w).card; omega⟩)
       (Or.inr ⟨v, (mem_inter.mp hv).2, hv_imm3⟩)
 by_cases h2safe : ∃ c₁ ∈ S₁, ∃ c₂ ∈ S₂, c₁ ≠ c₂
 · obtain ⟨c₁, hc1, c₂, hc2, hc12ne⟩ := h2safe
   have hc1' := hc1; have hc2' := hc2; rw [mem_sdiff, mem_inter] at hc1' hc2'
   let P : Block := {v₁, v₂}
   let fp : Fin 13 → Fin 13 := fun u => if u = v₁ then c₁ else c₂
   have hPsub : P ⊆ N a₁ ∩ X := insert_subset hv1 (singleton_subset_iff.mpr hv2')
   have hfpi : Set.InjOn fp (P : Set (Fin 13)) := fun x hx y hy heq => by
     rw [mem_coe, mem_insert, mem_singleton] at hx hy; dsimp only [fp] at heq
     rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
     · rfl
     · rw [if_pos rfl, if_neg hv12.symm] at heq; exact (hc12ne heq).elim
     · rw [if_neg hv12.symm, if_pos rfl] at heq; exact (hc12ne heq.symm).elim
     · rfl
   have hfpm : ∀ u ∈ P, fp u ∈ F1 ∧ fp u ∉ U3 L c3 u := fun u hu => by
     rw [mem_insert, mem_singleton] at hu; dsimp only [fp]
     rcases hu with rfl | rfl; rw [if_pos rfl]; exact ⟨hc1'.1.1, mem_F13.mp hc1'.1.2⟩
     rw [if_neg hv12.symm]; exact ⟨hc2'.1.1, mem_F13.mp hc2'.1.2⟩
   obtain ⟨f₁, f₂, hf1i, hf2i, hf1m, hf2m, h12d, hfp⟩ := a0_3C_step12 hL hmax hb6 hN2c hS12_le3 hdisj12 hdeg2 F1 F2 P fp hPsub hfpi hfpm hF2c (by
     have hFc : F1.card - 2 ≤ (F1 \ P.image fp).card := by
       rw [card_sdiff]; have := (card_le_card (inter_subset_left (s₁ := P.image fp) (s₂ := F1))).trans (card_image_le.trans (by rw [card_pair hv12])); omega
     have hRc : (N a₁ \ P).card = (N a₁).card - 2 := by
       rw [card_sdiff, inter_eq_left.mpr (hPsub.trans inter_subset_left), card_pair hv12]
     rcases hd1_or with hd6 | hd8
     · rw [if_pos hd6] at hF1c hS12_bounds hD1_bound
       have hS12_2 : (N a₁ ∩ N a₂).card = 2 := by omega
       have hdisj_sum : (N a₁ ∩ N a₂).card + (N a₁ ∩ N a₃).card ≤ (N a₁).card := by
         rw [← card_union_of_disjoint hdisj12]; exact card_le_card (union_subset inter_subset_left inter_subset_left)
       have hReq : N a₁ \ P = N a₁ ∩ N a₂ := eq_of_subset_of_card_le
         (fun u hu => by rw [mem_sdiff] at hu; exact mem_inter.mpr ⟨hu.1, by
           by_contra hn2
           have hn3 : u ∉ N a₃ := fun h3 => by
             have hPeq : P = N a₁ ∩ X := eq_of_subset_of_card_le hPsub (by rw [card_pair hv12]; change (N a₁ ∩ N a₃).card ≤ 2; omega)
             exact hu.2 (hPeq.symm ▸ mem_inter.mpr ⟨hu.1, h3⟩)
           have huD1 : u ∈ N a₁ \ (N a₂ ∪ N a₃) := mem_sdiff.mpr ⟨hu.1, by simp [hn2, hn3]⟩
           exact notMem_empty u ((card_eq_zero.mp (Nat.le_zero.mp hD1_bound)) ▸ huD1)⟩) (by omega)
       obtain ⟨u₁, u₂, _, hSeq⟩ := card_eq_two.mp hS12_2
       obtain ⟨f, hfi, hfm⟩ := hall_color_star (N a₁ \ P) (F1 \ P.image fp) (U3 L c3) (by
         intro T hTR hTne
         have hT2 : T.card ≤ 2 := (card_le_card hTR).trans (by omega)
         by_cases ht2 : T.card = 2
         · have hTeq : T = {u₁, u₂} := by rw [← hSeq, ← hReq]; exact eq_of_subset_of_card_le hTR (by omega)
           have hsub : (F1 \ P.image fp).filter (fun γ => ∀ u ∈ T, γ ∈ U3 L c3 u) ⊆ F1 ∩ U3 L c3 u₁ ∩ U3 L c3 u₂ := fun γ hγ => by
             rw [mem_filter, mem_sdiff] at hγ
             exact mem_inter.mpr ⟨mem_inter.mpr ⟨hγ.1.1, hγ.2 u₁ (hTeq.symm ▸ mem_insert_self _ _)⟩, hγ.2 u₂ (hTeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))⟩
           have hle4 := (card_le_card hsub).trans (hQ4 hd6 u₁ u₂ hSeq); omega
         · have ht1 : T.card = 1 := by have := card_pos.mpr hTne; omega
           obtain ⟨u, rfl⟩ := card_eq_one.mp ht1
           have hle5 : ((F1 \ P.image fp).filter (fun γ => ∀ x ∈ ({u} : Block), γ ∈ U3 L c3 x)).card ≤ 5 :=
             (card_le_card (show ((F1 \ P.image fp).filter (fun γ => ∀ x ∈ ({u} : Block), γ ∈ U3 L c3 x)) ⊆ U3 L c3 u from
               fun γ hγ => (mem_filter.mp hγ).2 u (mem_singleton_self u))).trans
               ((card_U3_eq hb6.1 u).le.trans (hdeg1 u (mem_sdiff.mp (hTR (mem_singleton_self u))).1))
           omega)
       exact ⟨f, hfi, hfm, fun h3 => by omega⟩
     · rw [if_neg (by omega)] at hF1c
       exact a0_3C_mk_f1' hL hmax hb6 (N1 := N a₁) (N2 := N a₂) hdeg1 (F1 \ P.image fp) (N a₁ \ P) sdiff_subset
         (fun u hu => mem_sdiff.mpr ⟨(mem_inter.mp hu).1, fun h => disjoint_left.mp hdisj12 hu (hPsub h)⟩) (Or.inl ⟨by omega, by omega⟩))
   have hf1v1 : f₁ v₁ = c₁ := by have := hfp v₁ (mem_insert_self v₁ {v₂}); dsimp only [fp] at this; rw [if_pos rfl] at this; exact this
   have hf1v2 : f₁ v₂ = c₂ := by have := hfp v₂ (mem_insert_of_mem (mem_singleton_self v₂)); dsimp only [fp] at this; rw [if_neg hv12.symm] at this; exact this
   exact hkill f₁ f₂ hf1i hf2i hf1m hf2m h12d
     (fun T hTX hT3 => by rcases hT3_hit T hTX hT3 with hv1T | hv2T; exact Or.inl ⟨v₁, mem_inter.mpr ⟨hv1T, (mem_inter.mp hv1).1⟩, hf1v1 ▸ hc1'.2⟩; exact Or.inl ⟨v₂, mem_inter.mpr ⟨hv2T, (mem_inter.mp hv2').1⟩, hf1v2 ▸ hc2'.2⟩)
     (Or.inl ⟨v₁, mem_inter.mpr ⟨(mem_inter.mp hv1).2, (mem_inter.mp hv1).1⟩, hf1v1 ▸ hc1'.2⟩)
 · by_cases hS1ne : S₁.Nonempty
   · by_cases hS2ne : S₂.Nonempty
     · obtain ⟨c₁, hc1⟩ := hS1ne; obtain ⟨c₂, hc2⟩ := hS2ne
       have hS1_eq : S₁ = {c₁} := by ext x; simp only [mem_singleton]; exact ⟨fun hx => by by_contra hne; exact h2safe ⟨x, hx, c₂, hc2, fun h => hne (h.trans (by by_contra hne2; exact h2safe ⟨c₁, hc1, c₂, hc2, fun h' => hne2 h'.symm⟩))⟩, fun h => h ▸ hc1⟩
       have hS2_eq : S₂ = {c₂} := by ext x; simp only [mem_singleton]; exact ⟨fun hx => by by_contra hne; exact h2safe ⟨c₁, hc1, x, hx, fun h => hne (h.symm.trans (by by_contra hne2; exact h2safe ⟨c₁, hc1, c₂, hc2, hne2⟩))⟩, fun h => h ▸ hc2⟩
       have hv1_imm2 : 2 ≤ (B_bad ∩ F13 L c3 v₁).card := by have := hBbad_lb v₁ hv1; rw [show (F1 ∩ F13 L c3 v₁) \ B_bad = S₁ from rfl, hS1_eq, card_singleton] at this; omega
       have hv2_imm2 : 2 ≤ (B_bad ∩ F13 L c3 v₂).card := by have := hBbad_lb v₂ hv2'; rw [show (F1 ∩ F13 L c3 v₂) \ B_bad = S₂ from rfl, hS2_eq, card_singleton] at this; omega
       obtain ⟨f₁, f₂, hf1i, hf2i, hf1m, hf2m, h12d, hfv1⟩ := hpre1 v₁ c₁ hv1 hc1
       exact hkill f₁ f₂ hf1i hf2i hf1m hf2m h12d
         (fun T hTX hT3 => by rcases hT3_hit T hTX hT3 with hv1T | hv2T; exact Or.inr ⟨v₁, hv1T, hv1_imm2⟩; exact Or.inr ⟨v₂, hv2T, hv2_imm2⟩)
         (Or.inl ⟨v₁, mem_inter.mpr ⟨(mem_inter.mp hv1).2, (mem_inter.mp hv1).1⟩, hfv1 ▸ (mem_sdiff.mp hc1).2⟩)
     · exact hsolve_empty v₂ v₁ hv12.symm hv2' hv1 (not_nonempty_iff_eq_empty.mp hS2ne)
   · exact hsolve_empty v₁ v₂ hv12 hv1 hv2' (not_nonempty_iff_eq_empty.mp hS1ne)
lemma case_H9_3_a0_3C {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
   (hdeg_bal : ∀ v : Fin 13, 2 * deg (L3 L) v + deg (S'.filter (fun b => b.card = 2)) v ≤ 12)
   (hH9_deg : ∀ v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v),
     6 ≤ deg (S'.filter (fun b => b.card = 2)) v ∧ deg (L3 L) v ≤ 3)
   (hedge : ∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ S'.filter (fun b => b.card = 2) →
     (u ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) ∨
       v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)) ∧
     ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
     ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ (S'.filter (fun b => b.card = 2)).card))
   {a₁ a₂ a₃ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hH9_eq : (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) = {a₁, a₂, a₃})
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   (hall3 : ∀ b ∈ L3 L, b.card = 3)
   (hZ0 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 0)
   (hGin3 : ((S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)).card = 3)
   (hd1_or : deg (S'.filter (fun b => b.card = 2)) a₁ = 6 ∨ deg (S'.filter (fun b => b.card = 2)) a₁ = 8)
   (hd2_6 : deg (S'.filter (fun b => b.card = 2)) a₂ = 6) (hd3_6 : deg (S'.filter (fun b => b.card = 2)) a₃ = 6) : False := by
 obtain ⟨hGin_sub, _, _, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2); set H9 : Block := {a₁, a₂, a₃}; set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2); set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 have h1H : a₁ ∈ H9 := by simp [H9]
 have h2H : a₂ ∈ H9 := by simp [H9]
 have h3H : a₃ ∈ H9 := by simp [H9]
 have hd1 := hH9_deg a₁ (hH9_eq.symm ▸ h1H); have hd2 := hH9_deg a₂ (hH9_eq.symm ▸ h2H); have hd3 := hH9_deg a₃ (hH9_eq.symm ▸ h3H)
 have hdin : deg G_in a₁ = 2 ∧ deg G_in a₂ = 2 ∧ deg G_in a₃ = 2 := by
   have hle2 : ∀ a ∈ H9, deg G_in a ≤ 2 := fun a ha => by
     have hsub : inc G_in a ⊆ (H9.erase a).image (fun q => ({a, q} : Block)) := fun e he => by
       rw [inc, mem_filter] at he; obtain ⟨q, hqa, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp (mem_filter.mp he.1).1).2 he.2
       have heH : ({a, q} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {a, q}) (s₂ := H9)) (by rw [(mem_filter.mp he.1).2, card_pair hqa.symm])).symm ▸ inter_subset_right
       exact mem_image.mpr ⟨q, mem_erase.mpr ⟨hqa, heH (mem_insert_of_mem (mem_singleton_self q))⟩, rfl⟩
     have hc3 : H9.card = 3 := by rw [card_insert_of_notMem, card_pair ha23]; simp [ha12, ha13]
     exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem ha, hc3]))
   have := hle2 a₁ h1H; have := hle2 a₂ h2H; have := hle2 a₃ h3H; omega
 have hN1c : (N a₁).card = deg G' a₁ - 2 := by have := hN_card a₁ h1H; omega
 have hN2c : (N a₂).card = 4 := by have := hN_card a₂ h2H; omega
 have hN3c : (N a₃).card = 4 := by have := hN_card a₃ h3H; omega
 have hdisj : Disjoint (N a₃ ∩ N a₁) (N a₃ ∩ N a₂) := by
   rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2
   rw [card_eq_zero] at hZ0; exact notMem_empty u (hZ0 ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1.2, h2.2⟩, h1.1⟩)
 have hdisj12 : Disjoint (N a₁ ∩ N a₂) (N a₁ ∩ N a₃) := by
   rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2
   rw [card_eq_zero] at hZ0; exact notMem_empty u (hZ0 ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1.1, h1.2⟩, h2.2⟩)
 have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N a₁ then 1 else 0) + (if u ∈ N a₂ then 1 else 0) + (if u ∈ N a₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hD2 := h9_3_D_empty_perm a₂ a₁ a₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₂ h2H (by omega) u hu)
 have hD3 := h9_3_D_empty_perm a₃ a₁ a₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₃ h3H (by omega) u hu)
 have hvenn := three_set_venn (N a₁) (N a₂) (N a₃); rw [← hZ_eq, hZ0] at hvenn
 have hD1_bound : (N a₁ \ (N a₂ ∪ N a₃)).card ≤ if deg G' a₁ = 6 then 0 else 2 := by
   rcases hd1_or with hd6 | hd8
   · rw [if_pos hd6]; have := h9_3_D_empty_perm a₁ a₂ a₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt (fun u hu => hno_deg1 a₁ h1H (by omega) u hu); omega
   · rw [if_neg (by omega)]; have hG17 : G'.card = 17 := by omega
     have hsub : N a₁ \ (N a₂ ∪ N a₃) ⊆ univ.filter (fun v => deg G' v % 2 = 1) := fun u hu => by
       rw [mem_sdiff, mem_union, not_or] at hu; have hd := (hdegU_le3 u (mem_filter.mp hu.1).1).2
       rw [if_pos hu.1, if_neg hu.2.1, if_neg hu.2.2] at hd; exact mem_filter.mpr ⟨mem_univ u, by omega⟩
     exact (card_le_card hsub).trans (by omega)
 have hS12_bounds : 2 ≤ (N a₁ ∩ N a₂).card ∧ (N a₁ ∩ N a₂).card ≤ (if deg G' a₁ = 6 then 2 else 3) ∧ 2 ≤ (N a₁ ∩ N a₃).card := by
   rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hD1_bound ⊢; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hD1_bound ⊢] <;> omega
 have hdeg5N : ∀ h ∈ H9, ∀ u ∈ N h, deg (L3 L) u ≤ 5 := fun h _ u hu => by
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{h, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
   have := hdeg_bal u; omega
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
 have hU1_c : (U3 L c3 a₁).card ≤ if deg G' a₁ = 6 then 3 else 2 := by
   rw [card_U3_eq hb6.1]; rcases hd1_or with hd6 | hd8; rw [if_pos hd6]; exact hd1.2; rw [if_neg (by omega)]; have := hdeg_bal a₁; omega
 have hU2_3 : (U3 L c3 a₂).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans hd2.2
 have hU3_3 : (U3 L c3 a₃).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans hd3.2
 have hS12_le3 : (N a₁ ∩ N a₂).card ≤ 3 := by rcases hd1_or with hd6 | hd8 <;> [simp only [hd6, ↓reduceIte] at hS12_bounds; simp only [show ¬ deg G' a₁ = 6 by omega, ↓reduceIte] at hS12_bounds] <;> omega
 by_cases hB0_9 : 9 ≤ ((F13 L c3 a₃).filter (fun γ => 2 ≤ ((N a₃).filter (fun u => γ ∈ U3 L c3 u)).card)).card
 · exact a0_3C_subA hL hmax hS'L hnot ha12 ha13 ha23 hG'_hit hb6 hGin_sub hd1_or hU1_c hU2_3 hU3_3 hN1c hN2c hN3c hS12_le3 hdisj hdisj12
     (fun u hu => hdeg5N a₁ h1H u hu) (fun u hu => hdeg5N a₂ h2H u hu) (fun u hu => hdeg5N a₃ h3H u hu) hB0_9
 · exact a0_3C_subB hL hmax hS'L hnot ha12 ha13 ha23 hG'_hit hb6 hGin_sub hd1_or hU1_c hU2_3 hU3_3 hN1c hN2c hN3c hD1_bound hS12_bounds hdisj hdisj12
     (fun u hu => hdeg5N a₁ h1H u hu) (fun u hu => hdeg5N a₂ h2H u hu) (fun u hu => hdeg5N a₃ h3H u hu)
     (by change ((F13 L c3 a₃).filter (fun γ => 2 ≤ ((N a₃).filter (fun u => γ ∈ U3 L c3 u)).card)).card ≤ 8; omega)
private lemma case_H9_3_a0_P3 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
   (hdeg_bal : ∀ v : Fin 13, 2 * deg (L3 L) v + deg (S'.filter (fun b => b.card = 2)) v ≤ 12)
   (hH9_deg : ∀ v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v),
     6 ≤ deg (S'.filter (fun b => b.card = 2)) v ∧ deg (L3 L) v ≤ 3)
   (hedge : ∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ S'.filter (fun b => b.card = 2) →
     (u ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) ∨
       v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)) ∧
     ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
     ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ (S'.filter (fun b => b.card = 2)).card))
   {b₂ b₁ b₃ : Fin 13} (hb21 : b₂ ≠ b₁) (hb23 : b₂ ≠ b₃) (hb13 : b₁ ≠ b₃)
   (hH9_eq : (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) = {b₂, b₁, b₃})
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), b₂ ∈ e ∨ b₁ ∈ e ∨ b₃ ∈ e)
   (hall3 : ∀ b ∈ L3 L, b.card = 3)
   (hZ0 : ((univ \ ({b₂, b₁, b₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 0)
   (hGeq : (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({b₂, b₁, b₃} : Block)).card = 2) = {{b₂, b₁}, {b₂, b₃}})
   (hdc : (deg (S'.filter (fun b => b.card = 2)) b₂ = 6 ∧ deg (S'.filter (fun b => b.card = 2)) b₁ = 6 ∧ deg (S'.filter (fun b => b.card = 2)) b₃ = 6) ∨
     (deg (S'.filter (fun b => b.card = 2)) b₂ = 8 ∧ deg (S'.filter (fun b => b.card = 2)) b₁ = 6 ∧ deg (S'.filter (fun b => b.card = 2)) b₃ = 6) ∨
     (deg (S'.filter (fun b => b.card = 2)) b₂ = 6 ∧ deg (S'.filter (fun b => b.card = 2)) b₁ = 8 ∧ deg (S'.filter (fun b => b.card = 2)) b₃ = 6)) : False := by
 obtain ⟨_, _, hE2_le18, hG'_le_E2, hodd_le, hsumG, _, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge hb21 hb23 hb13 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {b₂, b₁, b₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 have hb2H : b₂ ∈ H9 := by simp [H9]
 have hb1H : b₁ ∈ H9 := by simp [H9]
 have hb3H : b₃ ∈ H9 := by simp [H9]
 have hne_pair : ({b₂, b₁} : Block) ≠ {b₂, b₃} := fun h => hb13 (by have := h ▸ mem_insert_of_mem (mem_singleton_self b₁); simp [hb21.symm] at this; exact this)
 have hGin2 : G_in.card = 2 := by rw [hGeq, card_pair hne_pair]
 have hdin2 : deg G_in b₂ = 2 := by
   have : inc G_in b₂ = {{b₂, b₁}, {b₂, b₃}} := by ext e; simp only [inc, hGeq, mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]; rintro (rfl | rfl) <;> simp
   rw [deg, this, card_pair hne_pair]
 have hdin1 : deg G_in b₁ = 1 := by
   have : inc G_in b₁ = {{b₂, b₁}} := by ext e; simp only [inc, hGeq, mem_filter, mem_insert, mem_singleton]; exact ⟨fun ⟨he, hm⟩ => by rcases he with rfl | rfl; rfl; simp [hb21.symm, hb13] at hm, fun h => ⟨Or.inl h, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
   rw [deg, this, card_singleton]
 have hdin3 : deg G_in b₃ = 1 := by
   have : inc G_in b₃ = {{b₂, b₃}} := by ext e; simp only [inc, hGeq, mem_filter, mem_insert, mem_singleton]; exact ⟨fun ⟨he, hm⟩ => by rcases he with rfl | rfl; simp [hb23.symm, hb13.symm] at hm; rfl, fun h => ⟨Or.inr h, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
   rw [deg, this, card_singleton]
 have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N b₂ then 1 else 0) + (if u ∈ N b₁ then 1 else 0) + (if u ∈ N b₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hD_of_18 : G'.card = 18 → ∀ x y z : Fin 13, (∀ u ∈ U, deg G' u = (if u ∈ N x then 1 else 0) + (if u ∈ N y then 1 else 0) + (if u ∈ N z then 1 else 0)) → (N x \ (N y ∪ N z)).card = 0 := fun h18 x y z hpt => by
   rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu; rw [mem_sdiff, mem_union, not_or] at hu
   have hd := hpt u (mem_filter.mp hu.1).1; rw [if_pos hu.1, if_neg hu.2.1, if_neg hu.2.2] at hd
   have : 1 ≤ (univ.filter (fun v : Fin 13 => deg G' v % 2 = 1)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, by omega⟩⟩; omega
 have hD2 : (N b₂ \ (N b₁ ∪ N b₃)).card = 0 := by
   rcases hdc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
   · exact h9_3_D_empty_perm b₂ b₁ b₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt (fun u hu => hno_deg1 b₂ hb2H (by omega) u hu)
   · exact hD_of_18 (by omega) b₂ b₁ b₃ hU_pt
   · exact hD_of_18 (by omega) b₂ b₁ b₃ hU_pt
 have hD1 : (N b₁ \ (N b₂ ∪ N b₃)).card = 0 := by
   rcases hdc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
   · exact h9_3_D_empty_perm b₁ b₂ b₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 b₁ hb1H (by omega) u hu)
   · exact hD_of_18 (by omega) b₁ b₂ b₃ (fun u hu => by have := hU_pt u hu; omega)
   · exact hD_of_18 (by omega) b₁ b₂ b₃ (fun u hu => by have := hU_pt u hu; omega)
 have hD3 : (N b₃ \ (N b₂ ∪ N b₁)).card = 0 := by
   rcases hdc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
   · exact h9_3_D_empty_perm b₃ b₂ b₁ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 b₃ hb3H (by omega) u hu)
   · exact hD_of_18 (by omega) b₃ b₂ b₁ (fun u hu => by have := hU_pt u hu; omega)
   · exact hD_of_18 (by omega) b₃ b₂ b₁ (fun u hu => by have := hU_pt u hu; omega)
 have hNb2 := hN_card b₂ hb2H; have hNb1 := hN_card b₁ hb1H; have hNb3 := hN_card b₃ hb3H
 have hvenn := three_set_venn (N b₂) (N b₁) (N b₃); rw [← hZ_eq, hZ0] at hvenn
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by rcases hdc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega : 8 ≤ (E2 L).card)
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 have hU2_3 : (U3 L c3 b₂).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg b₂ (hH9_eq.symm ▸ hb2H)).2
 have hU1_3 : (U3 L c3 b₁).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg b₁ (hH9_eq.symm ▸ hb1H)).2
 have hU3_3 : (U3 L c3 b₃).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg b₃ (hH9_eq.symm ▸ hb3H)).2
 obtain ⟨c12, h12a, h12b⟩ := hpick2 (U3 L c3 b₂) (U3 L c3 b₁) (by omega)
 obtain ⟨c13, h13a', h13b⟩ := hpick2 (insert c12 (U3 L c3 b₂)) (U3 L c3 b₃) (by have := card_insert_le c12 (U3 L c3 b₂); omega)
 rw [mem_insert, not_or] at h13a'
 let cIn : Block → Fin 13 := fun e => if e = {b₂, b₁} then c12 else c13
 have hF_sdiff_ge : ∀ a : Fin 13, (F13 L c3 a).card - deg G_in a ≤ (F13 L c3 a \ (inc G_in a).image cIn).card := fun a => by
   rw [card_sdiff]; have hle := (card_le_card (inter_subset_left (s₁ := (inc G_in a).image cIn) (s₂ := F13 L c3 a))).trans card_image_le; dsimp only [deg]; omega
 refine case_H9_3_a0_3B hL hmax hS'L hnot hdeg_bal hb21 hb23 hb13 hG'_hit hb6 (cIn := cIn) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · intro a ha b hb hne _; change a ∈ G_in at ha; change b ∈ G_in at hb; rw [hGeq, mem_insert, mem_singleton] at ha hb
   dsimp only [cIn]; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
   · exact (hne rfl).elim
   · rw [if_pos rfl, if_neg hne_pair.symm]; exact (Ne.symm h13a'.1)
   · rw [if_neg hne_pair.symm, if_pos rfl]; exact h13a'.1
   · exact (hne rfl).elim
 · intro e he v hv; change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; dsimp only [cIn]
   rcases he with rfl | rfl
   · rw [if_pos rfl]; rw [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl; exact h12a; exact h12b
   · rw [if_neg hne_pair.symm]; rw [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl; exact h13a'.2; exact h13b
 · rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2
   exact notMem_empty u ((card_eq_zero.mp hZ0) ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1.2, h2.2⟩, h1.1⟩)
 · change (N b₃).card = 5; rcases hdc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
 · change 9 ≤ (F13 L c3 b₃ \ (inc G_in b₃).image cIn).card; have := hF_sdiff_ge b₃; have := card_F13_eq hb6.1 b₃; have := card_U3_eq hb6.1 b₃; omega
 · change (N b₂ ∩ N b₃).Nonempty; exact card_pos.mp (by rcases hdc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
 · change 8 ≤ (F13 L c3 b₂ \ (inc G_in b₂).image cIn).card; have := hF_sdiff_ge b₂; have := card_F13_eq hb6.1 b₂; have := card_U3_eq hb6.1 b₂; omega
 · change (N b₂).card ≤ (F13 L c3 b₂ \ (inc G_in b₂).image cIn).card; have := hF_sdiff_ge b₂; have := card_F13_eq hb6.1 b₂; have := hdeg_bal b₂
   rcases hdc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
 · change 9 ≤ (F13 L c3 b₂ \ (inc G_in b₂).image cIn).card ∨ (N b₂).card ≤ 6; have := hF_sdiff_ge b₂; have := card_F13_eq hb6.1 b₂; have := hdeg_bal b₂
   rcases hdc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩; exact Or.inr (by omega); exact Or.inl (by omega); exact Or.inr (by omega)
 · change (10 ≤ (F13 L c3 b₁ \ (inc G_in b₁).image cIn).card ∧ (N b₁).card ≤ (F13 L c3 b₁ \ (inc G_in b₁).image cIn).card) ∨
       (9 ≤ (F13 L c3 b₁ \ (inc G_in b₁).image cIn).card ∧ (N b₁).card ≤ 6 ∧ (N b₁ ∩ N b₂).card ≤ 4)
   have := hF_sdiff_ge b₁; have := card_F13_eq hb6.1 b₁; have := hdeg_bal b₁
   rcases hdc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
   · exact Or.inr ⟨by omega, by omega, by rw [inter_comm]; omega⟩
   · exact Or.inr ⟨by omega, by omega, by rw [inter_comm]; omega⟩
   · exact Or.inl ⟨by omega, by omega⟩
private lemma case_H9_3_a0_K3_8 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
   (hdeg_bal : ∀ v : Fin 13, 2 * deg (L3 L) v + deg (S'.filter (fun b => b.card = 2)) v ≤ 12)
   (hH9_deg : ∀ v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v),
     6 ≤ deg (S'.filter (fun b => b.card = 2)) v ∧ deg (L3 L) v ≤ 3)
   (hedge : ∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ S'.filter (fun b => b.card = 2) →
     (u ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) ∨
       v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)) ∧
     ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
     ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ (S'.filter (fun b => b.card = 2)).card))
   {a₁ a₂ a₃ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hH9_eq : (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) = {a₁, a₂, a₃})
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   (hall3 : ∀ b ∈ L3 L, b.card = 3)
   (hZ0 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 0)
   (hGin3 : ((S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)).card = 3)
   (hda1 : deg (S'.filter (fun b => b.card = 2)) a₁ = 6)
   (hda2 : deg (S'.filter (fun b => b.card = 2)) a₂ = 7)
   (hda3 : deg (S'.filter (fun b => b.card = 2)) a₃ = 7) : False := by
 obtain ⟨hGin_sub, _, _, hG'_le_E2, _, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {a₁, a₂, a₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 have ha1H : a₁ ∈ H9 := by simp [H9]
 have ha2H : a₂ ∈ H9 := by simp [H9]
 have ha3H : a₃ ∈ H9 := by simp [H9]
 have hdin : deg G_in a₁ = 2 ∧ deg G_in a₂ = 2 ∧ deg G_in a₃ = 2 := by
   have hle2 : ∀ a ∈ H9, deg G_in a ≤ 2 := fun a ha => by
     have hsub : inc G_in a ⊆ (H9.erase a).image (fun q => ({a, q} : Block)) := fun e he => by
       rw [inc, mem_filter] at he; obtain ⟨q, hqa, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp (mem_filter.mp he.1).1).2 he.2
       have heH : ({a, q} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {a, q}) (s₂ := H9)) (by rw [(mem_filter.mp he.1).2, card_pair hqa.symm])).symm ▸ inter_subset_right
       exact mem_image.mpr ⟨q, mem_erase.mpr ⟨hqa, heH (mem_insert_of_mem (mem_singleton_self q))⟩, rfl⟩
     have hc3 : H9.card = 3 := by rw [card_insert_of_notMem, card_pair ha23]; simp [ha12, ha13]
     exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem ha, hc3]))
   have := hle2 a₁ ha1H; have := hle2 a₂ ha2H; have := hle2 a₃ ha3H; omega
 have hNa1 := hN_card a₁ ha1H; have hNa2 := hN_card a₂ ha2H; have hNa3 := hN_card a₃ ha3H
 have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N a₁ then 1 else 0) + (if u ∈ N a₂ then 1 else 0) + (if u ∈ N a₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hDa1 := h9_3_D_empty_perm a₁ a₂ a₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt (fun u hu => hno_deg1 a₁ ha1H (by omega) u hu)
 have hDa2 := h9_3_D_empty_perm a₂ a₁ a₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₂ ha2H (by omega) u hu)
 have hDa3 := h9_3_D_empty_perm a₃ a₁ a₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₃ ha3H (by omega) u hu)
 have hva := three_set_venn (N a₁) (N a₂) (N a₃); rw [← hZ_eq, hZ0] at hva
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 have hU1 : (U3 L c3 a₁).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg a₁ (hH9_eq.symm ▸ ha1H)).2
 have hU2 : (U3 L c3 a₂).card ≤ 2 := by rw [card_U3_eq hb6.1]; have := hdeg_bal a₂; omega
 have hU3 : (U3 L c3 a₃).card ≤ 2 := by rw [card_U3_eq hb6.1]; have := hdeg_bal a₃; omega
 obtain ⟨c12, h12a, h12b⟩ := hpick2 (U3 L c3 a₁) (U3 L c3 a₂) (by omega)
 obtain ⟨c13, h13a', h13b⟩ := hpick2 (insert c12 (U3 L c3 a₁)) (U3 L c3 a₃) (by have := card_insert_le c12 (U3 L c3 a₁); omega)
 rw [mem_insert, not_or] at h13a'
 obtain ⟨c23, h23a', h23b⟩ := hpick2 (insert c12 (insert c13 (U3 L c3 a₂))) (U3 L c3 a₃) (by have := (card_insert_le c12 (insert c13 (U3 L c3 a₂))).trans (Nat.succ_le_succ (card_insert_le c13 (U3 L c3 a₂))); omega)
 rw [mem_insert, not_or, mem_insert, not_or] at h23a'
 have hcIn_all := mk_cIn_of_three ha12 ha13 ha23 hGin_sub (Ne.symm h13a'.1) (Ne.symm h23a'.1) (Ne.symm h23a'.2.1) ⟨h12a, h12b⟩ ⟨h13a'.2, h13b⟩ ⟨h23a'.2.2, h23b⟩
 let cIn : Block → Fin 13 := fun e => if e = {a₁, a₂} then c12 else if e = {a₁, a₃} then c13 else c23
 have hF_sdiff_ge : ∀ a : Fin 13, (F13 L c3 a).card - deg G_in a ≤ (F13 L c3 a \ (inc G_in a).image cIn).card := fun a => by
   rw [card_sdiff]; have hle := (card_le_card (inter_subset_left (s₁ := (inc G_in a).image cIn) (s₂ := F13 L c3 a))).trans card_image_le; dsimp only [deg]; omega
 refine case_H9_3_a0_3B hL hmax hS'L hnot hdeg_bal ha12 ha13 ha23 hG'_hit hb6 (cIn := cIn) hcIn_all.1 hcIn_all.2.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2
   exact notMem_empty u ((card_eq_zero.mp hZ0) ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1.2, h2.2⟩, h1.1⟩)
 · change (N a₃).card = 5; omega
 · change 9 ≤ (F13 L c3 a₃ \ (inc G_in a₃).image cIn).card; have := hF_sdiff_ge a₃; have := card_F13_eq hb6.1 a₃; have := hdeg_bal a₃; omega
 · change (N a₁ ∩ N a₃).Nonempty; exact card_pos.mp (by omega)
 · change 8 ≤ (F13 L c3 a₁ \ (inc G_in a₁).image cIn).card; have := hF_sdiff_ge a₁; have := card_F13_eq hb6.1 a₁; have := card_U3_eq hb6.1 a₁; omega
 · change (N a₁).card ≤ (F13 L c3 a₁ \ (inc G_in a₁).image cIn).card; have := hF_sdiff_ge a₁; have := card_F13_eq hb6.1 a₁; have := card_U3_eq hb6.1 a₁; omega
 · change 9 ≤ (F13 L c3 a₁ \ (inc G_in a₁).image cIn).card ∨ (N a₁).card ≤ 6; exact Or.inr (by omega)
 · change (10 ≤ (F13 L c3 a₂ \ (inc G_in a₂).image cIn).card ∧ (N a₂).card ≤ (F13 L c3 a₂ \ (inc G_in a₂).image cIn).card) ∨
       (9 ≤ (F13 L c3 a₂ \ (inc G_in a₂).image cIn).card ∧ (N a₂).card ≤ 6 ∧ (N a₂ ∩ N a₁).card ≤ 4)
   have := hF_sdiff_ge a₂; have := card_F13_eq hb6.1 a₂; have := hdeg_bal a₂; exact Or.inr ⟨by omega, by omega, by rw [inter_comm]; omega⟩
lemma case_H9_3_a_eq_0 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hL3 : 20 ≤ (L3 L).card) (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
   (hdeg_bal : ∀ v : Fin 13, 2 * deg (L3 L) v + deg (S'.filter (fun b => b.card = 2)) v ≤ 12)
   (hH9_deg : ∀ v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v),
     6 ≤ deg (S'.filter (fun b => b.card = 2)) v ∧ deg (L3 L) v ≤ 3)
   (hedge : ∀ u v : Fin 13, u ≠ v → ({u, v} : Block) ∈ S'.filter (fun b => b.card = 2) →
     (u ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) ∨
       v ∈ (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v)) ∧
     ¬ (deg S' u = 6 ∧ deg S' v = 9) ∧
     ((deg S' u = 7 ∧ deg S' v = 9) → 15 ≤ (S'.filter (fun b => b.card = 2)).card))
   {h₁ h₂ h₃ : Fin 13} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
   (hH9_eq : (univ : Finset (Fin 13)).filter (fun v => 9 ≤ deg S' v) = {h₁, h₂, h₃})
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e)
   (hall3 : ∀ b ∈ L3 L, b.card = 3)
   (hZ0 : ((univ \ ({h₁, h₂, h₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 0) : False := by
 obtain ⟨hGin_sub, hGin_le3, hE2_le18, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {h₁, h₂, h₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 have h1H : h₁ ∈ H9 := by simp [H9]
 have h2H : h₂ ∈ H9 := by simp [H9]
 have h3H : h₃ ∈ H9 := by simp [H9]
 have hd1 := hH9_deg h₁ (hH9_eq.symm ▸ h1H); have hd2 := hH9_deg h₂ (hH9_eq.symm ▸ h2H); have hd3 := hH9_deg h₃ (hH9_eq.symm ▸ h3H)
 have hperm_hit : ∀ a b c : Fin 13, ({a, b, c} : Block) = H9 → ∀ e ∈ G', a ∈ e ∨ b ∈ e ∨ c ∈ e := fun a b c hH e he => by
   have hr := hG'_hit e he
   have hmem : ∀ x ∈ H9, x = a ∨ x = b ∨ x = c := fun x hx => by rw [← hH] at hx; simpa using hx
   rcases hr with h | h | h
   · rcases hmem h₁ h1H with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
   · rcases hmem h₂ h2H with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
   · rcases hmem h₃ h3H with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
 have hU_pt0 : ∀ u ∈ U, deg G' u = (if u ∈ N h₁ then 1 else 0) + (if u ∈ N h₂ then 1 else 0) + (if u ∈ N h₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hnot_odd_sum : (deg G' h₁ + deg G' h₂ + deg G' h₃) % 2 = 1 → deg G' h₁ ≤ 7 → deg G' h₂ ≤ 7 → deg G' h₃ ≤ 7 → False := fun ho d1 d2 d3 => by
   have hD1 := h9_3_D_empty_perm h₁ h₂ h₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt0 (fun u hu => hno_deg1 h₁ h1H d1 u hu)
   have hD2 := h9_3_D_empty_perm h₂ h₁ h₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt0 u hu; omega) (fun u hu => hno_deg1 h₂ h2H d2 u hu)
   have hD3 := h9_3_D_empty_perm h₃ h₁ h₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt0 u hu; omega) (fun u hu => hno_deg1 h₃ h3H d3 u hu)
   have hvenn := three_set_venn (N h₁) (N h₂) (N h₃); rw [← hZ_eq, hZ0] at hvenn
   have := hN_card h₁ h1H; have := hN_card h₂ h2H; have := hN_card h₃ h3H; omega
 have hev18 : G'.card = 18 → deg G' h₁ % 2 = 0 ∧ deg G' h₂ % 2 = 0 ∧ deg G' h₃ % 2 = 0 := fun h18 => by
   have hev : ∀ x ∈ H9, deg G' x % 2 = 0 := fun x _ => by
     by_contra ho; have : 1 ≤ (univ.filter (fun v : Fin 13 => deg G' v % 2 = 1)).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, by omega⟩⟩; omega
   exact ⟨hev h₁ h1H, hev h₂ h2H, hev h₃ h3H⟩
 rcases (by omega : G_in.card = 0 ∨ G_in.card = 1 ∨ G_in.card = 2 ∨ G_in.card = 3) with h0 | h1 | h2 | h3
 · exact case_H9_3_a0_ein01 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 hZ0 (Or.inl (card_eq_zero.mp h0))
 · obtain ⟨e, he⟩ := card_eq_one.mp h1
   have hem : e ∈ G_in := he.symm ▸ mem_singleton_self e
   rcases hGin_sub e hem with rfl | rfl | rfl
   · exact case_H9_3_a0_ein01 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 hZ0 (Or.inr he)
   · exact case_H9_3_a0_ein01 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h13 h12 h23.symm (by rw [hH9_eq, tperm132]) (hperm_hit h₁ h₃ h₂ (tperm132 _ _ _)) hall3 (by rw [tperm132]; exact hZ0) (Or.inr (by rw [tperm132]; exact he))
   · exact case_H9_3_a0_ein01 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h23 h12.symm h13.symm (by rw [hH9_eq, tperm231]) (hperm_hit h₂ h₃ h₁ (tperm231 _ _ _)) hall3 (by rw [tperm231]; exact hZ0) (Or.inr (by rw [tperm231]; exact he))
 · have hne17 : G'.card ≠ 17 := fun h17 => hnot_odd_sum (by omega) (by omega) (by omega) (by omega)
   have hdispP3 : ∀ (b₂ b₁ b₃ : Fin 13), b₂ ≠ b₁ → b₂ ≠ b₃ → b₁ ≠ b₃ → ({b₂, b₁, b₃} : Block) = H9 → G_in = {{b₂, b₁}, {b₂, b₃}} → False := fun b₂ b₁ b₃ hb21 hb23 hb13 hbH hGeq => by
     have hsum_b : deg G' b₂ + deg G' b₁ + deg G' b₃ = G'.card + 2 := by
       have h1 : ∑ x ∈ H9, deg G' x = deg G' b₂ + deg G' b₁ + deg G' b₃ := by rw [← hbH, sum_insert (by simp [hb21, hb23]), sum_pair hb13]; omega
       have h2' : ∑ x ∈ H9, deg G' x = deg G' h₁ + deg G' h₂ + deg G' h₃ := by rw [sum_insert (by simp [h12, h13]), sum_pair h23]; omega
       omega
     have hdb2 := (hH9_deg b₂ (hH9_eq.symm ▸ hbH ▸ by simp)).1; have hdb1 := (hH9_deg b₁ (hH9_eq.symm ▸ hbH ▸ by simp)).1; have hdb3 := (hH9_deg b₃ (hH9_eq.symm ▸ hbH ▸ by simp)).1
     have hdc : (deg G' b₂ = 6 ∧ deg G' b₁ = 6 ∧ deg G' b₃ = 6) ∨ (deg G' b₂ = 8 ∧ deg G' b₁ = 6 ∧ deg G' b₃ = 6) ∨
         (deg G' b₂ = 6 ∧ deg G' b₁ = 8 ∧ deg G' b₃ = 6) ∨ (deg G' b₂ = 6 ∧ deg G' b₁ = 6 ∧ deg G' b₃ = 8) := by
       by_cases h18 : G'.card = 18
       · have hev : ∀ x ∈ H9, deg G' x % 2 = 0 := fun x _ => by by_contra ho; have : 1 ≤ (univ.filter (fun v : Fin 13 => deg G' v % 2 = 1)).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, by omega⟩⟩; omega
         have := hev b₂ (hbH ▸ by simp); have := hev b₁ (hbH ▸ by simp); have := hev b₃ (hbH ▸ by simp); omega
       · omega
     rcases hdc with h | h | h | h
     · exact case_H9_3_a0_P3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge hb21 hb23 hb13 (hH9_eq.trans hbH.symm) (hperm_hit b₂ b₁ b₃ hbH) hall3 (by rw [hbH]; exact hZ0) (by rw [hbH]; exact hGeq) (Or.inl h)
     · exact case_H9_3_a0_P3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge hb21 hb23 hb13 (hH9_eq.trans hbH.symm) (hperm_hit b₂ b₁ b₃ hbH) hall3 (by rw [hbH]; exact hZ0) (by rw [hbH]; exact hGeq) (Or.inr (Or.inl h))
     · exact case_H9_3_a0_P3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge hb21 hb23 hb13 (hH9_eq.trans hbH.symm) (hperm_hit b₂ b₁ b₃ hbH) hall3 (by rw [hbH]; exact hZ0) (by rw [hbH]; exact hGeq) (Or.inr (Or.inr h))
     · have hbH' : ({b₂, b₃, b₁} : Block) = H9 := by rw [← hbH, tperm132]
       exact case_H9_3_a0_P3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge hb23 hb21 hb13.symm (hH9_eq.trans hbH'.symm) (hperm_hit b₂ b₃ b₁ hbH') hall3 (by rw [hbH']; exact hZ0) (by rw [hbH']; change G_in = _; rw [hGeq, pair_comm]) (Or.inr (Or.inr ⟨h.1, h.2.2, h.2.1⟩))
   have hK3_sub : G_in ⊆ {{h₁, h₂}, {h₁, h₃}, {h₂, h₃}} := fun e he => by rcases hGin_sub e he with rfl | rfl | rfl <;> simp
   have hp12_13 : ({h₁, h₂} : Block) ≠ {h₁, h₃} := fun h => h23 (by have := h ▸ mem_insert_of_mem (mem_singleton_self h₂); simp [h12.symm] at this; exact this)
   have hp12_23 : ({h₁, h₂} : Block) ≠ {h₂, h₃} := fun h => h13 (by have := h ▸ mem_insert_self h₁ {h₂}; simp [h12] at this; exact this)
   have hp13_23 : ({h₁, h₃} : Block) ≠ {h₂, h₃} := fun h => h12 (by have := h ▸ mem_insert_self h₁ {h₃}; simp [h13] at this; exact this)
   have hK3_3 : ({{h₁, h₂}, {h₁, h₃}, {h₂, h₃}} : Space).card = 3 := by rw [card_insert_of_notMem, card_pair hp13_23]; simp [hp12_13, hp12_23]
   obtain ⟨em, hem⟩ := card_pos.mp (by rw [card_sdiff, inter_eq_left.mpr hK3_sub, hK3_3, h2]; omega : 0 < ({{h₁, h₂}, {h₁, h₃}, {h₂, h₃}} \ G_in).card)
   rw [mem_sdiff, mem_insert, mem_insert, mem_singleton] at hem
   have hG_er : G_in = ({{h₁, h₂}, {h₁, h₃}, {h₂, h₃}} : Space).erase em := eq_of_subset_of_card_le
     (fun e he => mem_erase.mpr ⟨fun h => hem.2 (h ▸ he), hK3_sub he⟩)
     (by rw [card_erase_of_mem (by simp only [mem_insert, mem_singleton]; exact hem.1), hK3_3, h2])
   rcases hem.1 with rfl | rfl | rfl
   · exact hdispP3 h₃ h₁ h₂ h13.symm h23.symm h12 (tperm312 _ _ _) (by rw [hG_er]; ext e; simp only [mem_erase, mem_insert, mem_singleton]; exact ⟨by rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl (pair_comm h₁ h₃); exact Or.inr (pair_comm h₂ h₃), by rintro (rfl | rfl); exact ⟨fun h => hp12_13 (h.symm.trans (pair_comm h₃ h₁)), Or.inr (Or.inl (pair_comm h₃ h₁))⟩; exact ⟨fun h => hp12_23 (h.symm.trans (pair_comm h₃ h₂)), Or.inr (Or.inr (pair_comm h₃ h₂))⟩⟩)
   · exact hdispP3 h₂ h₁ h₃ h12.symm h23 h13 (tperm213 _ _ _) (by rw [hG_er]; ext e; simp only [mem_erase, mem_insert, mem_singleton]; exact ⟨by rintro ⟨hne, rfl | rfl | rfl⟩; exact Or.inl (pair_comm h₁ h₂); exact (hne rfl).elim; exact Or.inr rfl, by rintro (rfl | rfl); exact ⟨fun h => hp12_13 ((pair_comm h₂ h₁).symm.trans h), Or.inl (pair_comm h₂ h₁)⟩; exact ⟨hp13_23.symm, Or.inr (Or.inr rfl)⟩⟩)
   · exact hdispP3 h₁ h₂ h₃ h12 h13 h23 rfl (by rw [hG_er]; ext e; simp only [mem_erase, mem_insert, mem_singleton]; exact ⟨by rintro ⟨hne, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact (hne rfl).elim, by rintro (rfl | rfl); exact ⟨hp12_23, Or.inl rfl⟩; exact ⟨hp13_23, Or.inr (Or.inl rfl)⟩⟩)
 · have hne18 : G'.card ≠ 18 := fun h18 => by have := hev18 h18; omega
   have hne16 : G'.card ≠ 16 := fun h16 => hnot_odd_sum (by omega) (by omega) (by omega) (by omega)
   have hrun3C : ∀ (a₁ a₂ a₃ : Fin 13), a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → ({a₁, a₂, a₃} : Block) = H9 →
       (deg G' a₁ = 6 ∨ deg G' a₁ = 8) → deg G' a₂ = 6 → deg G' a₃ = 6 → False := fun a₁ a₂ a₃ ha12 ha13 ha23 haH hda1 hda2 hda3 =>
     case_H9_3_a0_3C hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 (hH9_eq.trans haH.symm)
       (hperm_hit a₁ a₂ a₃ haH) hall3 (by rw [haH]; exact hZ0) (by rw [haH]; exact h3) hda1 hda2 hda3
   have hrun8 : ∀ (a₁ a₂ a₃ : Fin 13), a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → ({a₁, a₂, a₃} : Block) = H9 →
       deg G' a₁ = 6 → deg G' a₂ = 7 → deg G' a₃ = 7 → False := fun a₁ a₂ a₃ ha12 ha13 ha23 haH hda1 hda2 hda3 =>
     case_H9_3_a0_K3_8 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 (hH9_eq.trans haH.symm)
       (hperm_hit a₁ a₂ a₃ haH) hall3 (by rw [haH]; exact hZ0) (by rw [haH]; exact h3) hda1 hda2 hda3
   by_cases h15 : G'.card = 15
   · exact hrun3C h₁ h₂ h₃ h12 h13 h23 rfl (Or.inl (by omega)) (by omega) (by omega)
   · have h17 : G'.card = 17 := by omega
     have hcases : (deg G' h₁ = 8 ∧ deg G' h₂ = 6 ∧ deg G' h₃ = 6) ∨
         (deg G' h₂ = 8 ∧ deg G' h₁ = 6 ∧ deg G' h₃ = 6) ∨
         (deg G' h₃ = 8 ∧ deg G' h₁ = 6 ∧ deg G' h₂ = 6) ∨
         (deg G' h₁ = 6 ∧ deg G' h₂ = 7 ∧ deg G' h₃ = 7) ∨
         (deg G' h₂ = 6 ∧ deg G' h₁ = 7 ∧ deg G' h₃ = 7) ∨
         (deg G' h₃ = 6 ∧ deg G' h₁ = 7 ∧ deg G' h₂ = 7) := by omega
     rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
     · exact hrun3C h₁ h₂ h₃ h12 h13 h23 rfl (Or.inr a) b c
     · exact hrun3C h₂ h₁ h₃ h12.symm h23 h13 (tperm213 _ _ _) (Or.inr a) b c
     · exact hrun3C h₃ h₁ h₂ h13.symm h23.symm h12 (tperm312 _ _ _) (Or.inr a) b c
     · exact hrun8 h₁ h₂ h₃ h12 h13 h23 rfl a b c
     · exact hrun8 h₂ h₁ h₃ h12.symm h23 h13 (tperm213 _ _ _) a b c
     · exact hrun8 h₃ h₁ h₂ h13.symm h23.symm h12 (tperm312 _ _ _) a b c
end E19H4
end
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
 intro L hcard hinter hcov _hcore hL3 S' hS'L hmin hH9_3 hle3 hZ0
 by_contra hnot
 have hL : E19H4.IsLinSpace L := ⟨hcard, hinter, hcov⟩
 have hL3' : 20 ≤ (E19H4.L3 L).card := hL3
 have hmax : ∀ b ∈ L, b.card ≤ 5 := fun b hb => (hle3 b hb).trans (by decide)
 have hall3 : ∀ b ∈ E19H4.L3 L, b.card = 3 := fun b hb => by
   have h1 := (Finset.mem_filter.mp hb).1; have h2 := (Finset.mem_filter.mp hb).2; have h3 := hle3 b h1; omega
 obtain ⟨hdeg_bal, hH9_deg, hedge⟩ := E19H4.kempe_core_structure hL hmax hL3' hS'L hnot hmin
 obtain ⟨h₁, h₂, h₃, h12, h13, h23, hH9_eq⟩ := Finset.card_eq_three.mp hH9_3
 have hH9_eq' : (Finset.univ : Finset (Fin 13)).filter (fun v => 9 ≤ E19H4.deg S' v) = {h₁, h₂, h₃} := hH9_eq
 have hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e := fun e he => by
   obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he).2
   rcases (hedge u v huv he).1 with hu | hv
   · rw [hH9_eq'] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
     rcases hu with rfl | rfl | rfl <;> [exact Or.inl (by simp); exact Or.inr (Or.inl (by simp)); exact Or.inr (Or.inr (by simp))]
   · rw [hH9_eq'] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
     rcases hv with rfl | rfl | rfl <;> [exact Or.inl (by simp); exact Or.inr (Or.inl (by simp)); exact Or.inr (Or.inr (by simp))]
 rw [hH9_eq] at hZ0
 exact E19H4.case_H9_3_a_eq_0 hL hmax hL3' hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 hZ0
