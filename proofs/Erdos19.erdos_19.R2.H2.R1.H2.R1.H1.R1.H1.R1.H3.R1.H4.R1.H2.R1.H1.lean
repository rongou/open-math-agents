import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib.Combinatorics.Hall.Basic
/-! Proof of H2.R1.H1 (`|Z(S')| in {1, 2}`). -/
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
private lemma card_pair_le2 {α : Type*} [DecidableEq α] (a b : α) :
   ({a, b} : Finset α).card ≤ 2 :=
 (card_insert_le a {b}).trans (by rw [card_singleton])
private lemma card_triple_le3 {α : Type*} [DecidableEq α] (a b c : α) :
   ({a, b, c} : Finset α).card ≤ 3 :=
 (card_insert_le a {b, c}).trans (Nat.succ_le_succ (card_pair_le2 b c))
private lemma card_quad_le4 {α : Type*} [DecidableEq α] (a b c d : α) :
   ({a, b, c, d} : Finset α).card ≤ 4 :=
 (card_insert_le a {b, c, d}).trans (Nat.succ_le_succ (card_triple_le3 b c d))
private lemma card_quint_le5 {α : Type*} [DecidableEq α] (a b c d e : α) :
   ({a, b, c, d, e} : Finset α).card ≤ 5 :=
 (card_insert_le a {b, c, d, e}).trans (Nat.succ_le_succ (card_quad_le4 b c d e))
private lemma card_hex_le6 {α : Type*} [DecidableEq α] (a b c d e f : α) :
   ({a, b, c, d, e, f} : Finset α).card ≤ 6 :=
 (card_insert_le a {b, c, d, e, f}).trans (Nat.succ_le_succ (card_quint_le5 b c d e f))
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
lemma pick_K3_hitting_W (U₁ U₂ U₃ W : Finset (Fin 13))
   (h1 : U₁.card ≤ 3) (h2 : U₂.card ≤ 3) (h3 : U₃.card ≤ 3) (hW : W.card = 4) :
   (∃ c12 c13 c23 : Fin 13, c12 ≠ c13 ∧ c12 ≠ c23 ∧ c13 ≠ c23 ∧
     c12 ∉ U₁ ∧ c12 ∉ U₂ ∧ c13 ∉ U₁ ∧ c13 ∉ U₃ ∧ c23 ∉ U₂ ∧ c23 ∉ U₃ ∧
     1 ≤ ((U₁ ∪ {c12, c13}) ∩ W).card ∧ 1 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∧ 1 ≤ ((U₃ ∪ {c13, c23}) ∩ W).card ∧
     (2 ≤ ((U₁ ∪ {c12, c13}) ∩ W).card ∨ 2 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∨ 2 ≤ ((U₃ ∪ {c13, c23}) ∩ W).card)) ∧
   (U₁.card ≤ 2 → ∃ c12 c13 c23 : Fin 13, c12 ≠ c13 ∧ c12 ≠ c23 ∧ c13 ≠ c23 ∧
     c12 ∉ U₁ ∧ c12 ∉ U₂ ∧ c13 ∉ U₁ ∧ c13 ∉ U₃ ∧ c23 ∉ U₂ ∧ c23 ∉ U₃ ∧
     1 ≤ ((U₁ ∪ {c12, c13}) ∩ W).card ∧ 1 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∧ 1 ≤ ((U₃ ∪ {c13, c23}) ∩ W).card ∧
     (2 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∨ 2 ≤ ((U₃ ∪ {c13, c23}) ∩ W).card)) := by
 have hpick_free : ∀ (A B S : Finset (Fin 13)), A.card ≤ 3 → B.card ≤ 3 → S.card ≤ 2 →
     ∃ γ : Fin 13, γ ∉ A ∧ γ ∉ B ∧ γ ∉ S := fun A B S hA hB hS => by
   have hle8 : (A ∪ B ∪ S).card ≤ 8 := (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl) |>.trans (by omega)
   have hpos : 0 < (univ \ (A ∪ B ∪ S)).card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
   obtain ⟨γ, hγ⟩ := card_pos.mp hpos; rw [mem_sdiff, mem_union, mem_union, not_or, not_or] at hγ
   exact ⟨γ, hγ.2.1.1, hγ.2.1.2, hγ.2.2⟩
 set A₁ := U₁ ∩ W; set A₂ := U₂ ∩ W; set A₃ := U₃ ∩ W
 have hA1 : A₁.card ≤ 3 := (card_le_card inter_subset_left).trans h1
 have hA2 : A₂.card ≤ 3 := (card_le_card inter_subset_left).trans h2
 have hA3 : A₃.card ≤ 3 := (card_le_card inter_subset_left).trans h3
 have hcore : ∀ (want23 : Bool), (want23 = true → U₁.card ≤ 2) →
     ∃ c12 c13 c23 : Fin 13, c12 ≠ c13 ∧ c12 ≠ c23 ∧ c13 ≠ c23 ∧
       c12 ∉ U₁ ∧ c12 ∉ U₂ ∧ c13 ∉ U₁ ∧ c13 ∉ U₃ ∧ c23 ∉ U₂ ∧ c23 ∉ U₃ ∧
       1 ≤ ((U₁ ∪ {c12, c13}) ∩ W).card ∧ 1 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∧ 1 ≤ ((U₃ ∪ {c13, c23}) ∩ W).card ∧
       ((want23 = false ∧ 2 ≤ ((U₁ ∪ {c12, c13}) ∩ W).card) ∨
         2 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∨ 2 ≤ ((U₃ ∪ {c13, c23}) ∩ W).card) := by
   intro want23 hwant
   have hhit1 : ∀ (U : Finset (Fin 13)) (x y : Fin 13), (x ∈ W ∨ y ∈ W ∨ (U ∩ W).Nonempty) → 1 ≤ ((U ∪ {x, y}) ∩ W).card := by
     intro U x y h; apply card_pos.mpr
     rcases h with hx | hy | ⟨w, hw⟩
     · exact ⟨x, mem_inter.mpr ⟨mem_union_right _ (mem_insert_self x {y}), hx⟩⟩
     · exact ⟨y, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self y)), hy⟩⟩
     · rw [mem_inter] at hw; exact ⟨w, mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩⟩
   have hhit2_pair : ∀ (U : Finset (Fin 13)) (x y : Fin 13), x ≠ y → x ∈ W → y ∈ W → 2 ≤ ((U ∪ {x, y}) ∩ W).card := by
     intro U x y hne hx hy
     have hsub : ({x, y} : Finset (Fin 13)) ⊆ (U ∪ {x, y}) ∩ W := fun z hz => by
       rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
       · exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_self _ _), hx⟩
       · exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hy⟩
     exact (card_pair hne).symm.trans_le (card_le_card hsub)
   have hhit2_add : ∀ (U : Finset (Fin 13)) (x y : Fin 13), (U ∩ W).Nonempty →
       ((x ∈ W ∧ x ∉ U) ∨ (y ∈ W ∧ y ∉ U)) → 2 ≤ ((U ∪ {x, y}) ∩ W).card := by
     intro U x y ⟨w, hw⟩ hxy; rw [mem_inter] at hw
     rcases hxy with ⟨hxW, hxU⟩ | ⟨hyW, hyU⟩
     · have hne : w ≠ x := fun h => hxU (h ▸ hw.1)
       have hsub : ({w, x} : Finset (Fin 13)) ⊆ (U ∪ {x, y}) ∩ W := fun z hz => by
         rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
         · exact mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩
         · exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_self _ _), hxW⟩
       exact (card_pair hne).symm.trans_le (card_le_card hsub)
     · have hne : w ≠ y := fun h => hyU (h ▸ hw.1)
       have hsub : ({w, y} : Finset (Fin 13)) ⊆ (U ∪ {x, y}) ∩ W := fun z hz => by
         rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
         · exact mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩
         · exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hyW⟩
       exact (card_pair hne).symm.trans_le (card_le_card hsub)
   by_cases h23W : (W \ (U₂ ∪ U₃)).Nonempty
   · obtain ⟨c23, hc23⟩ := h23W; rw [mem_sdiff, mem_union, not_or] at hc23
     by_cases h23_good : A₂.Nonempty ∨ A₃.Nonempty
     ·
       by_cases h1W : A₁.Nonempty
       · obtain ⟨c12, h12_1, h12_2, h12_s⟩ := hpick_free U₁ U₂ {c23} h1 h2 (by simp)
         obtain ⟨c13, h13_1, h13_3, h13_s⟩ := hpick_free U₁ U₃ {c12, c23} h1 h3 (by exact card_pair_le2 _ _)
         simp only [mem_insert, mem_singleton, not_or] at h12_s h13_s
         refine ⟨c12, c13, c23, (Ne.symm h13_s.1), h12_s, h13_s.2, h12_1, h12_2, h13_1, h13_3, hc23.2.1, hc23.2.2,
           hhit1 _ _ _ (Or.inr (Or.inr h1W)), hhit1 _ _ _ (Or.inr (Or.inl hc23.1)), hhit1 _ _ _ (Or.inr (Or.inl hc23.1)), ?_⟩
         rcases h23_good with h2ne | h3ne
         · exact Or.inr (Or.inl (hhit2_add U₂ c12 c23 h2ne (Or.inr ⟨hc23.1, hc23.2.1⟩)))
         · exact Or.inr (Or.inr (hhit2_add U₃ c13 c23 h3ne (Or.inr ⟨hc23.1, hc23.2.2⟩)))
       ·
         have hW_er3 : (W.erase c23).card = 3 := by rw [card_erase_of_mem hc23.1, hW]
         by_cases h12W : ((W.erase c23) \ U₂).Nonempty
         · obtain ⟨c12, hc12⟩ := h12W; rw [mem_sdiff, mem_erase] at hc12
           have hc12_1 : c12 ∉ U₁ := fun h => h1W ⟨c12, mem_inter.mpr ⟨h, hc12.1.2⟩⟩
           obtain ⟨c13, h13_1, h13_3, h13_s⟩ := hpick_free U₁ U₃ {c12, c23} h1 h3 (card_pair_le2 _ _)
           simp only [mem_insert, mem_singleton, not_or] at h13_s
           refine ⟨c12, c13, c23, (Ne.symm h13_s.1), hc12.1.1, h13_s.2, hc12_1, hc12.2, h13_1, h13_3, hc23.2.1, hc23.2.2,
             hhit1 _ _ _ (Or.inl hc12.1.2), hhit1 _ _ _ (Or.inr (Or.inl hc23.1)), hhit1 _ _ _ (Or.inr (Or.inl hc23.1)),
             Or.inr (Or.inl (hhit2_pair U₂ c12 c23 hc12.1.1 hc12.1.2 hc23.1))⟩
         ·
           by_cases h13W : ((W.erase c23) \ U₃).Nonempty
           · obtain ⟨c13, hc13⟩ := h13W; rw [mem_sdiff, mem_erase] at hc13
             have hc13_1 : c13 ∉ U₁ := fun h => h1W ⟨c13, mem_inter.mpr ⟨h, hc13.1.2⟩⟩
             obtain ⟨c12, h12_1, h12_2, h12_s⟩ := hpick_free U₁ U₂ {c13, c23} h1 h2 (card_pair_le2 _ _)
             simp only [mem_insert, mem_singleton, not_or] at h12_s
             refine ⟨c12, c13, c23, h12_s.1, h12_s.2, hc13.1.1, h12_1, h12_2, hc13_1, hc13.2, hc23.2.1, hc23.2.2,
               hhit1 _ _ _ (Or.inr (Or.inl hc13.1.2)), hhit1 _ _ _ (Or.inr (Or.inl hc23.1)), hhit1 _ _ _ (Or.inr (Or.inl hc23.1)),
               Or.inr (Or.inr (hhit2_pair U₃ c13 c23 hc13.1.1 hc13.1.2 hc23.1))⟩
           ·
             have hc23_1 : c23 ∉ U₁ := fun h => h1W ⟨c23, mem_inter.mpr ⟨h, hc23.1⟩⟩
             obtain ⟨c13, h13_1, h13_3, h13_s⟩ := hpick_free U₁ U₃ {c23} h1 h3 (by simp)
             obtain ⟨c23', h23'_2, h23'_3, h23'_s⟩ := hpick_free U₂ U₃ {c23, c13} h2 h3 (card_pair_le2 _ _)
             simp only [mem_insert, mem_singleton, not_or] at h13_s h23'_s
             have hA2_3 : 3 ≤ A₂.card := by
               have hsub : W.erase c23 ⊆ A₂ := fun w hw => mem_inter.mpr ⟨by
                 by_contra hnu; exact h12W ⟨w, mem_sdiff.mpr ⟨hw, hnu⟩⟩, mem_of_mem_erase hw⟩
               exact hW_er3 ▸ card_le_card hsub
             have hA3_3 : 3 ≤ A₃.card := by
               have hsub : W.erase c23 ⊆ A₃ := fun w hw => mem_inter.mpr ⟨by
                 by_contra hnu; exact h13W ⟨w, mem_sdiff.mpr ⟨hw, hnu⟩⟩, mem_of_mem_erase hw⟩
               exact hW_er3 ▸ card_le_card hsub
             have hA3_ne : (U₃ ∩ W).Nonempty := card_pos.mp (by dsimp only [A₃] at hA3_3; omega)
             refine ⟨c23, c13, c23', (Ne.symm h13_s), (Ne.symm h23'_s.1), (Ne.symm h23'_s.2),
               hc23_1, hc23.2.1, h13_1, h13_3, h23'_2, h23'_3,
               hhit1 _ _ _ (Or.inl hc23.1), hhit1 _ _ _ (Or.inl hc23.1), hhit1 _ _ _ (Or.inr (Or.inr hA3_ne)),
               Or.inr (Or.inl (le_trans (by omega : 2 ≤ A₂.card) (card_le_card (inter_subset_inter subset_union_left Subset.rfl))))⟩
     ·
       push Not at h23_good
       have hW_er3 : (W.erase c23).card = 3 := by rw [card_erase_of_mem hc23.1, hW]
       by_cases h12W : ((W.erase c23) \ U₁).Nonempty
       · obtain ⟨c12, hc12⟩ := h12W; rw [mem_sdiff, mem_erase] at hc12
         have hc12_2 : c12 ∉ U₂ := fun h => notMem_empty c12 (h23_good.1 ▸ mem_inter.mpr ⟨h, hc12.1.2⟩)
         obtain ⟨c13, h13_1, h13_3, h13_s⟩ := hpick_free U₁ U₃ {c12, c23} h1 h3 (card_pair_le2 _ _)
         simp only [mem_insert, mem_singleton, not_or] at h13_s
         refine ⟨c12, c13, c23, (Ne.symm h13_s.1), hc12.1.1, h13_s.2, hc12.2, hc12_2, h13_1, h13_3, hc23.2.1, hc23.2.2,
           hhit1 _ _ _ (Or.inl hc12.1.2), hhit1 _ _ _ (Or.inl hc12.1.2), hhit1 _ _ _ (Or.inr (Or.inl hc23.1)),
           Or.inr (Or.inl (hhit2_pair U₂ c12 c23 hc12.1.1 hc12.1.2 hc23.1))⟩
       · have hA1_3 : 3 ≤ A₁.card := by
           have hsub : W.erase c23 ⊆ A₁ := fun w hw => mem_inter.mpr ⟨by
             by_contra hnu; exact h12W ⟨w, mem_sdiff.mpr ⟨hw, hnu⟩⟩, mem_of_mem_erase hw⟩
           exact hW_er3 ▸ card_le_card hsub
         have hwf : want23 = false := by
           cases want23
           · rfl
           · have := hwant rfl; have := card_le_card (inter_subset_left (s₁ := U₁) (s₂ := W)); dsimp only [A₁] at hA1_3; omega
         obtain ⟨c12, h12_1, h12_2, h12_s⟩ := hpick_free U₁ U₂ {c23} h1 h2 (by simp)
         obtain ⟨c13, h13_1, h13_3, h13_s⟩ := hpick_free U₁ U₃ {c12, c23} h1 h3 (card_pair_le2 _ _)
         simp only [mem_insert, mem_singleton, not_or] at h12_s h13_s
         have hA1_ne : (U₁ ∩ W).Nonempty := card_pos.mp (by dsimp only [A₁] at hA1_3; omega)
         refine ⟨c12, c13, c23, (Ne.symm h13_s.1), h12_s, h13_s.2, h12_1, h12_2, h13_1, h13_3, hc23.2.1, hc23.2.2,
           hhit1 _ _ _ (Or.inr (Or.inr hA1_ne)), hhit1 _ _ _ (Or.inr (Or.inl hc23.1)),
           hhit1 _ _ _ (Or.inr (Or.inl hc23.1)),
           Or.inl ⟨hwf, le_trans (by omega : 2 ≤ A₁.card) (card_le_card (inter_subset_inter subset_union_left Subset.rfl))⟩⟩
   ·
     have hWsub : W ⊆ A₂ ∪ A₃ := fun w hw => by
       by_contra hnot; rw [mem_union, not_or] at hnot
       exact h23W ⟨w, mem_sdiff.mpr ⟨hw, by rw [mem_union, not_or]; exact ⟨fun h => hnot.1 (mem_inter.mpr ⟨h, hw⟩), fun h => hnot.2 (mem_inter.mpr ⟨h, hw⟩)⟩⟩⟩
     have hsum4 : 4 ≤ A₂.card + A₃.card := hW ▸ (card_le_card hWsub).trans (card_union_le A₂ A₃)
     have hA2_pos : A₂.Nonempty := card_pos.mp (by omega)
     have hA3_pos : A₃.Nonempty := card_pos.mp (by omega)
     have hmax2 : 2 ≤ A₂.card ∨ 2 ≤ A₃.card := by omega
     by_cases h1W : A₁.Nonempty
     · obtain ⟨c12, h12_1, h12_2, _⟩ := hpick_free U₁ U₂ ∅ h1 h2 (by simp)
       obtain ⟨c13, h13_1, h13_3, h13_s⟩ := hpick_free U₁ U₃ {c12} h1 h3 (by simp)
       obtain ⟨c23, h23_2, h23_3, h23_s⟩ := hpick_free U₂ U₃ {c12, c13} h2 h3 (card_pair_le2 _ _)
       simp only [mem_insert, mem_singleton, not_or] at h13_s h23_s
       refine ⟨c12, c13, c23, (Ne.symm h13_s), (Ne.symm h23_s.1), (Ne.symm h23_s.2), h12_1, h12_2, h13_1, h13_3, h23_2, h23_3,
         hhit1 _ _ _ (Or.inr (Or.inr h1W)), hhit1 _ _ _ (Or.inr (Or.inr hA2_pos)), hhit1 _ _ _ (Or.inr (Or.inr hA3_pos)), ?_⟩
       rcases hmax2 with h2' | h3'
       · exact Or.inr (Or.inl (h2'.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))))
       · exact Or.inr (Or.inr (h3'.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))))
     · have hpos : 0 < (W \ U₂).card := by
         have : (W \ U₂).card = W.card - A₂.card := by rw [card_sdiff, inter_comm, inter_comm W U₂]
         omega
       obtain ⟨c12, hc12⟩ := card_pos.mp hpos; rw [mem_sdiff] at hc12
       have hc12_1 : c12 ∉ U₁ := fun h => h1W ⟨c12, mem_inter.mpr ⟨h, hc12.1⟩⟩
       obtain ⟨c13, h13_1, h13_3, h13_s⟩ := hpick_free U₁ U₃ {c12} h1 h3 (by simp)
       obtain ⟨c23, h23_2, h23_3, h23_s⟩ := hpick_free U₂ U₃ {c12, c13} h2 h3 (card_pair_le2 _ _)
       simp only [mem_insert, mem_singleton, not_or] at h13_s h23_s
       refine ⟨c12, c13, c23, (Ne.symm h13_s), (Ne.symm h23_s.1), (Ne.symm h23_s.2), hc12_1, hc12.2, h13_1, h13_3, h23_2, h23_3,
         hhit1 _ _ _ (Or.inl hc12.1), hhit1 _ _ _ (Or.inl hc12.1), hhit1 _ _ _ (Or.inr (Or.inr hA3_pos)),
         Or.inr (Or.inl (hhit2_add U₂ c12 c23 hA2_pos (Or.inl ⟨hc12.1, hc12.2⟩)))⟩
 refine ⟨?_, ?_⟩
 · obtain ⟨c12, c13, c23, h⟩ := hcore false (fun h => by cases h)
   refine ⟨c12, c13, c23, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
   rcases h.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, h1'⟩ | h2' | h3'
   · exact Or.inl h1'
   · exact Or.inr (Or.inl h2')
   · exact Or.inr (Or.inr h3')
 · intro hU1
   obtain ⟨c12, c13, c23, h⟩ := hcore true (fun _ => hU1)
   refine ⟨c12, c13, c23, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
   rcases h.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hf, _⟩ | h2' | h3'
   · cases hf
   · exact Or.inl h2'
   · exact Or.inr h3'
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
private lemma tperm321 (a b c : Fin 13) : ({c, b, a} : Block) = {a, b, c} := by rw [insert_comm, pair_comm c a, insert_comm]
private lemma upair_22 (U : Finset (Fin 13)) (a b c d : Fin 13) :
   (U ∪ {a, b}) ∪ {c, d} = U ∪ {a, b, c, d} := by
 ext x; simp only [mem_union, mem_insert, mem_singleton]
 exact ⟨by rintro ((h | rfl | rfl) | rfl | rfl) <;> simp [*], by rintro (h | rfl | rfl | rfl | rfl) <;> simp [*]⟩
private lemma upair_22_swap (U : Finset (Fin 13)) (a b c d : Fin 13) :
   (U ∪ {a, b}) ∪ {c, d} = U ∪ {a, d, b, c} := by
 ext x; simp only [mem_union, mem_insert, mem_singleton]
 exact ⟨by rintro ((h | rfl | rfl) | rfl | rfl) <;> simp [*], by rintro (h | rfl | rfl | rfl | rfl) <;> simp [*]⟩
private lemma upair_22_rot (U : Finset (Fin 13)) (a b c d : Fin 13) :
   (U ∪ {a, b}) ∪ {c, d} = U ∪ {a, d, c, b} := by
 ext x; simp only [mem_union, mem_insert, mem_singleton]
 exact ⟨by rintro ((h | rfl | rfl) | rfl | rfl) <;> simp [*], by rintro (h | rfl | rfl | rfl | rfl) <;> simp [*]⟩
private lemma ins_sub_u4 (U : Finset (Fin 13)) (a b c d : Fin 13) :
   insert a U ⊆ U ∪ {a, b, c, d} := fun x hx => by
 simp only [mem_insert, mem_union, mem_singleton] at hx ⊢; rcases hx with rfl | h <;> simp [*]
private lemma u2_sub_u4 (U : Finset (Fin 13)) (a b c d : Fin 13) :
   U ∪ {a, b} ⊆ U ∪ {a, b, c, d} := fun x hx => by
 simp only [mem_insert, mem_union, mem_singleton] at hx ⊢; rcases hx with h | rfl | rfl <;> simp [*]
private lemma u2_sub_u6 (U : Finset (Fin 13)) (a b c d e f : Fin 13) :
   U ∪ {a, b} ⊆ U ∪ {a, b, c, d, e, f} := fun x hx => by
 simp only [mem_insert, mem_union, mem_singleton] at hx ⊢; rcases hx with h | rfl | rfl <;> simp [*]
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
lemma pick_avoid_set (Blk₂ Blk₃_pre F_u : Finset (Fin 13))
   (h2 : Blk₂.card ≤ 7) (h3 : Blk₃_pre.card ≤ 5) (hF : 8 ≤ F_u.card) :
   ∃ c ∈ (univ \ Blk₃_pre) ∩ F_u, ∀ c' : Fin 13, (Blk₂ ∩ (Blk₃_pre ∪ {c, c'})).card ≤ 6 := by
 set Cand := (univ \ Blk₃_pre) ∩ F_u
 have hCand_ge3 : 3 ≤ Cand.card := by
   have h1 : (univ \ Blk₃_pre).card = 13 - Blk₃_pre.card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
   have hci := card_union_add_card_inter (univ \ Blk₃_pre) F_u
   have h13 : ((univ \ Blk₃_pre) ∪ F_u).card ≤ 13 := (card_le_univ _).trans_eq (Fintype.card_fin 13)
   dsimp only [Cand]; omega
 by_cases hdiff : (Cand \ Blk₂).Nonempty
 · obtain ⟨c, hc⟩ := hdiff; rw [mem_sdiff] at hc
   refine ⟨c, hc.1, fun c' => ?_⟩
   have hsub : Blk₂ ∩ (Blk₃_pre ∪ {c, c'}) ⊆ (Blk₃_pre ∪ {c, c'}).erase c := fun x hx => by
     rw [mem_inter] at hx; exact mem_erase.mpr ⟨fun heq => hc.2 (heq ▸ hx.1), hx.2⟩
   have hle7 : (Blk₃_pre ∪ {c, c'}).card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add h3 (card_pair_le2 _ _))
   have := card_le_card hsub; rw [card_erase_of_mem (mem_union_right _ (mem_insert_self _ _))] at this; omega
 · obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < Cand.card)
   refine ⟨c, hc, fun c' => ?_⟩
   by_cases hpre : (Blk₃_pre \ Blk₂).Nonempty
   · obtain ⟨x, hx⟩ := hpre; rw [mem_sdiff] at hx
     have hsub : Blk₂ ∩ (Blk₃_pre ∪ {c, c'}) ⊆ (Blk₃_pre ∪ {c, c'}).erase x := fun y hy => by
       rw [mem_inter] at hy; exact mem_erase.mpr ⟨fun heq => hx.2 (heq ▸ hy.1), hy.2⟩
     have hle7 : (Blk₃_pre ∪ {c, c'}).card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add h3 (card_pair_le2 _ _))
     have := card_le_card hsub; rw [card_erase_of_mem (mem_union_left _ hx.1)] at this; omega
   · have hCsub : Cand ⊆ Blk₂ := fun x hx => by by_contra hn; exact hdiff ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩
     have hPsub : Blk₃_pre ⊆ Blk₂ := fun x hx => by by_contra hn; exact hpre ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩
     have hdisj : Disjoint Blk₃_pre Cand := by rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_inter.mp hx2).1).2 hx1
     have hle4 : Blk₃_pre.card ≤ 4 := by
       have := card_le_card (union_subset hPsub hCsub); rw [card_union_of_disjoint hdisj] at this; omega
     have hle6 : (Blk₃_pre ∪ {c, c'}).card ≤ 6 := (card_union_le _ _).trans (Nat.add_le_add hle4 (card_pair_le2 _ _))
     exact (card_le_card inter_subset_right).trans hle6
lemma color_z_star_3 (A₁ A₂ A₃ : Finset (Fin 13))
   (h1 : 1 ≤ A₁.card) (h2 : 2 ≤ A₂.card) (h3 : 2 ≤ A₃.card)
   (hu : 3 ≤ (A₁ ∪ A₂ ∪ A₃).card) :
   ∃ g₁ g₂ g₃ : Fin 13, g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧ g₁ ∈ A₁ ∧ g₂ ∈ A₂ ∧ g₃ ∈ A₃ := by
 obtain ⟨g₁, hg1⟩ := card_pos.mp (by omega : 0 < A₁.card)
 set A₂' := A₂.erase g₁; set A₃' := A₃.erase g₁
 have h2' : 1 ≤ A₂'.card := by have := pred_card_le_card_erase (s := A₂) (a := g₁); dsimp only [A₂']; omega
 have h3' : 1 ≤ A₃'.card := by have := pred_card_le_card_erase (s := A₃) (a := g₁); dsimp only [A₃']; omega
 by_cases hdiff : (A₂' \ A₃').Nonempty
 · obtain ⟨g₂, hg2⟩ := hdiff; rw [mem_sdiff, mem_erase] at hg2
   obtain ⟨g₃, hg3⟩ := card_pos.mp (by omega : 0 < A₃'.card); rw [mem_erase] at hg3
   exact ⟨g₁, g₂, g₃, hg2.1.1.symm, hg3.1.symm, fun h => hg2.2 (h ▸ mem_erase.mpr hg3), hg1, hg2.1.2, hg3.2⟩
 · by_cases hbig : 2 ≤ A₃'.card
   · obtain ⟨g₂, hg2⟩ := card_pos.mp (by omega : 0 < A₂'.card); rw [mem_erase] at hg2
     obtain ⟨g₃, hg3⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := A₃') (a := g₂); omega : 0 < (A₃'.erase g₂).card)
     rw [mem_erase, mem_erase] at hg3
     exact ⟨g₁, g₂, g₃, hg2.1.symm, hg3.2.1.symm, hg3.1.symm, hg1, hg2.2, hg3.2.2⟩
   · obtain ⟨x, hx3⟩ := card_eq_one.mp (by omega : A₃'.card = 1)
     have hx2 : A₂' = {x} := eq_of_subset_of_card_le (hx3 ▸ fun y hy => by by_contra hn; exact hdiff ⟨y, mem_sdiff.mpr ⟨hy, hn⟩⟩) (by rw [card_singleton]; omega)
     have hgx : g₁ ≠ x := (mem_erase.mp (hx3.symm ▸ mem_singleton_self x)).1.symm
     have hg1_2 : g₁ ∈ A₂ := by by_contra h; have hx2' : A₂.erase g₁ = {x} := hx2; rw [erase_eq_of_notMem h] at hx2'; rw [hx2', card_singleton] at h2; omega
     have hx_3 : x ∈ A₃ := (mem_erase.mp (hx3.symm ▸ mem_singleton_self x)).2
     have hsub2 : A₂ ⊆ {g₁, x} := fun y hy => by by_cases h : y = g₁; exact h ▸ mem_insert_self _ _; exact mem_insert_of_mem (hx2 ▸ mem_erase.mpr ⟨h, hy⟩)
     have hsub3 : A₃ ⊆ {g₁, x} := fun y hy => by by_cases h : y = g₁; exact h ▸ mem_insert_self _ _; exact mem_insert_of_mem (hx3 ▸ mem_erase.mpr ⟨h, hy⟩)
     have hpos1 : 0 < (A₁ \ {g₁, x}).card := by
       have hU : A₁ ∪ A₂ ∪ A₃ ⊆ A₁ ∪ {g₁, x} := fun y hy => by
         simp only [mem_union] at hy ⊢; rcases hy with (h | h) | h; exact Or.inl h; exact Or.inr (hsub2 h); exact Or.inr (hsub3 h)
       have h3le := hu.trans (card_le_card hU)
       have hsp : A₁ ∪ ({g₁, x} : Finset (Fin 13)) = (A₁ \ {g₁, x}) ∪ {g₁, x} := by ext y; simp only [mem_union, mem_sdiff]; tauto
       rw [hsp] at h3le; have := card_union_le (A₁ \ {g₁, x}) {g₁, x}; rw [card_pair hgx] at this; omega
     obtain ⟨g₁', hg1'⟩ := card_pos.mp hpos1; rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hg1'
     exact ⟨g₁', g₁, x, hg1'.2.1, hg1'.2.2, hgx, hg1'.1, hg1_2, hx_3⟩
lemma color_z_from_hits (Blk₁ Blk₂ Blk₃ W : Finset (Fin 13))
   (hW : W.card ≤ 4) (h1 : Blk₁.card ≤ 9) (h2 : Blk₂.card ≤ 8) (h3 : Blk₃.card ≤ 8)
   (h4 : W.card = 4 → 1 ≤ (Blk₁ ∩ W).card ∧ 1 ≤ (Blk₂ ∩ W).card ∧ 1 ≤ (Blk₃ ∩ W).card ∧
     ((Blk₁.card ≤ 8 ∧ 2 ≤ (Blk₁ ∩ W).card) ∨ 2 ≤ (Blk₂ ∩ W).card ∨ 2 ≤ (Blk₃ ∩ W).card))
   (h3w : W.card = 3 → (Blk₁.card ≤ 8 ∧ 1 ≤ (Blk₁ ∩ W).card) ∨ 1 ≤ (Blk₂ ∩ W).card ∨ 1 ≤ (Blk₃ ∩ W).card) :
   let Fz := (univ : Finset (Fin 13)) \ W
   ∃ g₁ g₂ g₃ : Fin 13, g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧
     g₁ ∈ Fz \ Blk₁ ∧ g₂ ∈ Fz \ Blk₂ ∧ g₃ ∈ Fz \ Blk₃ := by
 intro Fz
 have hFz : Fz.card = 13 - W.card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
 have hcard : ∀ B : Finset (Fin 13), B.card ≤ 9 → (Fz \ B).card = 13 - W.card - B.card + (B ∩ W).card := fun B hB => by
   have hsub : B ∩ Fz = B \ W := by ext x; simp only [Fz, mem_inter, mem_sdiff, mem_univ, true_and]
   have hBW : (B \ W).card = B.card - (B ∩ W).card := by rw [card_sdiff, inter_comm]
   have hle1 : (B ∩ W).card ≤ B.card := card_le_card inter_subset_left
   have hle2 : (B \ W).card ≤ Fz.card := card_le_card fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
   rw [hBW, hFz] at hle2; rw [card_sdiff, hsub, hFz, hBW]; omega
 have hc1 := hcard Blk₁ h1; have hc2 := hcard Blk₂ (by omega); have hc3 := hcard Blk₃ (by omega)
 apply color_z_star_3 (Fz \ Blk₁) (Fz \ Blk₂) (Fz \ Blk₃)
 · by_cases hw4 : W.card = 4; · have := (h4 hw4).1; omega
   · omega
 · by_cases hw4 : W.card = 4; · have := (h4 hw4).2.1; omega
   · omega
 · by_cases hw4 : W.card = 4; · have := (h4 hw4).2.2.1; omega
   · omega
 · have hge : ∀ A : Finset (Fin 13), A ⊆ (Fz \ Blk₁) ∪ (Fz \ Blk₂) ∪ (Fz \ Blk₃) → 3 ≤ A.card →
       3 ≤ ((Fz \ Blk₁) ∪ (Fz \ Blk₂) ∪ (Fz \ Blk₃)).card := fun A hA h3A => h3A.trans (card_le_card hA)
   by_cases hw4 : W.card = 4
   · rcases (h4 hw4).2.2.2 with ⟨hb1, hw1⟩ | hw2 | hw3
     · exact hge _ (subset_union_left.trans subset_union_left) (by omega)
     · exact hge _ (subset_union_right.trans subset_union_left) (by omega)
     · exact hge _ subset_union_right (by omega)
   · by_cases hw3 : W.card = 3
     · rcases h3w hw3 with ⟨hb1, hw1⟩ | hw2 | hw3'
       · exact hge _ (subset_union_left.trans subset_union_left) (by omega)
       · exact hge _ (subset_union_right.trans subset_union_left) (by omega)
       · exact hge _ subset_union_right (by omega)
     · exact hge _ (subset_union_right.trans subset_union_left) (by omega)
lemma pick_K3_W_any (U₁ U₂ U₃ W : Finset (Fin 13)) (want23 : Bool)
   (h1 : U₁.card ≤ 3) (h2 : U₂.card ≤ 3) (h3 : U₃.card ≤ 3) (hwant : want23 = true → U₁.card ≤ 2) :
   ∃ c12 c13 c23 : Fin 13, c12 ≠ c13 ∧ c12 ≠ c23 ∧ c13 ≠ c23 ∧
     c12 ∉ U₁ ∧ c12 ∉ U₂ ∧ c13 ∉ U₁ ∧ c13 ∉ U₃ ∧ c23 ∉ U₂ ∧ c23 ∉ U₃ ∧
     (W.card = 4 → 1 ≤ ((U₁ ∪ {c12, c13}) ∩ W).card ∧ 1 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∧ 1 ≤ ((U₃ ∪ {c13, c23}) ∩ W).card ∧
       ((want23 = false ∧ 2 ≤ ((U₁ ∪ {c12, c13}) ∩ W).card) ∨ 2 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∨ 2 ≤ ((U₃ ∪ {c13, c23}) ∩ W).card)) ∧
     (W.card = 3 → 1 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∨ 1 ≤ ((U₃ ∪ {c13, c23}) ∩ W).card) := by
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 by_cases hw4 : W.card = 4
 · cases want23
   · obtain ⟨c12, c13, c23, h1', h2', h3', h4, h5, h6, h7, h8, h9, hw1, hw2, hw3, hwm⟩ := (pick_K3_hitting_W U₁ U₂ U₃ W h1 h2 h3 hw4).1
     refine ⟨c12, c13, c23, h1', h2', h3', h4, h5, h6, h7, h8, h9, fun _ => ⟨hw1, hw2, hw3, ?_⟩, fun h => by omega⟩
     rcases hwm with ha | hb | hc; · exact Or.inl ⟨rfl, ha⟩
     · exact Or.inr (Or.inl hb)
     · exact Or.inr (Or.inr hc)
   · obtain ⟨c12, c13, c23, h1', h2', h3', h4, h5, h6, h7, h8, h9, hw1, hw2, hw3, hwm⟩ := (pick_K3_hitting_W U₁ U₂ U₃ W h1 h2 h3 hw4).2 (hwant rfl)
     exact ⟨c12, c13, c23, h1', h2', h3', h4, h5, h6, h7, h8, h9, fun _ => ⟨hw1, hw2, hw3, Or.inr hwm⟩, fun h => by omega⟩
 · by_cases hhit : (U₂ ∩ W).Nonempty ∨ (U₃ ∩ W).Nonempty ∨ W.card < 3
   · obtain ⟨c12, h12a, h12b⟩ := hpick2 U₁ U₂ (by omega)
     obtain ⟨c13, h13a, h13b⟩ := hpick2 (insert c12 U₁) U₃ ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans (by omega))
     obtain ⟨c23, h23a, h23b⟩ := hpick2 (U₂ ∪ {c12, c13}) U₃ ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h2 (card_pair_le2 _ _))) le_rfl).trans (by omega))
     simp only [mem_insert, mem_union, mem_singleton, not_or] at h13a h23a
     refine ⟨c12, c13, c23, (Ne.symm h13a.1), (Ne.symm h23a.2.1), (Ne.symm h23a.2.2), h12a, h12b, h13a.2, h13b, h23a.1, h23b, fun h => (hw4 h).elim, fun hw3 => ?_⟩
     rcases hhit with ⟨w, hw⟩ | ⟨w, hw⟩ | hlt
     · rw [mem_inter] at hw; exact Or.inl (card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩⟩)
     · rw [mem_inter] at hw; exact Or.inr (card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩⟩)
     · omega
   · push Not at hhit
     obtain ⟨c23, hc23W⟩ := card_pos.mp (by omega : 0 < W.card)
     have h23a : c23 ∉ U₂ := fun h => notMem_empty c23 (hhit.1 ▸ mem_inter.mpr ⟨h, hc23W⟩)
     have h23b : c23 ∉ U₃ := fun h => notMem_empty c23 (hhit.2.1 ▸ mem_inter.mpr ⟨h, hc23W⟩)
     obtain ⟨c12, h12a, h12b⟩ := hpick2 U₁ (insert c23 U₂) ((Nat.add_le_add le_rfl (card_insert_le _ _)).trans (by omega))
     obtain ⟨c13, h13a, h13b⟩ := hpick2 (insert c12 U₁) (insert c23 U₃) ((Nat.add_le_add (card_insert_le _ _) (card_insert_le _ _)).trans (by omega))
     simp only [mem_insert, not_or] at h12b h13a h13b
     exact ⟨c12, c13, c23, (Ne.symm h13a.1), h12b.1, h13b.1, h12a, h12b.2, h13a.2, h13b.2, h23a, h23b,
       fun h => (hw4 h).elim, fun _ => Or.inl (card_pos.mpr ⟨c23, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hc23W⟩⟩)⟩
lemma pick_P3_hitting_W (U₁ U₂ U₃ W : Finset (Fin 13))
   (h1 : U₁.card ≤ 3) (h2 : U₂.card ≤ 3) (h3 : U₃.card ≤ 3) (hW : W.card = 4) :
   (∃ c12 c23 : Fin 13, c12 ≠ c23 ∧ c12 ∉ U₁ ∧ c12 ∉ U₂ ∧ c23 ∉ U₂ ∧ c23 ∉ U₃ ∧
     1 ≤ ((insert c12 U₁) ∩ W).card ∧ 1 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∧ 1 ≤ ((insert c23 U₃) ∩ W).card ∧
     (2 ≤ ((insert c12 U₁) ∩ W).card ∨ 2 ≤ ((U₂ ∪ {c12, c23}) ∩ W).card ∨ 2 ≤ ((insert c23 U₃) ∩ W).card)) ∨
   (U₁ ∩ W = ∅ ∧ U₃ ∩ W = ∅ ∧ (U₂ ∩ W).card = 3) := by
 have hpick_free : ∀ (A B S : Finset (Fin 13)), A.card ≤ 3 → B.card ≤ 3 → S.card ≤ 2 → ∃ γ, γ ∉ A ∧ γ ∉ B ∧ γ ∉ S := fun A B S hA hB hS => by
   have hle8 : (A ∪ B ∪ S).card ≤ 8 := (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl) |>.trans (by omega)
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega : 0 < (univ \ (A ∪ B ∪ S)).card)
   rw [mem_sdiff, mem_union, mem_union, not_or, not_or] at hγ; exact ⟨γ, hγ.2.1.1, hγ.2.1.2, hγ.2.2⟩
 have h1i : ∀ (U : Finset (Fin 13)) (x : Fin 13), (x ∈ W ∨ (U ∩ W).Nonempty) → 1 ≤ ((insert x U) ∩ W).card := fun U x h =>
   card_pos.mpr (by rcases h with hx | ⟨w, hw⟩; exact ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hx⟩⟩; rw [mem_inter] at hw; exact ⟨w, mem_inter.mpr ⟨mem_insert_of_mem hw.1, hw.2⟩⟩)
 have h1u : ∀ (U : Finset (Fin 13)) (x y : Fin 13), (x ∈ W ∨ y ∈ W ∨ (U ∩ W).Nonempty) → 1 ≤ ((U ∪ {x, y}) ∩ W).card := fun U x y h =>
   card_pos.mpr (by rcases h with hx | hy | ⟨w, hw⟩; exact ⟨x, mem_inter.mpr ⟨mem_union_right _ (mem_insert_self _ _), hx⟩⟩; exact ⟨y, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hy⟩⟩; rw [mem_inter] at hw; exact ⟨w, mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩⟩)
 have h2p : ∀ (U : Finset (Fin 13)) (x y : Fin 13), x ≠ y → x ∈ W → y ∈ W → 2 ≤ ((U ∪ {x, y}) ∩ W).card := fun U x y hne hx hy =>
   (card_pair hne).symm.trans_le (card_le_card fun z hz => by rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_self _ _), hx⟩; exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hy⟩)
 have h2i : ∀ (U : Finset (Fin 13)) (x : Fin 13), (U ∩ W).Nonempty → x ∈ W → x ∉ U → 2 ≤ ((insert x U) ∩ W).card := fun U x ⟨w, hw⟩ hxW hxU => by
   rw [mem_inter] at hw; exact (card_pair (show w ≠ x from fun h => hxU (h ▸ hw.1))).symm.trans_le (card_le_card fun z hz => by rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_inter.mpr ⟨mem_insert_of_mem hw.1, hw.2⟩; exact mem_inter.mpr ⟨mem_insert_self _ _, hxW⟩)
 have h2u : ∀ (U : Finset (Fin 13)) (x y : Fin 13), (U ∩ W).Nonempty → ((x ∈ W ∧ x ∉ U) ∨ (y ∈ W ∧ y ∉ U)) → 2 ≤ ((U ∪ {x, y}) ∩ W).card := fun U x y ⟨w, hw⟩ hxy => by
   rw [mem_inter] at hw; rcases hxy with ⟨hxW, hxU⟩ | ⟨hyW, hyU⟩
   · exact (card_pair (show w ≠ x from fun h => hxU (h ▸ hw.1))).symm.trans_le (card_le_card fun z hz => by rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩; exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_self _ _), hxW⟩)
   · exact (card_pair (show w ≠ y from fun h => hyU (h ▸ hw.1))).symm.trans_le (card_le_card fun z hz => by rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩; exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hyW⟩)
 set A₁ := U₁ ∩ W; set A₂ := U₂ ∩ W; set A₃ := U₃ ∩ W
 have hA1 : A₁.card ≤ 3 := (card_le_card inter_subset_left).trans h1
 have hA2 : A₂.card ≤ 3 := (card_le_card inter_subset_left).trans h2
 have hA3 : A₃.card ≤ 3 := (card_le_card inter_subset_left).trans h3
 by_cases hboth : A₁.Nonempty ∧ A₃.Nonempty
 · by_cases h12W : (W \ (U₁ ∪ U₂)).Nonempty
   · obtain ⟨c12, hc12⟩ := h12W; rw [mem_sdiff, mem_union, not_or] at hc12
     obtain ⟨c23, h23_2, h23_3, h23s⟩ := hpick_free U₂ U₃ {c12} h2 h3 (by simp); rw [mem_singleton] at h23s
     exact Or.inl ⟨c12, c23, (Ne.symm h23s), hc12.2.1, hc12.2.2, h23_2, h23_3, h1i _ _ (Or.inl hc12.1), h1u _ _ _ (Or.inl hc12.1), h1i _ _ (Or.inr hboth.2), Or.inl (h2i U₁ c12 hboth.1 hc12.1 hc12.2.1)⟩
   · by_cases h23W : (W \ (U₂ ∪ U₃)).Nonempty
     · obtain ⟨c23, hc23⟩ := h23W; rw [mem_sdiff, mem_union, not_or] at hc23
       obtain ⟨c12, h12_1, h12_2, h12s⟩ := hpick_free U₁ U₂ {c23} h1 h2 (by simp); rw [mem_singleton] at h12s
       exact Or.inl ⟨c12, c23, h12s, h12_1, h12_2, hc23.2.1, hc23.2.2, h1i _ _ (Or.inr hboth.1), h1u _ _ _ (Or.inr (Or.inl hc23.1)), h1i _ _ (Or.inl hc23.1), Or.inr (Or.inr (h2i U₃ c23 hboth.2 hc23.1 hc23.2.2))⟩
     · have hWsub : W ⊆ A₁ ∪ A₂ := fun w hw => by by_contra hn; rw [mem_union, not_or] at hn; exact h12W ⟨w, mem_sdiff.mpr ⟨hw, by rw [mem_union, not_or]; exact ⟨fun h => hn.1 (mem_inter.mpr ⟨h, hw⟩), fun h => hn.2 (mem_inter.mpr ⟨h, hw⟩)⟩⟩⟩
       have h4le : 4 ≤ A₁.card + A₂.card := hW ▸ (card_le_card hWsub).trans (card_union_le _ _)
       obtain ⟨c12, h12_1, h12_2, _⟩ := hpick_free U₁ U₂ ∅ h1 h2 (by simp)
       obtain ⟨c23, h23_2, h23_3, h23s⟩ := hpick_free U₂ U₃ {c12} h2 h3 (by simp); rw [mem_singleton] at h23s
       have hge2 : 2 ≤ A₁.card ∨ 2 ≤ A₂.card := by omega
       have hA2_pos : (U₂ ∩ W).Nonempty := card_pos.mp (by show 0 < A₂.card; omega)
       refine Or.inl ⟨c12, c23, (Ne.symm h23s), h12_1, h12_2, h23_2, h23_3, h1i _ _ (Or.inr hboth.1), h1u _ _ _ (Or.inr (Or.inr hA2_pos)), h1i _ _ (Or.inr hboth.2), ?_⟩
       rcases hge2 with h1g | h2g
       · exact Or.inl (h1g.trans (card_le_card (inter_subset_inter (subset_insert c12 U₁) Subset.rfl)))
       · exact Or.inr (Or.inl (h2g.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))))
 · by_cases h1e : A₁ = ∅
   · by_cases h3e : A₃ = ∅
     · by_cases h2_3 : A₂.card = 3
       · exact Or.inr ⟨h1e, h3e, h2_3⟩
       · obtain ⟨c12, hc12, c23, hc23, hne⟩ := one_lt_card.mp (by rw [card_sdiff]; have : (U₂ ∩ W).card = A₂.card := rfl; omega : 1 < (W \ U₂).card)
         rw [mem_sdiff] at hc12 hc23
         exact Or.inl ⟨c12, c23, hne, fun h => notMem_empty c12 (h1e ▸ mem_inter.mpr ⟨h, hc12.1⟩), hc12.2, hc23.2, fun h => notMem_empty c23 (h3e ▸ mem_inter.mpr ⟨h, hc23.1⟩),
           h1i _ _ (Or.inl hc12.1), h1u _ _ _ (Or.inl hc12.1), h1i _ _ (Or.inl hc23.1), Or.inr (Or.inl (h2p U₂ c12 c23 hne hc12.1 hc23.1))⟩
     · have h3ne : A₃.Nonempty := nonempty_iff_ne_empty.mpr h3e
       obtain ⟨c12, hc12⟩ := card_pos.mp (by rw [card_sdiff]; have : (U₂ ∩ W).card = A₂.card := rfl; omega : 0 < (W \ U₂).card); rw [mem_sdiff] at hc12
       have hc12_1 : c12 ∉ U₁ := fun h => notMem_empty c12 (h1e ▸ mem_inter.mpr ⟨h, hc12.1⟩)
       by_cases h2ne : A₂.Nonempty
       · obtain ⟨c23, h23_2, h23_3, h23s⟩ := hpick_free U₂ U₃ {c12} h2 h3 (by simp); rw [mem_singleton] at h23s
         exact Or.inl ⟨c12, c23, (Ne.symm h23s), hc12_1, hc12.2, h23_2, h23_3, h1i _ _ (Or.inl hc12.1), h1u _ _ _ (Or.inl hc12.1), h1i _ _ (Or.inr h3ne), Or.inr (Or.inl (h2u U₂ c12 c23 h2ne (Or.inl ⟨hc12.1, hc12.2⟩)))⟩
       · by_cases h23W : ((W \ U₃).erase c12).Nonempty
         · obtain ⟨c23, hc23⟩ := h23W; rw [mem_erase, mem_sdiff] at hc23
           exact Or.inl ⟨c12, c23, hc23.1.symm, hc12_1, hc12.2, fun h => h2ne ⟨c23, mem_inter.mpr ⟨h, hc23.2.1⟩⟩, hc23.2.2,
             h1i _ _ (Or.inl hc12.1), h1u _ _ _ (Or.inl hc12.1), h1i _ _ (Or.inr h3ne), Or.inr (Or.inl (h2p U₂ c12 c23 hc23.1.symm hc12.1 hc23.2.1))⟩
         · have hA3ge3 : 3 ≤ A₃.card := by
             have := card_le_card (show W.erase c12 ⊆ A₃ from fun w hw => by rw [mem_erase] at hw; by_contra hn; exact h23W ⟨w, mem_erase.mpr ⟨hw.1, mem_sdiff.mpr ⟨hw.2, fun h => hn (mem_inter.mpr ⟨h, hw.2⟩)⟩⟩⟩)
             rw [card_erase_of_mem hc12.1, hW] at this; omega
           obtain ⟨c23, h23_2, h23_3, h23s⟩ := hpick_free U₂ U₃ {c12} h2 h3 (by simp); rw [mem_singleton] at h23s
           exact Or.inl ⟨c12, c23, (Ne.symm h23s), hc12_1, hc12.2, h23_2, h23_3, h1i _ _ (Or.inl hc12.1), h1u _ _ _ (Or.inl hc12.1), h1i _ _ (Or.inr h3ne),
             Or.inr (Or.inr ((by omega : 2 ≤ A₃.card).trans (card_le_card (inter_subset_inter (subset_insert c23 U₃) Subset.rfl))))⟩
   · have h1ne : A₁.Nonempty := nonempty_iff_ne_empty.mpr h1e
     have h3e : A₃ = ∅ := by by_contra h3n; exact hboth ⟨h1ne, nonempty_iff_ne_empty.mpr h3n⟩
     obtain ⟨c23, hc23⟩ := card_pos.mp (by rw [card_sdiff]; have : (U₂ ∩ W).card = A₂.card := rfl; omega : 0 < (W \ U₂).card); rw [mem_sdiff] at hc23
     have hc23_3 : c23 ∉ U₃ := fun h => notMem_empty c23 (h3e ▸ mem_inter.mpr ⟨h, hc23.1⟩)
     by_cases h2ne : A₂.Nonempty
     · obtain ⟨c12, h12_1, h12_2, h12s⟩ := hpick_free U₁ U₂ {c23} h1 h2 (by simp); rw [mem_singleton] at h12s
       exact Or.inl ⟨c12, c23, h12s, h12_1, h12_2, hc23.2, hc23_3, h1i _ _ (Or.inr h1ne), h1u _ _ _ (Or.inr (Or.inl hc23.1)), h1i _ _ (Or.inl hc23.1), Or.inr (Or.inl (h2u U₂ c12 c23 h2ne (Or.inr ⟨hc23.1, hc23.2⟩)))⟩
     · by_cases h12W : ((W \ U₁).erase c23).Nonempty
       · obtain ⟨c12, hc12⟩ := h12W; rw [mem_erase, mem_sdiff] at hc12
         exact Or.inl ⟨c12, c23, hc12.1, hc12.2.2, fun h => h2ne ⟨c12, mem_inter.mpr ⟨h, hc12.2.1⟩⟩, hc23.2, hc23_3,
           h1i _ _ (Or.inr h1ne), h1u _ _ _ (Or.inl hc12.2.1), h1i _ _ (Or.inl hc23.1), Or.inr (Or.inl (h2p U₂ c12 c23 hc12.1 hc12.2.1 hc23.1))⟩
       · have hA1ge3 : 3 ≤ A₁.card := by
           have := card_le_card (show W.erase c23 ⊆ A₁ from fun w hw => by rw [mem_erase] at hw; by_contra hn; exact h12W ⟨w, mem_erase.mpr ⟨hw.1, mem_sdiff.mpr ⟨hw.2, fun h => hn (mem_inter.mpr ⟨h, hw.2⟩)⟩⟩⟩)
           rw [card_erase_of_mem hc23.1, hW] at this; omega
         obtain ⟨c12, h12_1, h12_2, h12s⟩ := hpick_free U₁ U₂ {c23} h1 h2 (by simp); rw [mem_singleton] at h12s
         exact Or.inl ⟨c12, c23, h12s, h12_1, h12_2, hc23.2, hc23_3, h1i _ _ (Or.inr h1ne), h1u _ _ _ (Or.inr (Or.inl hc23.1)), h1i _ _ (Or.inl hc23.1),
           Or.inl ((by omega : 2 ≤ A₁.card).trans (card_le_card (inter_subset_inter (subset_insert c12 U₁) Subset.rfl)))⟩
lemma contradict_of_3stars_z {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L)
   (hnot : ¬ Colorable S' 13)
   {h₁ h₂ h₃ z : Fin 13} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e)
   {c3 cIn : Block → Fin 13} (hc3 : IsProper (L3 L) 13 c3)
   {f₁ f₂ f₃ : Fin 13 → Fin 13} {g₁ g₂ g₃ : Fin 13} :
   let G' := S'.filter (fun b => b.card = 2)
   let H9 : Block := {h₁, h₂, h₃}
   let U : Block := univ \ H9
   let G_in := G'.filter (fun e => (e ∩ H9).card = 2)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   IsProper G_in 13 cIn →
   (∀ e ∈ G_in, ∀ v ∈ e, cIn e ∉ U3 L c3 v) →
   Set.InjOn f₁ ((N h₁).erase z : Set (Fin 13)) →
   Set.InjOn f₂ ((N h₂).erase z : Set (Fin 13)) →
   Set.InjOn f₃ ((N h₃).erase z : Set (Fin 13)) →
   (∀ u ∈ (N h₁).erase z, f₁ u ∉ U3 L c3 h₁ ∧ f₁ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₁ ∈ e → f₁ u ≠ cIn e) →
   (∀ u ∈ (N h₂).erase z, f₂ u ∉ U3 L c3 h₂ ∧ f₂ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₂ ∈ e → f₂ u ≠ cIn e) →
   (∀ u ∈ (N h₃).erase z, f₃ u ∉ U3 L c3 h₃ ∧ f₃ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₃ ∈ e → f₃ u ≠ cIn e) →
   (∀ u ∈ (N h₁).erase z ∩ (N h₂).erase z, f₁ u ≠ f₂ u) →
   (∀ u ∈ (N h₁).erase z ∩ (N h₃).erase z, f₁ u ≠ f₃ u) →
   (∀ u ∈ (N h₂).erase z ∩ (N h₃).erase z, f₂ u ≠ f₃ u) →
   g₁ ≠ g₂ → g₁ ≠ g₃ → g₂ ≠ g₃ →
   (g₁ ∉ U3 L c3 h₁ ∧ g₁ ∉ U3 L c3 z ∧ (∀ e ∈ G_in, h₁ ∈ e → g₁ ≠ cIn e) ∧ ∀ u ∈ (N h₁).erase z, g₁ ≠ f₁ u) →
   (g₂ ∉ U3 L c3 h₂ ∧ g₂ ∉ U3 L c3 z ∧ (∀ e ∈ G_in, h₂ ∈ e → g₂ ≠ cIn e) ∧ ∀ u ∈ (N h₂).erase z, g₂ ≠ f₂ u) →
   (g₃ ∉ U3 L c3 h₃ ∧ g₃ ∉ U3 L c3 z ∧ (∀ e ∈ G_in, h₃ ∈ e → g₃ ≠ cIn e) ∧ ∀ u ∈ (N h₃).erase z, g₃ ≠ f₃ u) → False := by
 intro G' H9 U G_in N hcIn_p hcIn_o hf1i hf2i hf3i hf1m hf2m hf3m h12f h13f h23f hg12 hg13 hg23 hg1 hg2 hg3
 have hinj : ∀ (S : Block) (f : Fin 13 → Fin 13) (g : Fin 13), Set.InjOn f (S.erase z : Set (Fin 13)) →
     (∀ u ∈ S.erase z, g ≠ f u) → Set.InjOn (fun u => if u = z then g else f u) (S : Set (Fin 13)) := fun S f g hfi hng =>
   (injOn_insert_ite hfi hng).mono fun u hu => by by_cases h : u = z; exact mem_coe.mpr (h ▸ mem_insert_self _ _); exact mem_coe.mpr (mem_insert_of_mem (mem_erase.mpr ⟨h, mem_coe.mp hu⟩))
 refine contradict_of_3stars hL hS'L hnot h12 h13 h23 hG'_hit hc3 (cIn := cIn)
   (f₁ := fun u => if u = z then g₁ else f₁ u) (f₂ := fun u => if u = z then g₂ else f₂ u) (f₃ := fun u => if u = z then g₃ else f₃ u)
   hcIn_p hcIn_o (hinj _ _ _ hf1i hg1.2.2.2) (hinj _ _ _ hf2i hg2.2.2.2) (hinj _ _ _ hf3i hg3.2.2.2)
   (fun u hu => by by_cases h : u = z; · rw [if_pos h, h]; exact ⟨hg1.1, hg1.2.1, hg1.2.2.1⟩
                   · rw [if_neg h]; exact hf1m u (mem_erase.mpr ⟨h, hu⟩))
   (fun u hu => by by_cases h : u = z; · rw [if_pos h, h]; exact ⟨hg2.1, hg2.2.1, hg2.2.2.1⟩
                   · rw [if_neg h]; exact hf2m u (mem_erase.mpr ⟨h, hu⟩))
   (fun u hu => by by_cases h : u = z; · rw [if_pos h, h]; exact ⟨hg3.1, hg3.2.1, hg3.2.2.1⟩
                   · rw [if_neg h]; exact hf3m u (mem_erase.mpr ⟨h, hu⟩))
   (fun u hu => by rw [mem_inter] at hu; by_cases h : u = z; · rw [if_pos h, if_pos h]; exact hg12
                   · rw [if_neg h, if_neg h]; exact h12f u (mem_inter.mpr ⟨mem_erase.mpr ⟨h, hu.1⟩, mem_erase.mpr ⟨h, hu.2⟩⟩))
   (fun u hu => by rw [mem_inter] at hu; by_cases h : u = z; · rw [if_pos h, if_pos h]; exact hg13
                   · rw [if_neg h, if_neg h]; exact h13f u (mem_inter.mpr ⟨mem_erase.mpr ⟨h, hu.1⟩, mem_erase.mpr ⟨h, hu.2⟩⟩))
   (fun u hu => by rw [mem_inter] at hu; by_cases h : u = z; · rw [if_pos h, if_pos h]; exact hg23
                   · rw [if_neg h, if_neg h]; exact h23f u (mem_inter.mpr ⟨mem_erase.mpr ⟨h, hu.1⟩, mem_erase.mpr ⟨h, hu.2⟩⟩))
lemma contradict_of_3stars_z12 {L S' : Space} (hL : IsLinSpace L) (hS'L : S' ⊆ L)
   (hnot : ¬ Colorable S' 13)
   {h₁ h₂ h₃ z₁ z₂ : Fin 13} (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃) (_hz12 : z₁ ≠ z₂)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), h₁ ∈ e ∨ h₂ ∈ e ∨ h₃ ∈ e)
   {c3 cIn : Block → Fin 13} (hc3 : IsProper (L3 L) 13 c3)
   {f₁ f₂ f₃ : Fin 13 → Fin 13} {B₁ B₂ B₃ : Finset (Fin 13)} :
   let G' := S'.filter (fun b => b.card = 2)
   let H9 : Block := {h₁, h₂, h₃}
   let U : Block := univ \ H9
   let G_in := G'.filter (fun e => (e ∩ H9).card = 2)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   let N'' := fun h => ((N h).erase z₂).erase z₁
   IsProper G_in 13 cIn →
   (∀ e ∈ G_in, ∀ v ∈ e, cIn e ∉ U3 L c3 v) →
   Set.InjOn f₁ (N'' h₁ : Set (Fin 13)) →
   Set.InjOn f₂ (N'' h₂ : Set (Fin 13)) →
   Set.InjOn f₃ (N'' h₃ : Set (Fin 13)) →
   (∀ u ∈ N'' h₁, f₁ u ∉ U3 L c3 h₁ ∧ f₁ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₁ ∈ e → f₁ u ≠ cIn e) →
   (∀ u ∈ N'' h₂, f₂ u ∉ U3 L c3 h₂ ∧ f₂ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₂ ∈ e → f₂ u ≠ cIn e) →
   (∀ u ∈ N'' h₃, f₃ u ∉ U3 L c3 h₃ ∧ f₃ u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h₃ ∈ e → f₃ u ≠ cIn e) →
   (∀ u ∈ N'' h₁ ∩ N'' h₂, f₁ u ≠ f₂ u) →
   (∀ u ∈ N'' h₁ ∩ N'' h₃, f₁ u ≠ f₃ u) →
   (∀ u ∈ N'' h₂ ∩ N'' h₃, f₂ u ≠ f₃ u) →
   (U3 L c3 h₁ ∪ (inc G_in h₁).image cIn ∪ (N'' h₁).image f₁ ⊆ B₁) →
   (U3 L c3 h₂ ∪ (inc G_in h₂).image cIn ∪ (N'' h₂).image f₂ ⊆ B₂) →
   (U3 L c3 h₃ ∪ (inc G_in h₃).image cIn ∪ (N'' h₃).image f₃ ⊆ B₃) →
   B₁.card ≤ 8 → B₂.card ≤ 7 → B₃.card ≤ 7 → (B₂ ∩ B₃).card ≤ 6 →
   9 ≤ (F13 L c3 z₁).card → (U3 L c3 z₂).card ≤ 4 →
   ((U3 L c3 z₂).card = 4 → 1 ≤ (B₁ ∩ U3 L c3 z₂).card ∧ 1 ≤ (B₂ ∩ U3 L c3 z₂).card ∧ 1 ≤ (B₃ ∩ U3 L c3 z₂).card ∧
     ((B₁.card ≤ 7 ∧ 2 ≤ (B₁ ∩ U3 L c3 z₂).card) ∨ 2 ≤ (B₂ ∩ U3 L c3 z₂).card ∨ 2 ≤ (B₃ ∩ U3 L c3 z₂).card)) →
   ((U3 L c3 z₂).card = 3 → (B₁.card ≤ 7 ∧ 1 ≤ (B₁ ∩ U3 L c3 z₂).card) ∨ 1 ≤ (B₂ ∩ U3 L c3 z₂).card ∨ 1 ≤ (B₃ ∩ U3 L c3 z₂).card) → False := by
 intro G' H9 U G_in N N'' hcIn_p hcIn_o hf1i hf2i hf3i hf1m hf2m hf3m h12f h13f h23f
   hB1s hB2s hB3s hB1c hB2c hB3c hI23 hFz1 hW4 h4 h3w
 set Fz1 := F13 L c3 z₁; set W := U3 L c3 z₂
 obtain ⟨g₁, g₂, g₃, hg12, hg13, hg23, hg1, hg2, hg3⟩ := color_z_star_3 (Fz1 \ B₁) (Fz1 \ B₂) (Fz1 \ B₃)
   (by rw [card_sdiff]; have := (card_le_card (inter_subset_left (s₁ := B₁) (s₂ := Fz1))).trans hB1c; omega)
   (by rw [card_sdiff]; have := (card_le_card (inter_subset_left (s₁ := B₂) (s₂ := Fz1))).trans hB2c; omega)
   (by rw [card_sdiff]; have := (card_le_card (inter_subset_left (s₁ := B₃) (s₂ := Fz1))).trans hB3c; omega)
   (by
     have hsub : Fz1 \ (B₂ ∩ B₃) ⊆ (Fz1 \ B₁) ∪ (Fz1 \ B₂) ∪ (Fz1 \ B₃) := fun x hx => by
       rw [mem_sdiff, mem_inter, not_and_or] at hx
       rcases hx.2 with h | h; exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx.1, h⟩)); exact mem_union_right _ (mem_sdiff.mpr ⟨hx.1, h⟩)
     exact (by rw [card_sdiff]; have := (card_le_card (inter_subset_left (s₁ := B₂ ∩ B₃) (s₂ := Fz1))).trans hI23; omega : 3 ≤ (Fz1 \ (B₂ ∩ B₃)).card).trans (card_le_card hsub))
 rw [mem_sdiff] at hg1 hg2 hg3
 obtain ⟨q₁, q₂, q₃, hq12, hq13, hq23, hq1, hq2, hq3⟩ := color_z_from_hits (insert g₁ B₁) (insert g₂ B₂) (insert g₃ B₃) W hW4
   ((card_insert_le _ _).trans (by omega)) ((card_insert_le _ _).trans (by omega)) ((card_insert_le _ _).trans (by omega))
   (fun hw4 => by
     have h := h4 hw4
     refine ⟨h.1.trans (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl)),
             h.2.1.trans (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl)),
             h.2.2.1.trans (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl)), ?_⟩
     rcases h.2.2.2 with ⟨hb1, hw1⟩ | hw2 | hw3
     · exact Or.inl ⟨(card_insert_le _ _).trans (by omega), hw1.trans (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl))⟩
     · exact Or.inr (Or.inl (hw2.trans (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl))))
     · exact Or.inr (Or.inr (hw3.trans (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl)))))
   (fun hw3 => by
     rcases h3w hw3 with ⟨hb1, hw1⟩ | hw2 | hw3'
     · exact Or.inl ⟨(card_insert_le _ _).trans (by omega), hw1.trans (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl))⟩
     · exact Or.inr (Or.inl (hw2.trans (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl))))
     · exact Or.inr (Or.inr (hw3'.trans (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl)))))
 rw [mem_sdiff, mem_sdiff, mem_insert, not_or] at hq1 hq2 hq3
 have hinj1 : ∀ (h : Fin 13) (f : Fin 13 → Fin 13) (g : Fin 13) (B : Finset (Fin 13)),
     Set.InjOn f (N'' h : Set (Fin 13)) → (N'' h).image f ⊆ B → g ∉ B →
     Set.InjOn (fun u => if u = z₁ then g else f u) ((N h).erase z₂ : Set (Fin 13)) := fun h f g B hfi hsub hgB =>
   (injOn_insert_ite hfi fun u hu heq => hgB (hsub (mem_image.mpr ⟨u, hu, heq.symm⟩))).mono fun u hu => by
     by_cases huz : u = z₁; exact mem_coe.mpr (huz ▸ mem_insert_self _ _); exact mem_coe.mpr (mem_insert_of_mem (mem_erase.mpr ⟨huz, mem_coe.mp hu⟩))
 have hok_g : ∀ (h : Fin 13) (f : Fin 13 → Fin 13) (g : Fin 13) (B : Finset (Fin 13)),
     U3 L c3 h ∪ (inc G_in h).image cIn ∪ (N'' h).image f ⊆ B → g ∉ B → g ∈ Fz1 →
     (∀ u ∈ N'' h, f u ∉ U3 L c3 h ∧ f u ∉ U3 L c3 u ∧ ∀ e ∈ G_in, h ∈ e → f u ≠ cIn e) →
     ∀ u ∈ (N h).erase z₂, (if u = z₁ then g else f u) ∉ U3 L c3 h ∧ (if u = z₁ then g else f u) ∉ U3 L c3 u ∧
       ∀ e ∈ G_in, h ∈ e → (if u = z₁ then g else f u) ≠ cIn e := fun h f g B hsub hgB hgF hfm u hu => by
   by_cases huz : u = z₁
   · rw [if_pos huz, huz]; exact ⟨fun hm => hgB (hsub (mem_union_left _ (mem_union_left _ hm))), (mem_sdiff.mp hgF).2,
       fun e he hhe heq => hgB (hsub (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hhe⟩, heq.symm⟩))))⟩
   · rw [if_neg huz]; exact hfm u (mem_erase.mpr ⟨huz, hu⟩)
 have hok_q : ∀ (h : Fin 13) (f : Fin 13 → Fin 13) (g q : Fin 13) (B : Finset (Fin 13)),
     U3 L c3 h ∪ (inc G_in h).image cIn ∪ (N'' h).image f ⊆ B → q ≠ g ∧ q ∉ B → q ∉ W →
     q ∉ U3 L c3 h ∧ q ∉ W ∧ (∀ e ∈ G_in, h ∈ e → q ≠ cIn e) ∧ ∀ u ∈ (N h).erase z₂, q ≠ (if u = z₁ then g else f u) :=
   fun h f g q B hsub ⟨hqg, hqB⟩ hqW => ⟨fun hm => hqB (hsub (mem_union_left _ (mem_union_left _ hm))), hqW,
     fun e he hhe heq => hqB (hsub (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hhe⟩, heq.symm⟩)))),
     fun u hu => by by_cases huz : u = z₁; rw [if_pos huz]; exact hqg; rw [if_neg huz]; exact fun heq => hqB (hsub (mem_union_right _ (mem_image.mpr ⟨u, mem_erase.mpr ⟨huz, hu⟩, heq.symm⟩)))⟩
 refine contradict_of_3stars_z hL hS'L hnot (z := z₂) h12 h13 h23 hG'_hit hc3 (cIn := cIn)
   (f₁ := fun u => if u = z₁ then g₁ else f₁ u) (f₂ := fun u => if u = z₁ then g₂ else f₂ u) (f₃ := fun u => if u = z₁ then g₃ else f₃ u)
   (g₁ := q₁) (g₂ := q₂) (g₃ := q₃) hcIn_p hcIn_o
   (hinj1 h₁ f₁ g₁ B₁ hf1i (subset_union_right.trans hB1s) hg1.2)
   (hinj1 h₂ f₂ g₂ B₂ hf2i (subset_union_right.trans hB2s) hg2.2)
   (hinj1 h₃ f₃ g₃ B₃ hf3i (subset_union_right.trans hB3s) hg3.2)
   (hok_g h₁ f₁ g₁ B₁ hB1s hg1.2 hg1.1 hf1m)
   (hok_g h₂ f₂ g₂ B₂ hB2s hg2.2 hg2.1 hf2m)
   (hok_g h₃ f₃ g₃ B₃ hB3s hg3.2 hg3.1 hf3m)
   (fun u hu => by rw [mem_inter] at hu; by_cases h : u = z₁; rw [if_pos h, if_pos h]; exact hg12; rw [if_neg h, if_neg h]; exact h12f u (mem_inter.mpr ⟨mem_erase.mpr ⟨h, hu.1⟩, mem_erase.mpr ⟨h, hu.2⟩⟩))
   (fun u hu => by rw [mem_inter] at hu; by_cases h : u = z₁; rw [if_pos h, if_pos h]; exact hg13; rw [if_neg h, if_neg h]; exact h13f u (mem_inter.mpr ⟨mem_erase.mpr ⟨h, hu.1⟩, mem_erase.mpr ⟨h, hu.2⟩⟩))
   (fun u hu => by rw [mem_inter] at hu; by_cases h : u = z₁; rw [if_pos h, if_pos h]; exact hg23; rw [if_neg h, if_neg h]; exact h23f u (mem_inter.mpr ⟨mem_erase.mpr ⟨h, hu.1⟩, mem_erase.mpr ⟨h, hu.2⟩⟩))
   hq12 hq13 hq23
   (hok_q h₁ f₁ g₁ q₁ B₁ hB1s hq1.2 hq1.1.2)
   (hok_q h₂ f₂ g₂ q₂ B₂ hB2s hq2.2 hq2.1.2)
   (hok_q h₃ f₃ g₃ q₃ B₃ hB3s hq3.2 hq3.1.2)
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
private lemma case_H9_3_a2_ein1 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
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
   (hZ2 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 2)
   (hGeq : (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2) = {{a₁, a₂}}) : False := by
 obtain ⟨hGin_sub, hGin_le3, hE2_le18, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {a₁, a₂, a₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 set Z := U.filter (fun u => deg G' u = 3)
 have ha1H : a₁ ∈ H9 := by simp [H9]
 have ha2H : a₂ ∈ H9 := by simp [H9]
 have ha3H : a₃ ∈ H9 := by simp [H9]
 have hd1 := hH9_deg a₁ (hH9_eq.symm ▸ ha1H)
 have hd2 := hH9_deg a₂ (hH9_eq.symm ▸ ha2H)
 have hd3 := hH9_deg a₃ (hH9_eq.symm ▸ ha3H)
 have hZ_sub_odd : Z ⊆ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1) := fun z hz => mem_filter.mpr ⟨mem_univ z, by rw [(mem_filter.mp hz).2]⟩
 have hG'le17 : G'.card ≤ 17 := by have := (card_le_card hZ_sub_odd).trans hodd_le; omega
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 have hdeg5N : ∀ h ∈ H9, ∀ u ∈ N h, deg (L3 L) u ≤ 5 := fun h _ u hu => by
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{h, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
   have := hdeg_bal u; omega
 have hU5N : ∀ h ∈ H9, ∀ u ∈ N h, (U3 L c3 u).card ≤ 5 ∧ 8 ≤ (F13 L c3 u).card := fun h hh u hu => by
   have := hdeg5N h hh u hu; rw [card_U3_eq hb6.1, card_F13_eq hb6.1]; omega
 obtain ⟨z1, z2, hz12, hz_eq⟩ := card_eq_two.mp hZ2
 have hz1m := hz_eq.symm ▸ mem_insert_self z1 {z2}
 have hz2m := hz_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z2)
 have hFz1 : 9 ≤ (F13 L c3 z1).card := by rw [card_F13_eq hb6.1]; have := hdeg_bal z1; have := (mem_filter.mp hz1m).2; omega
 have hW_le4 : (U3 L c3 z2).card ≤ 4 := by rw [card_U3_eq hb6.1]; have := hdeg_bal z2; have := (mem_filter.mp hz2m).2; omega
 set W := U3 L c3 z2
 have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N a₁ then 1 else 0) + (if u ∈ N a₂ then 1 else 0) + (if u ∈ N a₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hGin1 : G_in.card = 1 := by rw [hGeq, card_singleton]
 have hG'17 : G'.card = 17 := by omega
 have h6 : ∀ x ∈ H9, deg G' x = 6 := fun x hx => by simp only [H9, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
 have hdin : deg G_in a₁ = 1 ∧ deg G_in a₂ = 1 ∧ deg G_in a₃ = 0 := by
   have h1 : inc G_in a₁ = {{a₁, a₂}} := by ext e; simp only [inc, hGeq, mem_filter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; simp
   have h2 : inc G_in a₂ = {{a₁, a₂}} := by ext e; simp only [inc, hGeq, mem_filter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; simp
   have h3 : inc G_in a₃ = ∅ := by ext e; simp only [inc, hGeq, mem_filter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; simp [ha13.symm, ha23.symm]
   rw [deg, deg, deg, h1, h2, h3, card_singleton, card_empty]; exact ⟨rfl, rfl, rfl⟩
 have hN1c : (N a₁).card = 5 := by have := hN_card a₁ ha1H; have := h6 a₁ ha1H; omega
 have hN2c : (N a₂).card = 5 := by have := hN_card a₂ ha2H; have := h6 a₂ ha2H; omega
 have hN3c : (N a₃).card = 6 := by have := hN_card a₃ ha3H; have := h6 a₃ ha3H; omega
 have hD3 : (N a₃ \ (N a₁ ∪ N a₂)).card = 0 :=
   h9_3_D_empty_perm a₃ a₁ a₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₃ ha3H (by have := h6 a₃ ha3H; omega) u hu)
 have hvenn := three_set_venn (N a₁) (N a₂) (N a₃); rw [← hZ_eq] at hvenn
 have hN12_le4 : (N a₁ ∩ N a₂).card ≤ 4 := by omega
 obtain ⟨γ_in, hγ1, hγ2⟩ := hpick2 (U3 L c3 a₁) (U3 L c3 a₂) (by
   have := (card_U3_eq hb6.1 a₁).le.trans (hH9_deg a₁ (hH9_eq.symm ▸ ha1H)).2
   have := (card_U3_eq hb6.1 a₂).le.trans (hH9_deg a₂ (hH9_eq.symm ▸ ha2H)).2; omega)
 let cIn : Block → Fin 13 := fun _ => γ_in
 let F1 : Finset (Fin 13) := (F13 L c3 a₁).erase γ_in
 let F2 : Finset (Fin 13) := (F13 L c3 a₂).erase γ_in
 let F3 : Finset (Fin 13) := F13 L c3 a₃
 have hF1c : 9 ≤ F1.card := by dsimp only [F1]; rw [card_erase_of_mem (mem_F13.mpr hγ1), card_F13_eq hb6.1]; have := (hH9_deg a₁ (hH9_eq.symm ▸ ha1H)).2; omega
 have hF2c : 9 ≤ F2.card := by dsimp only [F2]; rw [card_erase_of_mem (mem_F13.mpr hγ2), card_F13_eq hb6.1]; have := (hH9_deg a₂ (hH9_eq.symm ▸ ha2H)).2; omega
 have hF3c : 10 ≤ F3.card := by dsimp only [F3]; rw [card_F13_eq hb6.1]; have := (hH9_deg a₃ (hH9_eq.symm ▸ ha3H)).2; omega
 have hz1N1 : z1 ∈ N a₁ := (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).1
 have hz1N2 : z1 ∈ N a₂ := (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2
 have hz1N3 : z1 ∈ N a₃ := (mem_inter.mp (hZ_eq ▸ hz1m)).2
 set X := N a₃
 set B4 := (univ : Finset (Fin 13)).filter (fun γ => 4 ≤ (X.filter (fun u => γ ∈ U3 L c3 u)).card)
 have hfin1 : ∀ (f₁ f₂ : Fin 13 → Fin 13), Set.InjOn f₁ (N a₁ : Set (Fin 13)) → Set.InjOn f₂ (N a₂ : Set (Fin 13)) →
     (∀ u ∈ N a₁, f₁ u ∈ F1 ∧ f₁ u ∉ U3 L c3 u) → (∀ u ∈ N a₂, f₂ u ∈ F2 ∧ f₂ u ∉ U3 L c3 u) →
     (∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u) →
     ((F3.filter (fun γ => ∀ u ∈ X, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))).card ≤ 4) → False := by
   intro f₁ f₂ hf1i hf2i hf1m hf2m h12d hK6
   let Blk3 := fun u => U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅)
   obtain ⟨f₃, hf3i, hf3m⟩ := hall_color_star X F3 Blk3 (by
     intro T hTX hTne
     have hT6 : T.card ≤ 6 := (card_le_card hTX).trans_eq hN3c
     by_cases h6T : T.card = 6
     · rw [eq_of_subset_of_card_le hTX (by omega)]; dsimp only [Blk3]; omega
     · have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d hTne F3 (fun u hu => by
         by_cases hm : u ∈ N a₁ ∩ N a₂
         · rw [if_pos hm]; have huZ : u ∈ Z := hZ_eq.symm ▸ mem_inter.mpr ⟨hm, hTX hu⟩
           have := hdeg_bal u; have := (mem_filter.mp huZ).2; omega
         · rw [if_neg hm]; exact hdeg5N a₃ ha3H u (hTX hu))
       have hTN12 : (T ∩ N a₁).card + (T ∩ N a₂).card ≤ 7 := by
         have hsumX : (X ∩ N a₁).card + (X ∩ N a₂).card = 8 := by rw [inter_comm X (N a₁), inter_comm X (N a₂)]; omega
         obtain ⟨w, hwX, hwnT⟩ : ∃ w ∈ X, w ∉ T := by by_contra h; push Not at h; exact h6T ((card_le_card hTX).antisymm (card_le_card h) ▸ hN3c)
         have hw12 : w ∈ N a₁ ∨ w ∈ N a₂ := by by_contra hn; push Not at hn; rw [card_eq_zero] at hD3; exact notMem_empty w (hD3 ▸ mem_sdiff.mpr ⟨hwX, by rw [mem_union, not_or]; exact hn⟩)
         rcases hw12 with hw1 | hw2
         · have := card_lt_card (s := T ∩ N a₁) (t := X ∩ N a₁) ⟨inter_subset_inter hTX Subset.rfl, fun h => hwnT (mem_inter.mp (h (mem_inter.mpr ⟨hwX, hw1⟩))).1⟩
           have := card_le_card (inter_subset_inter hTX (Subset.rfl : N a₂ ⊆ N a₂)); omega
         · have := card_lt_card (s := T ∩ N a₂) (t := X ∩ N a₂) ⟨inter_subset_inter hTX Subset.rfl, fun h => hwnT (mem_inter.mp (h (mem_inter.mpr ⟨hwX, hw2⟩))).1⟩
           have := card_le_card (inter_subset_inter hTX (Subset.rfl : N a₁ ⊆ N a₁)); omega
       have h1 := hbl.1; have h2 := hbl.2.2.1; have h5 := hbl.2.2.2.2.2.1; dsimp only [Blk3] at h1 h2 h5 ⊢
       by_cases ht5 : T.card = 5; · have := h5 ht5; omega
       · omega)
   refine contradict_of_3stars hL hS'L hnot ha12 ha13 ha23 hG'_hit hb6.1 (cIn := cIn) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃)
     (by intro a ha b hb hne _; change a ∈ G_in at ha; change b ∈ G_in at hb; rw [hGeq, mem_singleton] at ha hb; exact (hne (ha.trans hb.symm)).elim)
     (by intro e he v hv; change e ∈ G_in at he; rw [hGeq, mem_singleton] at he; rw [he, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
     (by exact hf1i) (by exact hf2i) (by exact hf3i)
     (by intro u hu; have h := hf1m u hu; dsimp only [F1] at h; rw [mem_erase, mem_F13] at h; exact ⟨h.1.2, h.2, fun _ _ _ => h.1.1⟩)
     (by intro u hu; have h := hf2m u hu; dsimp only [F2] at h; rw [mem_erase, mem_F13] at h; exact ⟨h.1.2, h.2, fun _ _ _ => h.1.1⟩)
     (by intro u hu; have h := hf3m u hu; dsimp only [F3] at h; rw [mem_F13] at h
         refine ⟨h.1, fun hU => h.2 (mem_union_left _ (mem_union_left _ hU)), fun e he h3e => ?_⟩
         change e ∈ G_in at he; rw [hGeq, mem_singleton] at he; rw [he, mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact (ha13 h'.symm).elim; exact (ha23 h'.symm).elim])
     (by exact h12d)
     (by intro u hu; rw [mem_inter] at hu; intro heq; exact (hf3m u hu.2).2 (mem_union_left _ (mem_union_right _ (by rw [if_pos hu.1, mem_singleton]; exact heq.symm))))
     (by intro u hu; rw [mem_inter] at hu; intro heq; exact (hf3m u hu.2).2 (mem_union_right _ (by rw [if_pos hu.1, mem_singleton]; exact heq.symm)))
 by_cases hsafe : ((F1 ∩ F13 L c3 z1) \ B4).Nonempty
 · obtain ⟨γs, hγs⟩ := hsafe; rw [mem_sdiff, mem_inter] at hγs
   obtain ⟨f₁', hf1'i, hf1'm⟩ := hall_step1_pass hL hmax hb6 ((N a₁).erase z1) (F1.erase γs)
     (fun u hu => hdeg5N a₁ ha1H u (mem_of_mem_erase hu))
     (by rw [card_erase_of_mem hz1N1, card_erase_of_mem hγs.1.1]; omega) (Or.inl (by rw [card_erase_of_mem hγs.1.1]; omega))
   let f₁ : Fin 13 → Fin 13 := fun u => if u = z1 then γs else f₁' u
   have hf1i : Set.InjOn f₁ (N a₁ : Set (Fin 13)) :=
     (injOn_insert_ite hf1'i fun u hu heq => (mem_erase.mp (hf1'm u hu).1).1 heq.symm).mono fun u hu => by
       by_cases h : u = z1; exact mem_coe.mpr (h ▸ mem_insert_self _ _); exact mem_coe.mpr (mem_insert_of_mem (mem_erase.mpr ⟨h, mem_coe.mp hu⟩))
   have hf1m : ∀ u ∈ N a₁, f₁ u ∈ F1 ∧ f₁ u ∉ U3 L c3 u := fun u hu => by
     dsimp only [f₁]; by_cases h : u = z1; rw [if_pos h, h]; exact ⟨hγs.1.1, mem_F13.mp hγs.1.2⟩
     rw [if_neg h]; have hm := hf1'm u (mem_erase.mpr ⟨h, hu⟩); exact ⟨mem_of_mem_erase hm.1, hm.2⟩
   obtain ⟨f₂, hf2i, hf2m⟩ := hall_step2_pass hL hmax hb6 (N a₂) (N a₁) F2 f₁ hf1i
     (fun u hu => hdeg5N a₂ ha2H u hu) (Or.inr (Or.inl ⟨hF2c, by omega, by rw [inter_comm]; exact hN12_le4⟩))
   have h12d : ∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u := fun u hu => by rw [mem_inter] at hu; have h := (hf2m u hu.2).2; rw [if_pos hu.1, mem_insert, not_or] at h; exact (Ne.symm h.1)
   apply hfin1 f₁ f₂ hf1i hf2i hf1m (fun u hu => ⟨(hf2m u hu).1, fun hU => (hf2m u hu).2 (by split_ifs; exact mem_insert_of_mem hU; exact hU)⟩) h12d
   have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d (card_pos.mp (by omega : 0 < X.card)) F3 (fun u hu => by
     by_cases hm : u ∈ N a₁ ∩ N a₂; rw [if_pos hm]; have := hdeg_bal u; have := (mem_filter.mp (hZ_eq.symm ▸ mem_inter.mpr ⟨hm, hu⟩)).2; omega
     rw [if_neg hm]; exact hdeg5N a₃ ha3H u hu)
   set K6 := F3.filter (fun γ => ∀ u ∈ X, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   have hγs_nK : γs ∉ K6 := fun hK => hγs.2 (mem_filter.mpr ⟨mem_univ γs, by have := hbl.2.1 γs hK; omega⟩)
   have hsum7 : ∑ γ ∈ K6, (((X ∩ N a₁).filter (fun u => f₁ u = γ)).card + ((X ∩ N a₂).filter (fun u => f₂ u = γ)).card) ≤ 7 := by
     have hs1 : ∑ γ ∈ K6, ((X ∩ N a₁).filter (fun u => f₁ u = γ)).card ≤ (X ∩ N a₁).card - 1 := by
       have hle := sum_le_sum_of_subset_of_nonneg (f := fun γ => ((X ∩ N a₁).filter (fun u => f₁ u = γ)).card) (show K6 ⊆ univ.erase γs from fun γ hγ => mem_erase.mpr ⟨fun h => hγs_nK (h ▸ hγ), mem_univ γ⟩) (fun _ _ _ => Nat.zero_le _)
       have htot := (card_eq_sum_card_fiberwise (f := f₁) (s := X ∩ N a₁) (t := univ) fun _ _ => mem_univ _).symm
       rw [← add_sum_erase univ _ (mem_univ γs)] at htot
       have hpos : 1 ≤ ((X ∩ N a₁).filter (fun u => f₁ u = γs)).card := card_pos.mpr ⟨z1, mem_filter.mpr ⟨mem_inter.mpr ⟨hz1N3, hz1N1⟩, by simp [f₁]⟩⟩
       omega
     have hs2 : ∑ γ ∈ K6, ((X ∩ N a₂).filter (fun u => f₂ u = γ)).card ≤ (X ∩ N a₂).card :=
       (sum_le_sum_of_subset_of_nonneg (subset_univ K6) (fun _ _ _ => Nat.zero_le _)).trans_eq (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
     have hz1_pos : 1 ≤ (X ∩ N a₁).card := card_pos.mpr ⟨z1, mem_inter.mpr ⟨hz1N3, hz1N1⟩⟩
     have hsum8 : (X ∩ N a₁).card + (X ∩ N a₂).card = 8 := by rw [inter_comm X (N a₁), inter_comm X (N a₂)]; omega
     rw [sum_add_distrib]; omega
   have h12' := hbl.2.2.2.2.2.2 hN3c; dsimp only at h12'; dsimp only [K6] at hsum7 ⊢; omega
 · have hB4F_ge5 : 5 ≤ (B4 ∩ F13 L c3 z1).card := by
     have hsub : F1 ∩ F13 L c3 z1 ⊆ B4 ∩ F13 L c3 z1 := fun γ hγ => mem_inter.mpr ⟨by by_contra hn; exact hsafe ⟨γ, mem_sdiff.mpr ⟨hγ, hn⟩⟩, (mem_inter.mp hγ).2⟩
     have hci := card_union_add_card_inter F1 (F13 L c3 z1); have h13' : (F1 ∪ F13 L c3 z1).card ≤ 13 := (card_le_univ _).trans_eq (Fintype.card_fin 13)
     exact (by omega : 5 ≤ (F1 ∩ F13 L c3 z1).card).trans (card_le_card hsub)
   have hB4_disj : Disjoint B4 (U3 L c3 z1) := by
     rw [disjoint_left]; intro γ₀ hγ0B hγ0U
     have hpb := (bounded6_pair2Cost_bound hL hmax hb6 (X.erase z1)).2
     rw [card_erase_of_mem hz1N3, hN3c] at hpb
     have h0_3 : 3 ≤ ((X.erase z1).filter (fun u => γ₀ ∈ U3 L c3 u)).card := by
       have heq : (X.erase z1).filter (fun u => γ₀ ∈ U3 L c3 u) = (X.filter (fun u => γ₀ ∈ U3 L c3 u)).erase z1 := by ext u; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
       rw [heq]; have := pred_card_le_card_erase (s := X.filter (fun u => γ₀ ∈ U3 L c3 u)) (a := z1); have := (mem_filter.mp hγ0B).2; omega
     have hF4 : ∀ γ ∈ B4 ∩ F13 L c3 z1, 4 ≤ ((X.erase z1).filter (fun u => γ ∈ U3 L c3 u)).card := fun γ hγ => by
       have hnz : z1 ∉ X.filter (fun u => γ ∈ U3 L c3 u) := fun h => (mem_sdiff.mp (mem_inter.mp hγ).2).2 (mem_filter.mp h).2
       have heq : (X.erase z1).filter (fun u => γ ∈ U3 L c3 u) = X.filter (fun u => γ ∈ U3 L c3 u) := by
         ext u; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun hz => hnz (hz ▸ mem_filter.mpr h), h.1⟩, h.2⟩⟩
       rw [heq]; exact (mem_filter.mp (mem_inter.mp hγ).1).2
     have hsum_ge22 : 22 ≤ ∑ γ ∈ insert γ₀ (B4 ∩ F13 L c3 z1), pair2Cost ((X.erase z1).filter (fun u => γ ∈ U3 L c3 u)).card := by
       rw [sum_insert (fun h => (mem_F13.mp (mem_inter.mp h).2) hγ0U)]
       have h1 : 2 ≤ pair2Cost ((X.erase z1).filter (fun u => γ₀ ∈ U3 L c3 u)).card := (show 2 = pair2Cost 3 from rfl).trans_le (pair2Cost_mono h0_3)
       have h2 : 20 ≤ ∑ γ ∈ B4 ∩ F13 L c3 z1, pair2Cost ((X.erase z1).filter (fun u => γ ∈ U3 L c3 u)).card :=
         (by omega : 20 ≤ (B4 ∩ F13 L c3 z1).card * 4).trans ((by rw [sum_const, smul_eq_mul]; rfl : (B4 ∩ F13 L c3 z1).card * 4 = ∑ _γ ∈ B4 ∩ F13 L c3 z1, pair2Cost 4).trans_le (sum_le_sum fun γ hγ => pair2Cost_mono (hF4 γ hγ)))
       omega
     have hle20 := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert γ₀ (B4 ∩ F13 L c3 z1))) (fun _ _ _ => Nat.zero_le _)).trans hpb; omega
   obtain ⟨f₁, hf1i, hf1m⟩ := hall_step1_pass hL hmax hb6 (N a₁) F1 (fun u hu => hdeg5N a₁ ha1H u hu) (by omega) (Or.inl (by omega))
   obtain ⟨f₂, hf2i, hf2m⟩ := hall_step2_pass hL hmax hb6 (N a₂) (N a₁) F2 f₁ hf1i (fun u hu => hdeg5N a₂ ha2H u hu) (Or.inr (Or.inl ⟨hF2c, by omega, by rw [inter_comm]; exact hN12_le4⟩))
   have h12d : ∀ u ∈ N a₁ ∩ N a₂, f₁ u ≠ f₂ u := fun u hu => by rw [mem_inter] at hu; have h := (hf2m u hu.2).2; rw [if_pos hu.1, mem_insert, not_or] at h; exact (Ne.symm h.1)
   apply hfin1 f₁ f₂ hf1i hf2i hf1m (fun u hu => ⟨(hf2m u hu).1, fun hU => (hf2m u hu).2 (by split_ifs; exact mem_insert_of_mem hU; exact hU)⟩) h12d
   have hbl := blockers_2prev_linear hL hmax hb6 hf1i hf2i h12d (card_pos.mp (by omega : 0 < X.card)) F3 (fun u hu => by
     by_cases hm : u ∈ N a₁ ∩ N a₂; rw [if_pos hm]; have := hdeg_bal u; have := (mem_filter.mp (hZ_eq.symm ▸ mem_inter.mpr ⟨hm, hu⟩)).2; omega
     rw [if_neg hm]; exact hdeg5N a₃ ha3H u hu)
   set K6 := F3.filter (fun γ => ∀ u ∈ X, γ ∈ U3 L c3 u ∪ (if u ∈ N a₁ then {f₁ u} else ∅) ∪ (if u ∈ N a₂ then {f₂ u} else ∅))
   have hsub2 : K6 ⊆ {f₁ z1, f₂ z1} := fun γ hγ => by
     have hnz : γ ∉ U3 L c3 z1 := disjoint_left.mp hB4_disj (mem_filter.mpr ⟨mem_univ γ, by have := hbl.2.1 γ hγ; omega⟩)
     have hblk := (mem_filter.mp hγ).2 z1 hz1N3
     simp only [hz1N1, hz1N2, ↓reduceIte, mem_union, mem_singleton] at hblk
     rcases hblk with (hU | rfl) | rfl; exact (hnz hU).elim; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
   exact ((card_le_card hsub2).trans (card_pair_le2 _ _)).trans (by decide)
private lemma case_H9_3_a2_ein2 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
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
   (hZ2 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 2)
   (hGeq : (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2) = {{a₁, a₂}, {a₂, a₃}}) : False := by
 obtain ⟨hGin_sub, hGin_le3, hE2_le18, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {a₁, a₂, a₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 set Z := U.filter (fun u => deg G' u = 3)
 have ha1H : a₁ ∈ H9 := by simp [H9]
 have ha2H : a₂ ∈ H9 := by simp [H9]
 have ha3H : a₃ ∈ H9 := by simp [H9]
 have hd1 := hH9_deg a₁ (hH9_eq.symm ▸ ha1H)
 have hd2 := hH9_deg a₂ (hH9_eq.symm ▸ ha2H)
 have hd3 := hH9_deg a₃ (hH9_eq.symm ▸ ha3H)
 have hZ_sub_odd : Z ⊆ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1) := fun z hz => mem_filter.mpr ⟨mem_univ z, by rw [(mem_filter.mp hz).2]⟩
 have hG'le17 : G'.card ≤ 17 := by have := (card_le_card hZ_sub_odd).trans hodd_le; omega
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 have hdeg5N : ∀ h ∈ H9, ∀ u ∈ N h, deg (L3 L) u ≤ 5 := fun h _ u hu => by
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{h, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
   have := hdeg_bal u; omega
 have hU5N : ∀ h ∈ H9, ∀ u ∈ N h, (U3 L c3 u).card ≤ 5 ∧ 8 ≤ (F13 L c3 u).card := fun h hh u hu => by
   have := hdeg5N h hh u hu; rw [card_U3_eq hb6.1, card_F13_eq hb6.1]; omega
 obtain ⟨z1, z2, hz12, hz_eq⟩ := card_eq_two.mp hZ2
 have hz1m := hz_eq.symm ▸ mem_insert_self z1 {z2}
 have hz2m := hz_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z2)
 have hFz1 : 9 ≤ (F13 L c3 z1).card := by rw [card_F13_eq hb6.1]; have := hdeg_bal z1; have := (mem_filter.mp hz1m).2; omega
 have hW_le4 : (U3 L c3 z2).card ≤ 4 := by rw [card_U3_eq hb6.1]; have := hdeg_bal z2; have := (mem_filter.mp hz2m).2; omega
 set W := U3 L c3 z2
 have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N a₁ then 1 else 0) + (if u ∈ N a₂ then 1 else 0) + (if u ∈ N a₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hGin2 : G_in.card = 2 := by
   have hne : ({a₁, a₂} : Block) ≠ {a₂, a₃} := fun h => by have hm : a₁ ∈ ({a₂, a₃} : Block) := h ▸ mem_insert_self _ _; rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> [exact ha12 rfl; exact ha13 rfl]
   rw [hGeq, card_pair hne]
 have hG'16 : G'.card = 16 := by
   by_contra hne; have h17 : G'.card = 17 := by omega
   have hoddH : (H9.filter (fun v => deg G' v % 2 = 1)).Nonempty := by
     by_contra he; rw [not_nonempty_iff_eq_empty] at he
     have h1 : deg G' a₁ % 2 = 0 := by by_contra h; exact notMem_empty a₁ (he ▸ mem_filter.mpr ⟨ha1H, by omega⟩)
     have h2 : deg G' a₂ % 2 = 0 := by by_contra h; exact notMem_empty a₂ (he ▸ mem_filter.mpr ⟨ha2H, by omega⟩)
     have h3 : deg G' a₃ % 2 = 0 := by by_contra h; exact notMem_empty a₃ (he ▸ mem_filter.mpr ⟨ha3H, by omega⟩)
     omega
   have hdisj : Disjoint Z (H9.filter (fun v => deg G' v % 2 = 1)) := by rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
   have := (card_le_card (union_subset hZ_sub_odd (filter_subset_filter _ (subset_univ H9)))).trans hodd_le
   rw [card_union_of_disjoint hdisj] at this; have := card_pos.mpr hoddH; omega
 have h6 : ∀ x ∈ H9, deg G' x = 6 := fun x hx => by simp only [H9, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
 have hne_e : ({a₁, a₂} : Block) ≠ {a₂, a₃} := fun h => by
   have hm : a₁ ∈ ({a₂, a₃} : Block) := h ▸ mem_insert_self _ _; rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> [exact ha12 rfl; exact ha13 rfl]
 have hdin : deg G_in a₁ = 1 ∧ deg G_in a₂ = 2 ∧ deg G_in a₃ = 1 := by
   have h1 : inc G_in a₁ = {{a₁, a₂}} := by ext e; simp only [inc, hGeq, mem_filter, mem_insert, mem_singleton]; exact ⟨fun ⟨he, h⟩ => by rcases he with rfl | rfl; rfl; exfalso; rw [mem_insert, mem_singleton] at h; rcases h with h' | h' <;> [exact ha12 h'; exact ha13 h'], fun h => ⟨Or.inl h, h ▸ mem_insert_self _ _⟩⟩
   have h2 : inc G_in a₂ = {{a₁, a₂}, {a₂, a₃}} := by ext e; simp only [inc, hGeq, mem_filter, mem_insert, mem_singleton]; exact ⟨And.left, fun h => ⟨h, by rcases h with rfl | rfl <;> simp⟩⟩
   have h3 : inc G_in a₃ = {{a₂, a₃}} := by ext e; simp only [inc, hGeq, mem_filter, mem_insert, mem_singleton]; exact ⟨fun ⟨he, h⟩ => by rcases he with rfl | rfl; exfalso; rw [mem_insert, mem_singleton] at h; rcases h with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; rfl, fun h => ⟨Or.inr h, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
   rw [deg, deg, deg, h1, h2, h3, card_singleton, card_pair hne_e]; exact ⟨rfl, rfl, rfl⟩
 have hN1c : (N a₁).card = 5 := by have := hN_card a₁ ha1H; have := h6 a₁ ha1H; omega
 have hN2c : (N a₂).card = 4 := by have := hN_card a₂ ha2H; have := h6 a₂ ha2H; omega
 have hN3c : (N a₃).card = 5 := by have := hN_card a₃ ha3H; have := h6 a₃ ha3H; omega
 have hD1 : (N a₁ \ (N a₂ ∪ N a₃)).card = 0 :=
   h9_3_D_empty_perm a₁ a₂ a₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt (fun u hu => hno_deg1 a₁ ha1H (by have := h6 a₁ ha1H; omega) u hu)
 have hD2 : (N a₂ \ (N a₁ ∪ N a₃)).card = 0 :=
   h9_3_D_empty_perm a₂ a₁ a₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₂ ha2H (by have := h6 a₂ ha2H; omega) u hu)
 have hD3 : (N a₃ \ (N a₁ ∪ N a₂)).card = 0 :=
   h9_3_D_empty_perm a₃ a₁ a₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₃ ha3H (by have := h6 a₃ ha3H; omega) u hu)
 have hvenn := three_set_venn (N a₁) (N a₂) (N a₃); rw [← hZ_eq] at hvenn
 obtain ⟨u12, hu12_eq⟩ := card_eq_one.mp (by omega : ((N a₁ ∩ N a₂) \ N a₃).card = 1)
 obtain ⟨u23, hu23_eq⟩ := card_eq_one.mp (by omega : ((N a₂ ∩ N a₃) \ N a₁).card = 1)
 obtain ⟨v1, v2, hv12, hv_eq⟩ := card_eq_two.mp (by omega : ((N a₁ ∩ N a₃) \ N a₂).card = 2)
 have hu12m := hu12_eq.symm ▸ mem_singleton_self u12; have hu23m := hu23_eq.symm ▸ mem_singleton_self u23
 have hv1m := hv_eq.symm ▸ mem_insert_self v1 {v2}; have hv2m := hv_eq.symm ▸ mem_insert_of_mem (mem_singleton_self v2)
 set N1'' := ((N a₁).erase z2).erase z1; set N2'' := ((N a₂).erase z2).erase z1; set N3'' := ((N a₃).erase z2).erase z1
 have hN1'' : N1'' = {u12, v1, v2} := by
   ext u; simp only [N1'', mem_erase, mem_insert, mem_singleton]
   constructor
   · rintro ⟨hz1u, hz2u, hu1⟩; by_cases h2 : u ∈ N a₂ <;> by_cases h3 : u ∈ N a₃
     · exfalso; have : u ∈ ({z1, z2} : Block) := hz_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨hu1, h2⟩, h3⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact hz1u rfl; exact hz2u rfl]
     · exact Or.inl (mem_singleton.mp (hu12_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu1, h2⟩, h3⟩))
     · have hu_in : u ∈ ({v1, v2} : Block) := hv_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu1, h3⟩, h2⟩; exact Or.inr (by simpa using hu_in)
     · exfalso; rw [card_eq_zero] at hD1; exact notMem_empty u (hD1 ▸ mem_sdiff.mpr ⟨hu1, by rw [mem_union, not_or]; exact ⟨h2, h3⟩⟩)
   · rintro (rfl | rfl | rfl)
     · exact ⟨fun h => (mem_sdiff.mp hu12m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz1m)).2), fun h => (mem_sdiff.mp hu12m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz2m)).2), (mem_inter.mp (mem_sdiff.mp hu12m).1).1⟩
     · exact ⟨fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hv1m).1).1⟩
     · exact ⟨fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hv2m).1).1⟩
 have hN2'' : N2'' = {u12, u23} := by
   ext u; simp only [N2'', mem_erase, mem_insert, mem_singleton]
   constructor
   · rintro ⟨hz1u, hz2u, hu2⟩; by_cases h1 : u ∈ N a₁ <;> by_cases h3 : u ∈ N a₃
     · exfalso; have : u ∈ ({z1, z2} : Block) := hz_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, hu2⟩, h3⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact hz1u rfl; exact hz2u rfl]
     · exact Or.inl (mem_singleton.mp (hu12_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨h1, hu2⟩, h3⟩))
     · exact Or.inr (mem_singleton.mp (hu23_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu2, h3⟩, h1⟩))
     · exfalso; rw [card_eq_zero] at hD2; exact notMem_empty u (hD2 ▸ mem_sdiff.mpr ⟨hu2, by rw [mem_union, not_or]; exact ⟨h1, h3⟩⟩)
   · rintro (rfl | rfl)
     · exact ⟨fun h => (mem_sdiff.mp hu12m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz1m)).2), fun h => (mem_sdiff.mp hu12m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz2m)).2), (mem_inter.mp (mem_sdiff.mp hu12m).1).2⟩
     · exact ⟨fun h => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).1), fun h => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).1), (mem_inter.mp (mem_sdiff.mp hu23m).1).1⟩
 have hN3'' : N3'' = {u23, v1, v2} := by
   ext u; simp only [N3'', mem_erase, mem_insert, mem_singleton]
   constructor
   · rintro ⟨hz1u, hz2u, hu3⟩; by_cases h1 : u ∈ N a₁ <;> by_cases h2 : u ∈ N a₂
     · exfalso; have : u ∈ ({z1, z2} : Block) := hz_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, h2⟩, hu3⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact hz1u rfl; exact hz2u rfl]
     · have hu_in : u ∈ ({v1, v2} : Block) := hv_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨h1, hu3⟩, h2⟩; exact Or.inr (by simpa using hu_in)
     · exact Or.inl (mem_singleton.mp (hu23_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨h2, hu3⟩, h1⟩))
     · exfalso; rw [card_eq_zero] at hD3; exact notMem_empty u (hD3 ▸ mem_sdiff.mpr ⟨hu3, by rw [mem_union, not_or]; exact ⟨h1, h2⟩⟩)
   · rintro (rfl | rfl | rfl)
     · exact ⟨fun h => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).1), fun h => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).1), (mem_inter.mp (mem_sdiff.mp hu23m).1).2⟩
     · exact ⟨fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hv1m).1).2⟩
     · exact ⟨fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hv2m).1).2⟩
 have hne_12_23 : u12 ≠ u23 := fun h => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu12m).1).1)
 have hne_12_v1 : u12 ≠ v1 := fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu12m).1).2)
 have hne_12_v2 : u12 ≠ v2 := fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu12m).1).2)
 have hne_23_v1 : u23 ≠ v1 := fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu23m).1).1)
 have hne_23_v2 : u23 ≠ v2 := fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu23m).1).1)
 have hU1_3 : (U3 L c3 a₁).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg a₁ (hH9_eq.symm ▸ ha1H)).2
 have hU2_3 : (U3 L c3 a₂).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg a₂ (hH9_eq.symm ▸ ha2H)).2
 have hU3_3 : (U3 L c3 a₃).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg a₃ (hH9_eq.symm ▸ ha3H)).2
 have hu12_5 := (hU5N a₁ ha1H u12 (mem_inter.mp (mem_sdiff.mp hu12m).1).1).1
 have hu23_5 := (hU5N a₂ ha2H u23 (mem_inter.mp (mem_sdiff.mp hu23m).1).1).1
 have hv1_5 := (hU5N a₁ ha1H v1 (mem_inter.mp (mem_sdiff.mp hv1m).1).1).1
 have hv1_F := (hU5N a₁ ha1H v1 (mem_inter.mp (mem_sdiff.mp hv1m).1).1).2
 have hv2_5 := (hU5N a₁ ha1H v2 (mem_inter.mp (mem_sdiff.mp hv2m).1).1).1
 have hv2_F := (hU5N a₁ ha1H v2 (mem_inter.mp (mem_sdiff.mp hv2m).1).1).2
 have hfin_P3 : ∀ (c12 c23 c1u12 c2u12 c2u23 c3u23 c1v1 c3v1 c1v2 c3v2 : Fin 13),
     c12 ≠ c23 → c12 ∉ U3 L c3 a₁ → c12 ∉ U3 L c3 a₂ → c23 ∉ U3 L c3 a₂ → c23 ∉ U3 L c3 a₃ →
     (c1u12 ∉ U3 L c3 a₁ ∧ c1u12 ∉ U3 L c3 u12 ∧ c1u12 ≠ c12) →
     (c2u12 ∉ U3 L c3 a₂ ∧ c2u12 ∉ U3 L c3 u12 ∧ c2u12 ≠ c12 ∧ c2u12 ≠ c23 ∧ c2u12 ≠ c1u12) →
     (c2u23 ∉ U3 L c3 a₂ ∧ c2u23 ∉ U3 L c3 u23 ∧ c2u23 ≠ c12 ∧ c2u23 ≠ c23 ∧ c2u23 ≠ c2u12) →
     (c3u23 ∉ U3 L c3 a₃ ∧ c3u23 ∉ U3 L c3 u23 ∧ c3u23 ≠ c23 ∧ c3u23 ≠ c2u23) →
     (c1v1 ∉ U3 L c3 a₁ ∧ c1v1 ∉ U3 L c3 v1 ∧ c1v1 ≠ c12 ∧ c1v1 ≠ c1u12) →
     (c3v1 ∉ U3 L c3 a₃ ∧ c3v1 ∉ U3 L c3 v1 ∧ c3v1 ≠ c23 ∧ c3v1 ≠ c3u23 ∧ c3v1 ≠ c1v1) →
     (c1v2 ∉ U3 L c3 a₁ ∧ c1v2 ∉ U3 L c3 v2 ∧ c1v2 ≠ c12 ∧ c1v2 ≠ c1u12 ∧ c1v2 ≠ c1v1) →
     (c3v2 ∉ U3 L c3 a₃ ∧ c3v2 ∉ U3 L c3 v2 ∧ c3v2 ≠ c23 ∧ c3v2 ≠ c3u23 ∧ c3v2 ≠ c3v1 ∧ c3v2 ≠ c1v2) →
     ((U3 L c3 a₂ ∪ {c12, c23, c2u12, c2u23}) ∩ (U3 L c3 a₃ ∪ {c23, c3u23, c3v1, c3v2})).card ≤ 6 →
     (W.card = 4 → 1 ≤ ((U3 L c3 a₁ ∪ {c12, c1u12, c1v1, c1v2}) ∩ W).card ∧
       1 ≤ ((U3 L c3 a₂ ∪ {c12, c23, c2u12, c2u23}) ∩ W).card ∧
       1 ≤ ((U3 L c3 a₃ ∪ {c23, c3u23, c3v1, c3v2}) ∩ W).card ∧
       (2 ≤ ((U3 L c3 a₁ ∪ {c12, c1u12, c1v1, c1v2}) ∩ W).card ∨ 2 ≤ ((U3 L c3 a₂ ∪ {c12, c23, c2u12, c2u23}) ∩ W).card ∨ 2 ≤ ((U3 L c3 a₃ ∪ {c23, c3u23, c3v1, c3v2}) ∩ W).card)) →
     (W.card = 3 → 1 ≤ ((U3 L c3 a₁ ∪ {c12, c1u12, c1v1, c1v2}) ∩ W).card ∨ 1 ≤ ((U3 L c3 a₂ ∪ {c12, c23, c2u12, c2u23}) ∩ W).card ∨ 1 ≤ ((U3 L c3 a₃ ∪ {c23, c3u23, c3v1, c3v2}) ∩ W).card) → False := by
   intro c12 c23 c1u12 c2u12 c2u23 c3u23 c1v1 c3v1 c1v2 c3v2 hc123 h12_1 h12_2 h23_2 h23_3
     h1u12 h2u12 h2u23 h3u23 h1v1 h3v1 h1v2 h3v2 hI23 hW4 hW3
   let cIn : Block → Fin 13 := fun e => if e = {a₁, a₂} then c12 else c23
   let f₁ : Fin 13 → Fin 13 := fun u => if u = u12 then c1u12 else if u = v1 then c1v1 else c1v2
   let f₂ : Fin 13 → Fin 13 := fun u => if u = u12 then c2u12 else c2u23
   let f₃ : Fin 13 → Fin 13 := fun u => if u = u23 then c3u23 else if u = v1 then c3v1 else c3v2
   set B1 := U3 L c3 a₁ ∪ {c12, c1u12, c1v1, c1v2}
   set B2 := U3 L c3 a₂ ∪ {c12, c23, c2u12, c2u23}
   set B3 := U3 L c3 a₃ ∪ {c23, c3u23, c3v1, c3v2}
   have hB1c : B1.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_quad_le4 _ _ _ _))
   have hB2c : B2.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_quad_le4 _ _ _ _))
   have hB3c : B3.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_quad_le4 _ _ _ _))
   refine contradict_of_3stars_z12 hL hS'L hnot ha12 ha13 ha23 hz12 hG'_hit hb6.1 (cIn := cIn) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (B₁ := B1) (B₂ := B2) (B₃ := B3)
     (by intro a ha b hb hne _; change a ∈ G_in at ha; change b ∈ G_in at hb; rw [hGeq, mem_insert, mem_singleton] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl; exact (hne rfl).elim; dsimp only [cIn]; rw [if_pos rfl, if_neg hne_e.symm]; exact hc123; dsimp only [cIn]; rw [if_neg hne_e.symm, if_pos rfl]; exact hc123.symm; exact (hne rfl).elim)
     (by intro e he v hv; change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; dsimp only [cIn]; rw [if_pos rfl]; rw [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption; dsimp only [cIn]; rw [if_neg hne_e.symm]; rw [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
     (by change Set.InjOn f₁ (N1'' : Set (Fin 13)); rw [hN1'']
         exact injOn_insert_ite (injOn_insert_ite (fun x hx y hy _ => (mem_singleton.mp (mem_coe.mp hx)).trans (mem_singleton.mp (mem_coe.mp hy)).symm)
           (fun _ _ => Ne.symm h1v2.2.2.2.2))
           (fun u hu => by rcases mem_insert.mp hu with rfl | hu; simp [Ne.symm h1v1.2.2.2]; rw [mem_singleton.mp hu, if_neg hv12.symm]; exact (Ne.symm h1v2.2.2.2.1)))
     (by dsimp only; rw [show ((N a₂).erase z2).erase z1 = {u12, u23} from hN2'']
         exact injOn_insert_ite (fun x hx y hy _ => (mem_singleton.mp (mem_coe.mp hx)).trans (mem_singleton.mp (mem_coe.mp hy)).symm)
           (fun _ _ => h2u23.2.2.2.2.symm))
     (by change Set.InjOn f₃ (N3'' : Set (Fin 13)); rw [hN3'']
         exact injOn_insert_ite (injOn_insert_ite (fun x hx y hy _ => (mem_singleton.mp (mem_coe.mp hx)).trans (mem_singleton.mp (mem_coe.mp hy)).symm)
           (fun _ _ => h3v2.2.2.2.2.1.symm))
           (fun u hu => by rcases mem_insert.mp hu with rfl | hu; simp [h3v1.2.2.2.1.symm]; rw [mem_singleton.mp hu, if_neg hv12.symm]; exact h3v2.2.2.2.1.symm))
     (by intro u hu; change u ∈ N1'' at hu; rw [hN1''] at hu; simp only [mem_insert, mem_singleton] at hu
         rcases hu with rfl | rfl | rfl
         · exact ⟨by simp [f₁, h1u12.1], by simp [f₁, h1u12.2.1], fun e he h1e => by change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; simp [f₁, cIn, h1u12.2.2]; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']⟩
         · exact ⟨by simp [f₁, hne_12_v1.symm, h1v1.1], by simp [f₁, hne_12_v1.symm, h1v1.2.1], fun e he h1e => by change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; simp [f₁, cIn, hne_12_v1.symm, h1v1.2.2.1]; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']⟩
         · exact ⟨by simp [f₁, hne_12_v2.symm, hv12.symm, h1v2.1], by simp [f₁, hne_12_v2.symm, hv12.symm, h1v2.2.1], fun e he h1e => by change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; simp [f₁, cIn, hne_12_v2.symm, hv12.symm, h1v2.2.2.1]; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']⟩)
     (by intro u hu; change u ∈ N2'' at hu; rw [hN2''] at hu; simp only [mem_insert, mem_singleton] at hu
         rcases hu with rfl | rfl
         · exact ⟨by simp [f₂, h2u12.1], by simp [f₂, h2u12.2.1], fun e he _ => by change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; simp [f₂, cIn, h2u12.2.2.1]; simp [f₂, cIn, hne_e.symm, h2u12.2.2.2.1]⟩
         · exact ⟨by simp [f₂, hne_12_23.symm, h2u23.1], by simp [f₂, hne_12_23.symm, h2u23.2.1], fun e he _ => by change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; simp [f₂, cIn, hne_12_23.symm, h2u23.2.2.1]; simp [f₂, cIn, hne_12_23.symm, hne_e.symm, h2u23.2.2.2.1]⟩)
     (by intro u hu; change u ∈ N3'' at hu; rw [hN3''] at hu; simp only [mem_insert, mem_singleton] at hu
         rcases hu with rfl | rfl | rfl
         · exact ⟨by simp [f₃, h3u23.1], by simp [f₃, h3u23.2.1], fun e he h3e => by change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; simp [f₃, cIn, hne_e.symm, h3u23.2.2.1]⟩
         · exact ⟨by simp [f₃, hne_23_v1.symm, h3v1.1], by simp [f₃, hne_23_v1.symm, h3v1.2.1], fun e he h3e => by change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; simp [f₃, cIn, hne_23_v1.symm, hne_e.symm, h3v1.2.2.1]⟩
         · exact ⟨by simp [f₃, hne_23_v2.symm, hv12.symm, h3v2.1], by simp [f₃, hne_23_v2.symm, hv12.symm, h3v2.2.1], fun e he h3e => by change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; simp [f₃, cIn, hne_23_v2.symm, hv12.symm, hne_e.symm, h3v2.2.2.1]⟩)
     (by intro u hu; change u ∈ N1'' ∩ N2'' at hu; rw [hN1'', hN2''] at hu; rw [mem_inter] at hu; simp only [mem_insert, mem_singleton] at hu
         rcases hu.2 with rfl | rfl; simp [f₁, f₂, h2u12.2.2.2.2.symm]; exfalso; rcases hu.1 with h | h | h <;> [exact hne_12_23 h.symm; exact hne_23_v1 h; exact hne_23_v2 h])
     (by intro u hu; change u ∈ N1'' ∩ N3'' at hu; rw [hN1'', hN3''] at hu; rw [mem_inter] at hu; simp only [mem_insert, mem_singleton] at hu
         rcases hu.1 with rfl | rfl | rfl; exfalso; rcases hu.2 with h | h | h <;> [exact hne_12_23 h; exact hne_12_v1 h; exact hne_12_v2 h]; simp [f₁, f₃, hne_12_v1.symm, hne_23_v1.symm, h3v1.2.2.2.2.symm]; simp [f₁, f₃, hne_12_v2.symm, hne_23_v2.symm, hv12.symm, h3v2.2.2.2.2.2.symm])
     (by intro u hu; change u ∈ N2'' ∩ N3'' at hu; rw [hN2'', hN3''] at hu; rw [mem_inter] at hu; simp only [mem_insert, mem_singleton] at hu
         rcases hu.1 with rfl | rfl; exfalso; rcases hu.2 with h | h | h <;> [exact hne_12_23 h; exact hne_12_v1 h; exact hne_12_v2 h]; simp [f₂, f₃, hne_12_23.symm, h3u23.2.2.2.symm])
     (by intro x hx; change x ∈ U3 L c3 a₁ ∪ (inc G_in a₁).image cIn ∪ N1''.image f₁ at hx; rw [hN1''] at hx; simp only [B1, inc, hGeq, mem_union, mem_image, mem_filter, mem_insert, mem_singleton] at hx ⊢
         rcases hx with (h | ⟨e, ⟨rfl | rfl, h1e⟩, rfl⟩) | ⟨u, rfl | rfl | rfl, rfl⟩
         · exact Or.inl h
         · simp [cIn]
         · exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']
         · simp [f₁]
         · simp [f₁, hne_12_v1.symm]
         · simp [f₁, hne_12_v2.symm, hv12.symm])
     (by intro x hx; change x ∈ U3 L c3 a₂ ∪ (inc G_in a₂).image cIn ∪ N2''.image f₂ at hx; rw [hN2''] at hx; simp only [B2, inc, hGeq, mem_union, mem_image, mem_filter, mem_insert, mem_singleton] at hx ⊢
         rcases hx with (h | ⟨e, ⟨rfl | rfl, _⟩, rfl⟩) | ⟨u, rfl | rfl, rfl⟩
         · exact Or.inl h
         · simp [cIn]
         · simp [cIn, hne_e.symm]
         · simp [f₂]
         · simp [f₂, hne_12_23.symm])
     (by intro x hx; change x ∈ U3 L c3 a₃ ∪ (inc G_in a₃).image cIn ∪ N3''.image f₃ at hx; rw [hN3''] at hx; simp only [B3, inc, hGeq, mem_union, mem_image, mem_filter, mem_insert, mem_singleton] at hx ⊢
         rcases hx with (h | ⟨e, ⟨rfl | rfl, h3e⟩, rfl⟩) | ⟨u, rfl | rfl | rfl, rfl⟩
         · exact Or.inl h
         · exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]
         · simp [cIn, hne_e.symm]
         · simp [f₃]
         · simp [f₃, hne_23_v1.symm]
         · simp [f₃, hne_23_v2.symm, hv12.symm])
     (by omega) hB2c hB3c hI23 hFz1 hW_le4
     (fun hw4 => by have h := hW4 hw4; refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩; rcases h.2.2.2 with a | b | c; exact Or.inl ⟨hB1c, a⟩; exact Or.inr (Or.inl b); exact Or.inr (Or.inr c))
     (fun hw3 => by rcases hW3 hw3 with a | b | c; exact Or.inl ⟨hB1c, a⟩; exact Or.inr (Or.inl b); exact Or.inr (Or.inr c))
 have hgreedy_std : ∀ (c12 c23 : Fin 13), c12 ≠ c23 → c12 ∉ U3 L c3 a₁ → c12 ∉ U3 L c3 a₂ → c23 ∉ U3 L c3 a₂ → c23 ∉ U3 L c3 a₃ →
     (W.card = 4 → 1 ≤ ((insert c12 (U3 L c3 a₁)) ∩ W).card ∧ 1 ≤ ((U3 L c3 a₂ ∪ {c12, c23}) ∩ W).card ∧ 1 ≤ ((insert c23 (U3 L c3 a₃)) ∩ W).card ∧
       (2 ≤ ((insert c12 (U3 L c3 a₁)) ∩ W).card ∨ 2 ≤ ((U3 L c3 a₂ ∪ {c12, c23}) ∩ W).card ∨ 2 ≤ ((insert c23 (U3 L c3 a₃)) ∩ W).card)) →
     (W.card = 3 → 1 ≤ ((insert c12 (U3 L c3 a₁)) ∩ W).card ∨ 1 ≤ ((U3 L c3 a₂ ∪ {c12, c23}) ∩ W).card ∨ 1 ≤ ((insert c23 (U3 L c3 a₃)) ∩ W).card) → False := by
   intro c12 c23 hc123 h12_1 h12_2 h23_2 h23_3 hW4 hW3
   obtain ⟨c1u12, h1u12a, h1u12b⟩ := hpick2 (insert c12 (U3 L c3 a₁)) (U3 L c3 u12) ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans (by omega))
   obtain ⟨c2u12, h2u12a, h2u12b⟩ := hpick2 (U3 L c3 a₂ ∪ {c12, c23}) (insert c1u12 (U3 L c3 u12)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_pair_le2 _ _))) (card_insert_le _ _)).trans (by omega))
   obtain ⟨c2u23, h2u23a, h2u23b⟩ := hpick2 (U3 L c3 a₂ ∪ {c12, c23, c2u12}) (U3 L c3 u23) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_triple_le3 _ _ _))) le_rfl).trans (by omega))
   obtain ⟨c3u23, h3u23a, h3u23b⟩ := hpick2 (insert c23 (U3 L c3 a₃)) (insert c2u23 (U3 L c3 u23)) ((Nat.add_le_add (card_insert_le _ _) (card_insert_le _ _)).trans (by omega))
   set Blk2 := U3 L c3 a₂ ∪ {c12, c23, c2u12, c2u23}; set Blk3p := U3 L c3 a₃ ∪ {c23, c3u23}
   obtain ⟨c3v1, hc3v1, hI23⟩ := pick_avoid_set Blk2 Blk3p (F13 L c3 v1) ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_quad_le4 _ _ _ _))) ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_pair_le2 _ _))) hv1_F
   rw [mem_inter, mem_sdiff] at hc3v1
   obtain ⟨c1v1, h1v1a, h1v1b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c1u12}) (insert c3v1 (U3 L c3 v1)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_pair_le2 _ _))) (card_insert_le _ _)).trans (by omega))
   obtain ⟨c1v2, h1v2a, h1v2b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c1u12, c1v1}) (U3 L c3 v2) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_triple_le3 _ _ _))) le_rfl).trans (by omega))
   obtain ⟨c3v2, h3v2a, h3v2b⟩ := hpick2 (U3 L c3 a₃ ∪ {c23, c3u23, c3v1}) (insert c1v2 (U3 L c3 v2)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
   simp only [Blk3p, mem_insert, mem_union, mem_singleton, not_or] at h1u12a h2u12a h2u12b h2u23a h3u23a h3u23b hc3v1 h1v1a h1v1b h1v2a h3v2a h3v2b
   have hB3eq : Blk3p ∪ {c3v1, c3v2} = U3 L c3 a₃ ∪ {c23, c3u23, c3v1, c3v2} := upair_22 _ _ _ _ _
   have hs1 : insert c12 (U3 L c3 a₁) ⊆ U3 L c3 a₁ ∪ {c12, c1u12, c1v1, c1v2} := ins_sub_u4 _ _ _ _ _
   have hs2 : U3 L c3 a₂ ∪ {c12, c23} ⊆ U3 L c3 a₂ ∪ {c12, c23, c2u12, c2u23} := u2_sub_u4 _ _ _ _ _
   have hs3 : insert c23 (U3 L c3 a₃) ⊆ U3 L c3 a₃ ∪ {c23, c3u23, c3v1, c3v2} := ins_sub_u4 _ _ _ _ _
   refine hfin_P3 c12 c23 c1u12 c2u12 c2u23 c3u23 c1v1 c3v1 c1v2 c3v2 hc123 h12_1 h12_2 h23_2 h23_3
     ⟨h1u12a.2, h1u12b, h1u12a.1⟩ ⟨h2u12a.1, h2u12b.2, h2u12a.2.1, h2u12a.2.2, h2u12b.1⟩
     ⟨h2u23a.1, h2u23b, h2u23a.2.1, h2u23a.2.2.1, h2u23a.2.2.2⟩ ⟨h3u23a.2, h3u23b.2, h3u23a.1, h3u23b.1⟩
     ⟨h1v1a.1, h1v1b.2, h1v1a.2.1, h1v1a.2.2⟩ ⟨hc3v1.1.2.1, mem_F13.mp hc3v1.2, hc3v1.1.2.2.1, hc3v1.1.2.2.2, (Ne.symm h1v1b.1)⟩
     ⟨h1v2a.1, h1v2b, h1v2a.2.1, h1v2a.2.2.1, h1v2a.2.2.2⟩ ⟨h3v2a.1, h3v2b.2, h3v2a.2.1, h3v2a.2.2.1, h3v2a.2.2.2, h3v2b.1⟩
     (hB3eq ▸ hI23 c3v2)
     (fun hw4 => by have h := hW4 hw4; refine ⟨h.1.trans (card_le_card (inter_subset_inter hs1 Subset.rfl)), h.2.1.trans (card_le_card (inter_subset_inter hs2 Subset.rfl)), h.2.2.1.trans (card_le_card (inter_subset_inter hs3 Subset.rfl)), ?_⟩
                    rcases h.2.2.2 with a | b | c; exact Or.inl (a.trans (card_le_card (inter_subset_inter hs1 Subset.rfl))); exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter hs2 Subset.rfl)))); exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter hs3 Subset.rfl)))))
     (fun hw3 => by rcases hW3 hw3 with a | b | c; exact Or.inl (a.trans (card_le_card (inter_subset_inter hs1 Subset.rfl))); exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter hs2 Subset.rfl)))); exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter hs3 Subset.rfl)))))
 by_cases hW4 : W.card = 4
 · rcases pick_P3_hitting_W (U3 L c3 a₁) (U3 L c3 a₂) (U3 L c3 a₃) W hU1_3 hU2_3 hU3_3 hW4 with
       ⟨c12, c23, hne, h12a, h12b, h23a, h23b, hw1, hw2, hw3, hwm⟩ | ⟨hA1e, hA3e, hA2_3⟩
   · exact hgreedy_std c12 c23 hne h12a h12b h23a h23b (fun _ => ⟨hw1, hw2, hw3, hwm⟩) (fun h => by omega)
   · obtain ⟨c12, hc12⟩ := card_pos.mp (by rw [card_sdiff]; have : (U3 L c3 a₂ ∩ W).card = 3 := hA2_3; omega : 0 < (W \ U3 L c3 a₂).card); rw [mem_sdiff] at hc12
     have h12_1 : c12 ∉ U3 L c3 a₁ := fun h => notMem_empty c12 (hA1e ▸ mem_inter.mpr ⟨h, hc12.1⟩)
     have hWsub2 : W ⊆ insert c12 (U3 L c3 a₂) := by
       have hsub : W.erase c12 ⊆ U3 L c3 a₂ ∩ W := (eq_of_subset_of_card_le (fun x hx => mem_erase.mpr ⟨fun h => by have hx1 := (mem_inter.mp hx).1; rw [h] at hx1; exact hc12.2 hx1, (mem_inter.mp hx).2⟩) (by rw [card_erase_of_mem hc12.1, hW4, hA2_3])).symm.subset
       intro x hx; by_cases h : x = c12; exact h ▸ mem_insert_self _ _; exact mem_insert_of_mem (mem_inter.mp (hsub (mem_erase.mpr ⟨h, hx⟩))).1
     obtain ⟨c23, h23_2, h23_3⟩ := hpick2 (insert c12 (U3 L c3 a₂)) (U3 L c3 a₃) ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans (by omega))
     rw [mem_insert, not_or] at h23_2
     obtain ⟨c1u12, h1u12a, h1u12b⟩ := hpick2 (insert c12 (U3 L c3 a₁)) (U3 L c3 u12) ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans (by omega))
     obtain ⟨c2u12, h2u12a, h2u12b⟩ := hpick2 (U3 L c3 a₂ ∪ {c12, c23}) (insert c1u12 (U3 L c3 u12)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_pair_le2 _ _))) (card_insert_le _ _)).trans (by omega))
     obtain ⟨c2u23, h2u23a, h2u23b⟩ := hpick2 (U3 L c3 a₂ ∪ {c12, c23, c2u12}) (U3 L c3 u23) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_triple_le3 _ _ _))) le_rfl).trans (by omega))
     simp only [mem_insert, mem_union, mem_singleton, not_or] at h1u12a h2u12a h2u12b h2u23a
     have hT3 : ({u23, v1, v2} : Block).card = 3 := by rw [card_insert_of_notMem, card_pair hv12]; simp [hne_23_v1, hne_23_v2]
     have hb0 := (blockers_0prev_le hL hmax hb6 (T := {u23, v1, v2}) (by simp) (fun u hu => by have := card_U3_eq hb6.1 u; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> omega)).2.1 (Or.inl hT3)
     obtain ⟨wh, hwh⟩ := card_pos.mp (by rw [card_sdiff]; have := (card_le_card (inter_subset_left (s₁ := univ.filter (fun γ => ∀ u ∈ ({u23, v1, v2} : Block), γ ∈ U3 L c3 u)) (s₂ := W))).trans hb0; omega : 0 < (W \ (univ.filter (fun γ => ∀ u ∈ ({u23, v1, v2} : Block), γ ∈ U3 L c3 u))).card)
     rw [mem_sdiff, mem_filter] at hwh
     have hwh_n3 : wh ∉ U3 L c3 a₃ := fun h => notMem_empty wh (hA3e ▸ mem_inter.mpr ⟨h, hwh.1⟩)
     have hwh_n23 : wh ≠ c23 := fun h => by have := hWsub2 hwh.1; rw [mem_insert] at this; rcases this with rfl | h2 <;> [exact h23_2.1 h.symm; exact h23_2.2 (h ▸ h2)]
     have hwh_nc2u23 : wh ≠ c2u23 := fun h => by have := hWsub2 hwh.1; rw [mem_insert] at this; rcases this with rfl | h2 <;> [exact h2u23a.2.1 h.symm; exact h2u23a.1 (h ▸ h2)]
     set Blk2 := U3 L c3 a₂ ∪ {c12, c23, c2u12, c2u23}
     have hB2_7 : Blk2.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_quad_le4 _ _ _ _))
     have hw2_ge2 : 2 ≤ (Blk2 ∩ W).card := by rw [inter_eq_right.mpr fun x hx => by have := hWsub2 hx; rw [mem_insert] at this; rcases this with rfl | h2; simp [Blk2]; simp [Blk2, h2], hW4]; norm_num
     have hw1_ge1 : ∀ x y z : Fin 13, 1 ≤ ((U3 L c3 a₁ ∪ {c12, x, y, z}) ∩ W).card := fun x y z => card_pos.mpr ⟨c12, mem_inter.mpr ⟨mem_union_right _ (mem_insert_self _ _), hc12.1⟩⟩
     set Blk3p := U3 L c3 a₃ ∪ {c23, wh}
     have hB3p_5 : Blk3p.card ≤ 5 := (card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_pair_le2 _ _))
     by_cases hu23_ok : wh ∉ U3 L c3 u23
     · obtain ⟨c3v1, hc3v1, hI23⟩ := pick_avoid_set Blk2 Blk3p (F13 L c3 v1) hB2_7 hB3p_5 hv1_F; rw [mem_inter, mem_sdiff] at hc3v1
       obtain ⟨c1v1, h1v1a, h1v1b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c1u12}) (insert c3v1 (U3 L c3 v1)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_pair_le2 _ _))) (card_insert_le _ _)).trans (by omega))
       obtain ⟨c1v2, h1v2a, h1v2b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c1u12, c1v1}) (U3 L c3 v2) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_triple_le3 _ _ _))) le_rfl).trans (by omega))
       obtain ⟨c3v2, h3v2a, h3v2b⟩ := hpick2 (U3 L c3 a₃ ∪ {c23, wh, c3v1}) (insert c1v2 (U3 L c3 v2)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
       simp only [Blk3p, mem_insert, mem_union, mem_singleton, not_or] at hc3v1 h1v1a h1v1b h1v2a h3v2a h3v2b
       have hB3eq : Blk3p ∪ {c3v1, c3v2} = U3 L c3 a₃ ∪ {c23, wh, c3v1, c3v2} := upair_22 _ _ _ _ _
       exact hfin_P3 c12 c23 c1u12 c2u12 c2u23 wh c1v1 c3v1 c1v2 c3v2 (Ne.symm h23_2.1) h12_1 hc12.2 h23_2.2 h23_3
         ⟨h1u12a.2, h1u12b, h1u12a.1⟩ ⟨h2u12a.1, h2u12b.2, h2u12a.2.1, h2u12a.2.2, h2u12b.1⟩
         ⟨h2u23a.1, h2u23b, h2u23a.2.1, h2u23a.2.2.1, h2u23a.2.2.2⟩ ⟨hwh_n3, hu23_ok, hwh_n23, hwh_nc2u23⟩
         ⟨h1v1a.1, h1v1b.2, h1v1a.2.1, h1v1a.2.2⟩ ⟨hc3v1.1.2.1, mem_F13.mp hc3v1.2, hc3v1.1.2.2.1, hc3v1.1.2.2.2, (Ne.symm h1v1b.1)⟩
         ⟨h1v2a.1, h1v2b, h1v2a.2.1, h1v2a.2.2.1, h1v2a.2.2.2⟩ ⟨h3v2a.1, h3v2b.2, h3v2a.2.1, h3v2a.2.2.1, h3v2a.2.2.2, h3v2b.1⟩
         (hB3eq ▸ hI23 c3v2) (fun _ => ⟨hw1_ge1 _ _ _, by dsimp only [Blk2] at hw2_ge2; omega, card_pos.mpr ⟨wh, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)), hwh.1⟩⟩, Or.inr (Or.inl hw2_ge2)⟩) (fun h => by omega)
     · by_cases hv1_ok : wh ∉ U3 L c3 v1
       · obtain ⟨c1v1, h1v1a, h1v1b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c1u12}) (insert wh (U3 L c3 v1)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_pair_le2 _ _))) (card_insert_le _ _)).trans (by omega))
         obtain ⟨c3v2, hc3v2, hI23⟩ := pick_avoid_set Blk2 Blk3p (F13 L c3 v2) hB2_7 hB3p_5 hv2_F; rw [mem_inter, mem_sdiff] at hc3v2
         obtain ⟨c1v2, h1v2a, h1v2b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c1u12, c1v1}) (insert c3v2 (U3 L c3 v2)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
         obtain ⟨c3u23, h3u23a, h3u23b⟩ := hpick2 (U3 L c3 a₃ ∪ {c23, wh, c3v2}) (insert c2u23 (U3 L c3 u23)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
         simp only [Blk3p, mem_insert, mem_union, mem_singleton, not_or] at h1v1a h1v1b hc3v2 h1v2a h1v2b h3u23a h3u23b
         have hB3eq : Blk3p ∪ {c3v2, c3u23} = U3 L c3 a₃ ∪ {c23, c3u23, wh, c3v2} := upair_22_swap _ _ _ _ _
         exact hfin_P3 c12 c23 c1u12 c2u12 c2u23 c3u23 c1v1 wh c1v2 c3v2 (Ne.symm h23_2.1) h12_1 hc12.2 h23_2.2 h23_3
           ⟨h1u12a.2, h1u12b, h1u12a.1⟩ ⟨h2u12a.1, h2u12b.2, h2u12a.2.1, h2u12a.2.2, h2u12b.1⟩
           ⟨h2u23a.1, h2u23b, h2u23a.2.1, h2u23a.2.2.1, h2u23a.2.2.2⟩ ⟨h3u23a.1, h3u23b.2, h3u23a.2.1, h3u23b.1⟩
           ⟨h1v1a.1, h1v1b.2, h1v1a.2.1, h1v1a.2.2⟩ ⟨hwh_n3, hv1_ok, hwh_n23, (Ne.symm h3u23a.2.2.1), (Ne.symm h1v1b.1)⟩
           ⟨h1v2a.1, h1v2b.2, h1v2a.2.1, h1v2a.2.2.1, h1v2a.2.2.2⟩ ⟨hc3v2.1.2.1, mem_F13.mp hc3v2.2, hc3v2.1.2.2.1, (Ne.symm h3u23a.2.2.2), hc3v2.1.2.2.2, (Ne.symm h1v2b.1)⟩
           (hB3eq ▸ hI23 c3u23) (fun _ => ⟨hw1_ge1 _ _ _, by dsimp only [Blk2] at hw2_ge2; omega, card_pos.mpr ⟨wh, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), hwh.1⟩⟩, Or.inr (Or.inl hw2_ge2)⟩) (fun h => by omega)
       · have hv2_ok : wh ∉ U3 L c3 v2 := fun h => hwh.2 ⟨mem_univ wh, fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl; exact not_not.mp hu23_ok; exact not_not.mp hv1_ok; exact h⟩
         obtain ⟨c1v2, h1v2a, h1v2b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c1u12}) (insert wh (U3 L c3 v2)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_pair_le2 _ _))) (card_insert_le _ _)).trans (by omega))
         obtain ⟨c3v1, hc3v1, hI23⟩ := pick_avoid_set Blk2 Blk3p (F13 L c3 v1) hB2_7 hB3p_5 hv1_F; rw [mem_inter, mem_sdiff] at hc3v1
         obtain ⟨c1v1, h1v1a, h1v1b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c1u12, c1v2}) (insert c3v1 (U3 L c3 v1)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
         obtain ⟨c3u23, h3u23a, h3u23b⟩ := hpick2 (U3 L c3 a₃ ∪ {c23, wh, c3v1}) (insert c2u23 (U3 L c3 u23)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
         simp only [Blk3p, mem_insert, mem_union, mem_singleton, not_or] at h1v2a h1v2b hc3v1 h1v1a h1v1b h3u23a h3u23b
         have hB3eq : Blk3p ∪ {c3v1, c3u23} = U3 L c3 a₃ ∪ {c23, c3u23, c3v1, wh} := upair_22_rot _ _ _ _ _
         exact hfin_P3 c12 c23 c1u12 c2u12 c2u23 c3u23 c1v1 c3v1 c1v2 wh (Ne.symm h23_2.1) h12_1 hc12.2 h23_2.2 h23_3
           ⟨h1u12a.2, h1u12b, h1u12a.1⟩ ⟨h2u12a.1, h2u12b.2, h2u12a.2.1, h2u12a.2.2, h2u12b.1⟩
           ⟨h2u23a.1, h2u23b, h2u23a.2.1, h2u23a.2.2.1, h2u23a.2.2.2⟩ ⟨h3u23a.1, h3u23b.2, h3u23a.2.1, h3u23b.1⟩
           ⟨h1v1a.1, h1v1b.2, h1v1a.2.1, h1v1a.2.2.1⟩ ⟨hc3v1.1.2.1, mem_F13.mp hc3v1.2, hc3v1.1.2.2.1, (Ne.symm h3u23a.2.2.2), (Ne.symm h1v1b.1)⟩
           ⟨h1v2a.1, h1v2b.2, h1v2a.2.1, h1v2a.2.2, (Ne.symm h1v1a.2.2.2)⟩ ⟨hwh_n3, hv2_ok, hwh_n23, (Ne.symm h3u23a.2.2.1), (Ne.symm hc3v1.1.2.2.2), (Ne.symm h1v2b.1)⟩
           (hB3eq ▸ hI23 c3u23) (fun _ => ⟨hw1_ge1 _ _ _, by dsimp only [Blk2] at hw2_ge2; omega, card_pos.mpr ⟨wh, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))), hwh.1⟩⟩, Or.inr (Or.inl hw2_ge2)⟩) (fun h => by omega)
 · by_cases hhit : (U3 L c3 a₁ ∩ W).Nonempty ∨ (U3 L c3 a₂ ∩ W).Nonempty ∨ (U3 L c3 a₃ ∩ W).Nonempty ∨ W.card < 3
   · obtain ⟨c12, h12a, h12b⟩ := hpick2 (U3 L c3 a₁) (U3 L c3 a₂) (by omega)
     obtain ⟨c23, h23a, h23b⟩ := hpick2 (insert c12 (U3 L c3 a₂)) (U3 L c3 a₃) ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans (by omega)); rw [mem_insert, not_or] at h23a
     exact hgreedy_std c12 c23 (Ne.symm h23a.1) h12a h12b h23a.2 h23b (fun h => (hW4 h).elim) (fun hw3 => by
       rcases hhit with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩ | hlt
       · rw [mem_inter] at hw; exact Or.inl (card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_insert_of_mem hw.1, hw.2⟩⟩)
       · rw [mem_inter] at hw; exact Or.inr (Or.inl (card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩⟩))
       · rw [mem_inter] at hw; exact Or.inr (Or.inr (card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_insert_of_mem hw.1, hw.2⟩⟩))
       · omega)
   · push Not at hhit; obtain ⟨c12, hc12W⟩ := card_pos.mp (by omega : 0 < W.card)
     obtain ⟨c23, h23a, h23b⟩ := hpick2 (insert c12 (U3 L c3 a₂)) (U3 L c3 a₃) ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans (by omega)); rw [mem_insert, not_or] at h23a
     exact hgreedy_std c12 c23 (Ne.symm h23a.1) (fun h => notMem_empty c12 (hhit.1 ▸ mem_inter.mpr ⟨h, hc12W⟩)) (fun h => notMem_empty c12 (hhit.2.1 ▸ mem_inter.mpr ⟨h, hc12W⟩)) h23a.2 h23b (fun h => (hW4 h).elim)
       (fun _ => Or.inl (card_pos.mpr ⟨c12, mem_inter.mpr ⟨mem_insert_self _ _, hc12W⟩⟩))
private lemma case_H9_3_a2_ein3_666_color {L S' : Space} (hL : IsLinSpace L)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   {a₁ a₂ a₃ z1 z2 u12 u23 u13 : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃) (hz12 : z1 ≠ z2)
   (hne_12_23 : u12 ≠ u23) (hne_12_13 : u12 ≠ u13) (hne_23_13 : u23 ≠ u13)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   {c3 : Block → Fin 13} (hb6 : IsBounded6 L c3)
   (hGin_sub : ∀ e ∈ (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2),
     e = {a₁, a₂} ∨ e = {a₁, a₃} ∨ e = {a₂, a₃})
   (hU1_3 : (U3 L c3 a₁).card ≤ 3) (hU2_3 : (U3 L c3 a₂).card ≤ 3) (hU3_3 : (U3 L c3 a₃).card ≤ 3)
   (hFz1 : 9 ≤ (F13 L c3 z1).card) (hW_le4 : (U3 L c3 z2).card ≤ 4)
   (hu12_5 : (U3 L c3 u12).card ≤ 5) (hu23_5 : (U3 L c3 u23).card ≤ 5) (hu13_F : 8 ≤ (F13 L c3 u13).card)
   (hu13_5 : (U3 L c3 u13).card ≤ 5) :
   let G' := S'.filter (fun b => b.card = 2)
   let U : Block := univ \ ({a₁, a₂, a₃} : Block)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   ((N a₁).erase z2).erase z1 = {u12, u13} → ((N a₂).erase z2).erase z1 = {u12, u23} → ((N a₃).erase z2).erase z1 = {u23, u13} → False := by
 intro G' U N hN1'' hN2'' hN3''
 set G_in := G'.filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)
 set W := U3 L c3 z2
 set N1'' := ((N a₁).erase z2).erase z1; set N2'' := ((N a₂).erase z2).erase z1; set N3'' := ((N a₃).erase z2).erase z1
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 obtain ⟨c12, c13, c23, hc123a, hc123b, hc123c, h12a, h12b, h13a, h13b, h23a, h23b, hK3_W4, hK3_W3⟩ :=
   pick_K3_W_any (U3 L c3 a₁) (U3 L c3 a₂) (U3 L c3 a₃) W false hU1_3 hU2_3 hU3_3 (fun ht => by simp at ht)
 have hcIn_all := mk_cIn_of_three ha12 ha13 ha23 hGin_sub hc123a hc123b hc123c ⟨h12a, h12b⟩ ⟨h13a, h13b⟩ ⟨h23a, h23b⟩
 let cIn : Block → Fin 13 := fun e => if e = {a₁, a₂} then c12 else if e = {a₁, a₃} then c13 else c23
 have hIn_sub1 : (inc G_in a₁).image cIn ⊆ {c12, c13} := fun x hx => by
   obtain ⟨e, he, rfl⟩ := mem_image.mp hx; rw [inc, mem_filter] at he
   rcases hcIn_all.2.2 e he.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; · rw [show cIn e = c12 from h]; simp
   · rw [show cIn e = c13 from h]; simp
   · exfalso; rw [mem_insert, mem_singleton] at he; rcases he.2 with h' | h' <;> [exact ha12 h'; exact ha13 h']
 have hIn_sub2 : (inc G_in a₂).image cIn ⊆ {c12, c23} := fun x hx => by
   obtain ⟨e, he, rfl⟩ := mem_image.mp hx; rw [inc, mem_filter] at he
   rcases hcIn_all.2.2 e he.1 with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; · rw [show cIn e = c12 from h]; simp
   · exfalso; rw [mem_insert, mem_singleton] at he; rcases he.2 with h' | h' <;> [exact ha12 h'.symm; exact ha23 h']
   · rw [show cIn e = c23 from h]; simp
 have hIn_sub3 : (inc G_in a₃).image cIn ⊆ {c13, c23} := fun x hx => by
   obtain ⟨e, he, rfl⟩ := mem_image.mp hx; rw [inc, mem_filter] at he
   rcases hcIn_all.2.2 e he.1 with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
   · exfalso; rw [mem_insert, mem_singleton] at he; rcases he.2 with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]
   · rw [show cIn e = c13 from h]; simp
   · rw [show cIn e = c23 from h]; simp
 obtain ⟨c1u12, h1u12a, h1u12b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c13}) (U3 L c3 u12) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_pair_le2 _ _))) le_rfl).trans (by omega))
 obtain ⟨c2u12, h2u12a, h2u12b⟩ := hpick2 (U3 L c3 a₂ ∪ {c12, c23}) (insert c1u12 (U3 L c3 u12)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_pair_le2 _ _))) (card_insert_le _ _)).trans (by omega))
 obtain ⟨c2u23, h2u23a, h2u23b⟩ := hpick2 (U3 L c3 a₂ ∪ {c12, c23, c2u12}) (U3 L c3 u23) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_triple_le3 _ _ _))) le_rfl).trans (by omega))
 set Blk2 := U3 L c3 a₂ ∪ {c12, c23, c2u12, c2u23}; set Blk3p := U3 L c3 a₃ ∪ {c13, c23}
 have hB2_7 : Blk2.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_quad_le4 _ _ _ _))
 obtain ⟨c3u13, hc3u13, hI23⟩ := pick_avoid_set Blk2 Blk3p (F13 L c3 u13) hB2_7 ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_pair_le2 _ _))) hu13_F
 rw [mem_inter, mem_sdiff] at hc3u13
 obtain ⟨c1u13, h1u13a, h1u13b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c13, c1u12}) (insert c3u13 (U3 L c3 u13)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
 obtain ⟨c3u23, h3u23a, h3u23b⟩ := hpick2 (U3 L c3 a₃ ∪ {c13, c23, c3u13}) (insert c2u23 (U3 L c3 u23)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
 simp only [Blk3p, mem_insert, mem_union, mem_singleton, not_or] at h1u12a h2u12a h2u12b h2u23a hc3u13 h1u13a h1u13b h3u23a h3u23b
 set B1 := U3 L c3 a₁ ∪ {c12, c13, c1u12, c1u13}; set B3 := U3 L c3 a₃ ∪ {c13, c23, c3u13, c3u23}
 have hB1_7 : B1.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add hU1_3 (card_quad_le4 _ _ _ _))
 have hB3_7 : B3.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_quad_le4 _ _ _ _))
 have hB3eq : Blk3p ∪ {c3u13, c3u23} = B3 := upair_22 _ _ _ _ _
 let f₁ : Fin 13 → Fin 13 := fun u => if u = u12 then c1u12 else c1u13
 let f₂ : Fin 13 → Fin 13 := fun u => if u = u12 then c2u12 else c2u23
 let f₃ : Fin 13 → Fin 13 := fun u => if u = u23 then c3u23 else c3u13
 refine contradict_of_3stars_z12 hL hS'L hnot ha12 ha13 ha23 hz12 hG'_hit hb6.1 (cIn := cIn) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (B₁ := B1) (B₂ := Blk2) (B₃ := B3)
   hcIn_all.1 hcIn_all.2.1
   (by change Set.InjOn f₁ (N1'' : Set (Fin 13)); rw [hN1'']; exact injOn_insert_ite (fun x hx y hy _ => (mem_singleton.mp (mem_coe.mp hx)).trans (mem_singleton.mp (mem_coe.mp hy)).symm) (fun _ _ => Ne.symm h1u13a.2.2.2))
   (by change Set.InjOn f₂ (N2'' : Set (Fin 13)); rw [hN2'']; exact injOn_insert_ite (fun x hx y hy _ => (mem_singleton.mp (mem_coe.mp hx)).trans (mem_singleton.mp (mem_coe.mp hy)).symm) (fun _ _ => Ne.symm h2u23a.2.2.2))
   (by change Set.InjOn f₃ (N3'' : Set (Fin 13)); rw [hN3'']; exact injOn_insert_ite (fun x hx y hy _ => (mem_singleton.mp (mem_coe.mp hx)).trans (mem_singleton.mp (mem_coe.mp hy)).symm) (fun _ _ => h3u23a.2.2.2))
   (by intro u hu; change u ∈ N1'' at hu; rw [hN1''] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu with rfl | rfl
       · exact ⟨by simp [f₁, h1u12a.1], by simp [f₁, h1u12b], fun e he h1e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; rw [show cIn e = c12 from h]; simp [f₁, h1u12a.2.1]; rw [show cIn e = c13 from h]; simp [f₁, h1u12a.2.2]; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']⟩
       · exact ⟨by simp [f₁, hne_12_13.symm, h1u13a.1], by simp [f₁, hne_12_13.symm, h1u13b.2], fun e he h1e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; rw [show cIn e = c12 from h]; simp [f₁, hne_12_13.symm, h1u13a.2.1]; rw [show cIn e = c13 from h]; simp [f₁, hne_12_13.symm, h1u13a.2.2.1]; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']⟩)
   (by intro u hu; change u ∈ N2'' at hu; rw [hN2''] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu with rfl | rfl
       · exact ⟨by simp [f₂, h2u12a.1], by simp [f₂, h2u12b.2], fun e he h2e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; rw [show cIn e = c12 from h]; simp [f₂, h2u12a.2.1]; exfalso; rw [mem_insert, mem_singleton] at h2e; rcases h2e with h' | h' <;> [exact ha12 h'.symm; exact ha23 h']; rw [show cIn e = c23 from h]; simp [f₂, h2u12a.2.2]⟩
       · exact ⟨by simp [f₂, hne_12_23.symm, h2u23a.1], by simp [f₂, hne_12_23.symm, h2u23b], fun e he h2e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; rw [show cIn e = c12 from h]; simp [f₂, hne_12_23.symm, h2u23a.2.1]; exfalso; rw [mem_insert, mem_singleton] at h2e; rcases h2e with h' | h' <;> [exact ha12 h'.symm; exact ha23 h']; rw [show cIn e = c23 from h]; simp [f₂, hne_12_23.symm, h2u23a.2.2.1]⟩)
   (by intro u hu; change u ∈ N3'' at hu; rw [hN3''] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu with rfl | rfl
       · exact ⟨by simp [f₃, h3u23a.1], by simp [f₃, h3u23b.2], fun e he h3e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; rw [show cIn e = c13 from h]; simp [f₃, h3u23a.2.1]; rw [show cIn e = c23 from h]; simp [f₃, h3u23a.2.2.1]⟩
       · exact ⟨by simp [f₃, hne_23_13.symm, hc3u13.1.2.1], by simp [f₃, hne_23_13.symm, mem_F13.mp hc3u13.2], fun e he h3e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; rw [show cIn e = c13 from h]; simp [f₃, hne_23_13.symm, hc3u13.1.2.2.1]; rw [show cIn e = c23 from h]; simp [f₃, hne_23_13.symm, hc3u13.1.2.2.2]⟩)
   (by intro u hu; change u ∈ N1'' ∩ N2'' at hu; rw [hN1'', hN2''] at hu; rw [mem_inter] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu.2 with rfl | rfl; simp [f₁, f₂, (Ne.symm h2u12b.1)]; exfalso; rcases hu.1 with h | h <;> [exact hne_12_23 h.symm; exact hne_23_13 h])
   (by intro u hu; change u ∈ N1'' ∩ N3'' at hu; rw [hN1'', hN3''] at hu; rw [mem_inter] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu.1 with rfl | rfl; exfalso; rcases hu.2 with h | h <;> [exact hne_12_23 h; exact hne_12_13 h]; simp [f₁, f₃, hne_12_13.symm, hne_23_13.symm, h1u13b.1])
   (by intro u hu; change u ∈ N2'' ∩ N3'' at hu; rw [hN2'', hN3''] at hu; rw [mem_inter] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu.1 with rfl | rfl; exfalso; rcases hu.2 with h | h <;> [exact hne_12_23 h; exact hne_12_13 h]; simp [f₂, f₃, hne_12_23.symm, (Ne.symm h3u23b.1)])
   (by change U3 L c3 a₁ ∪ (inc G_in a₁).image cIn ∪ N1''.image f₁ ⊆ B1; rw [hN1'']; refine union_subset (union_subset subset_union_left (hIn_sub1.trans fun x hx => by simp only [B1, mem_union, mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)) fun x hx => ?_
       obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> simp [B1, f₁, hne_12_13.symm])
   (by change U3 L c3 a₂ ∪ (inc G_in a₂).image cIn ∪ N2''.image f₂ ⊆ Blk2; rw [hN2'']; refine union_subset (union_subset subset_union_left (hIn_sub2.trans fun x hx => by simp only [Blk2, mem_union, mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)) fun x hx => ?_
       obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> simp [Blk2, f₂, hne_12_23.symm])
   (by change U3 L c3 a₃ ∪ (inc G_in a₃).image cIn ∪ N3''.image f₃ ⊆ B3; rw [hN3'']; refine union_subset (union_subset subset_union_left (hIn_sub3.trans fun x hx => by simp only [B3, mem_union, mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)) fun x hx => ?_
       obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> simp [B3, f₃, hne_23_13.symm])
   (by omega) hB2_7 hB3_7 (hB3eq ▸ hI23 c3u23) hFz1 hW_le4
   (fun hw4 => by
     have h := hK3_W4 hw4
     have hs1 : U3 L c3 a₁ ∪ {c12, c13} ⊆ B1 := u2_sub_u4 _ _ _ _ _
     have hs2 : U3 L c3 a₂ ∪ {c12, c23} ⊆ Blk2 := u2_sub_u4 _ _ _ _ _
     have hs3 : U3 L c3 a₃ ∪ {c13, c23} ⊆ B3 := u2_sub_u4 _ _ _ _ _
     refine ⟨h.1.trans (card_le_card (inter_subset_inter hs1 Subset.rfl)), h.2.1.trans (card_le_card (inter_subset_inter hs2 Subset.rfl)), h.2.2.1.trans (card_le_card (inter_subset_inter hs3 Subset.rfl)), ?_⟩
     rcases h.2.2.2 with ⟨_, a⟩ | b | c
     · exact Or.inl ⟨hB1_7, a.trans (card_le_card (inter_subset_inter hs1 Subset.rfl))⟩
     · exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter hs2 Subset.rfl))))
     · exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter hs3 Subset.rfl)))))
   (fun hw3 => by
     have hs2 : U3 L c3 a₂ ∪ {c12, c23} ⊆ Blk2 := u2_sub_u4 _ _ _ _ _
     have hs3 : U3 L c3 a₃ ∪ {c13, c23} ⊆ B3 := u2_sub_u4 _ _ _ _ _
     rcases hK3_W3 hw3 with b | c; exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter hs2 Subset.rfl)))); exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter hs3 Subset.rfl)))))
private lemma case_H9_3_a2_ein3_666 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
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
   (hZ2 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 2)
   (hGin3 : ((S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)).card = 3) (hd1_6 : deg (S'.filter (fun b => b.card = 2)) a₁ = 6) (hd2_6 : deg (S'.filter (fun b => b.card = 2)) a₂ = 6) (hd3_6 : deg (S'.filter (fun b => b.card = 2)) a₃ = 6) : False := by
 obtain ⟨hGin_sub, _, _, hG'_le_E2, _, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2); set H9 : Block := {a₁, a₂, a₃}; set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2); set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G'); set Z := U.filter (fun u => deg G' u = 3)
 have ha1H : a₁ ∈ H9 := by simp [H9]
 have ha2H : a₂ ∈ H9 := by simp [H9]
 have ha3H : a₃ ∈ H9 := by simp [H9]
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
 have hU5N : ∀ h ∈ H9, ∀ u ∈ N h, (U3 L c3 u).card ≤ 5 ∧ 8 ≤ (F13 L c3 u).card := fun h _ u hu => by
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{h, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
   have := hdeg_bal u; rw [card_U3_eq hb6.1, card_F13_eq hb6.1]; omega
 obtain ⟨z1, z2, hz12, hz_eq⟩ := card_eq_two.mp hZ2
 have hz1m := hz_eq.symm ▸ mem_insert_self z1 {z2}; have hz2m := hz_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z2)
 have hFz1 : 9 ≤ (F13 L c3 z1).card := by rw [card_F13_eq hb6.1]; have := hdeg_bal z1; have := (mem_filter.mp hz1m).2; omega
 have hW_le4 : (U3 L c3 z2).card ≤ 4 := by rw [card_U3_eq hb6.1]; have := hdeg_bal z2; have := (mem_filter.mp hz2m).2; omega
 have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N a₁ then 1 else 0) + (if u ∈ N a₂ then 1 else 0) + (if u ∈ N a₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hdin : deg G_in a₁ = 2 ∧ deg G_in a₂ = 2 ∧ deg G_in a₃ = 2 := by
   have hle2 : ∀ a ∈ H9, deg G_in a ≤ 2 := fun a ha => by
     have hsub : inc G_in a ⊆ (H9.erase a).image (fun q => ({a, q} : Block)) := fun e he => by
       rw [inc, mem_filter] at he; obtain ⟨q, hqa, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp (mem_filter.mp he.1).1).2 he.2
       have heH : ({a, q} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {a, q}) (s₂ := H9)) (by rw [(mem_filter.mp he.1).2, card_pair hqa.symm])).symm ▸ inter_subset_right
       exact mem_image.mpr ⟨q, mem_erase.mpr ⟨hqa, heH (mem_insert_of_mem (mem_singleton_self q))⟩, rfl⟩
     have hc3 : H9.card = 3 := by rw [card_insert_of_notMem, card_pair ha23]; simp [ha12, ha13]
     exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem ha, hc3]))
   have := hle2 a₁ ha1H; have := hle2 a₂ ha2H; have := hle2 a₃ ha3H; omega
 have hN1c : (N a₁).card = 4 := by have := hN_card a₁ ha1H; omega
 have hN2c : (N a₂).card = 4 := by have := hN_card a₂ ha2H; omega
 have hN3c : (N a₃).card = 4 := by have := hN_card a₃ ha3H; omega
 have hD1 := h9_3_D_empty_perm a₁ a₂ a₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt (fun u hu => hno_deg1 a₁ ha1H (by omega) u hu)
 have hD2 := h9_3_D_empty_perm a₂ a₁ a₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₂ ha2H (by omega) u hu)
 have hD3 := h9_3_D_empty_perm a₃ a₁ a₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₃ ha3H (by omega) u hu)
 have hvenn := three_set_venn (N a₁) (N a₂) (N a₃); rw [← hZ_eq] at hvenn
 obtain ⟨u12, hu12_eq⟩ := card_eq_one.mp (by omega : ((N a₁ ∩ N a₂) \ N a₃).card = 1)
 obtain ⟨u23, hu23_eq⟩ := card_eq_one.mp (by omega : ((N a₂ ∩ N a₃) \ N a₁).card = 1)
 obtain ⟨u13, hu13_eq⟩ := card_eq_one.mp (by omega : ((N a₁ ∩ N a₃) \ N a₂).card = 1)
 have hu12m := hu12_eq.symm ▸ mem_singleton_self u12; have hu23m := hu23_eq.symm ▸ mem_singleton_self u23; have hu13m := hu13_eq.symm ▸ mem_singleton_self u13
 have hN1'' : ((N a₁).erase z2).erase z1 = {u12, u13} := by
   ext u; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   · rintro ⟨h1, h2, hu⟩; by_cases m2 : u ∈ N a₂ <;> by_cases m3 : u ∈ N a₃
     · exfalso; have : u ∈ ({z1, z2} : Block) := hz_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨hu, m2⟩, m3⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact h1 rfl; exact h2 rfl]
     · exact Or.inl (mem_singleton.mp (hu12_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu, m2⟩, m3⟩))
     · exact Or.inr (mem_singleton.mp (hu13_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu, m3⟩, m2⟩))
     · exfalso; rw [card_eq_zero] at hD1; exact notMem_empty u (hD1 ▸ mem_sdiff.mpr ⟨hu, by rw [mem_union, not_or]; exact ⟨m2, m3⟩⟩)
   · rintro (rfl | rfl)
     · exact ⟨fun h => (mem_sdiff.mp hu12m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz1m)).2), fun h => (mem_sdiff.mp hu12m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz2m)).2), (mem_inter.mp (mem_sdiff.mp hu12m).1).1⟩
     · exact ⟨fun h => (mem_sdiff.mp hu13m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hu13m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hu13m).1).1⟩
 have hN2'' : ((N a₂).erase z2).erase z1 = {u12, u23} := by
   ext u; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   · rintro ⟨h1, h2, hu⟩; by_cases m1 : u ∈ N a₁ <;> by_cases m3 : u ∈ N a₃
     · exfalso; have : u ∈ ({z1, z2} : Block) := hz_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨m1, hu⟩, m3⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact h1 rfl; exact h2 rfl]
     · exact Or.inl (mem_singleton.mp (hu12_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨m1, hu⟩, m3⟩))
     · exact Or.inr (mem_singleton.mp (hu23_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu, m3⟩, m1⟩))
     · exfalso; rw [card_eq_zero] at hD2; exact notMem_empty u (hD2 ▸ mem_sdiff.mpr ⟨hu, by rw [mem_union, not_or]; exact ⟨m1, m3⟩⟩)
   · rintro (rfl | rfl)
     · exact ⟨fun h => (mem_sdiff.mp hu12m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz1m)).2), fun h => (mem_sdiff.mp hu12m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz2m)).2), (mem_inter.mp (mem_sdiff.mp hu12m).1).2⟩
     · exact ⟨fun h => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).1), fun h => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).1), (mem_inter.mp (mem_sdiff.mp hu23m).1).1⟩
 have hN3'' : ((N a₃).erase z2).erase z1 = {u23, u13} := by
   ext u; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   · rintro ⟨h1, h2, hu⟩; by_cases m1 : u ∈ N a₁ <;> by_cases m2 : u ∈ N a₂
     · exfalso; have : u ∈ ({z1, z2} : Block) := hz_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨m1, m2⟩, hu⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact h1 rfl; exact h2 rfl]
     · exact Or.inr (mem_singleton.mp (hu13_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨m1, hu⟩, m2⟩))
     · exact Or.inl (mem_singleton.mp (hu23_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨m2, hu⟩, m1⟩))
     · exfalso; rw [card_eq_zero] at hD3; exact notMem_empty u (hD3 ▸ mem_sdiff.mpr ⟨hu, by rw [mem_union, not_or]; exact ⟨m1, m2⟩⟩)
   · rintro (rfl | rfl)
     · exact ⟨fun h => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).1), fun h => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).1), (mem_inter.mp (mem_sdiff.mp hu23m).1).2⟩
     · exact ⟨fun h => (mem_sdiff.mp hu13m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hu13m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hu13m).1).2⟩
 exact case_H9_3_a2_ein3_666_color hL hS'L hnot ha12 ha13 ha23 hz12
   (fun h : u12 = u23 => (mem_sdiff.mp hu23m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu12m).1).1))
   (fun h : u12 = u13 => (mem_sdiff.mp hu13m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu12m).1).2))
   (fun h : u23 = u13 => (mem_sdiff.mp hu13m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu23m).1).1))
   hG'_hit hb6 hGin_sub ((card_U3_eq hb6.1 _).le.trans (hH9_deg a₁ (hH9_eq.symm ▸ ha1H)).2)
   ((card_U3_eq hb6.1 _).le.trans (hH9_deg a₂ (hH9_eq.symm ▸ ha2H)).2) ((card_U3_eq hb6.1 _).le.trans (hH9_deg a₃ (hH9_eq.symm ▸ ha3H)).2)
   hFz1 hW_le4 (hU5N a₁ ha1H u12 (mem_inter.mp (mem_sdiff.mp hu12m).1).1).1
   (hU5N a₂ ha2H u23 (mem_inter.mp (mem_sdiff.mp hu23m).1).1).1
   (hU5N a₁ ha1H u13 (mem_inter.mp (mem_sdiff.mp hu13m).1).1).2 (hU5N a₁ ha1H u13 (mem_inter.mp (mem_sdiff.mp hu13m).1).1).1
   hN1'' hN2'' hN3''
private lemma case_H9_3_a2_ein3_668_color {L S' : Space} (hL : IsLinSpace L)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   {a₁ a₂ a₃ z1 z2 u1 u2 v1 v2 : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃) (hz12 : z1 ≠ z2)
   (hu12 : u1 ≠ u2) (hv12 : v1 ≠ v2) (hne_u1_v1 : u1 ≠ v1) (hne_u1_v2 : u1 ≠ v2) (hne_u2_v1 : u2 ≠ v1) (hne_u2_v2 : u2 ≠ v2)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   {c3 : Block → Fin 13} (hb6 : IsBounded6 L c3)
   (hGin_sub : ∀ e ∈ (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2),
     e = {a₁, a₂} ∨ e = {a₁, a₃} ∨ e = {a₂, a₃})
   (hU1_2 : (U3 L c3 a₁).card ≤ 2) (hU2_3 : (U3 L c3 a₂).card ≤ 3) (hU3_3 : (U3 L c3 a₃).card ≤ 3)
   (hFz1 : 9 ≤ (F13 L c3 z1).card) (hW_le4 : (U3 L c3 z2).card ≤ 4)
   (hu1_5 : (U3 L c3 u1).card ≤ 5) (hu2_5 : (U3 L c3 u2).card ≤ 5) (hv1_F : 8 ≤ (F13 L c3 v1).card)
   (hv1_5 : (U3 L c3 v1).card ≤ 5) (hv2_5 : (U3 L c3 v2).card ≤ 5) :
   let G' := S'.filter (fun b => b.card = 2)
   let U : Block := univ \ ({a₁, a₂, a₃} : Block)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   ((N a₁).erase z2).erase z1 = {u1, u2, v1, v2} → ((N a₂).erase z2).erase z1 = {u1, u2} → ((N a₃).erase z2).erase z1 = {v1, v2} → False := by
 intro G' U N hN1'' hN2'' hN3''
 set G_in := G'.filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)
 set W := U3 L c3 z2
 set N1'' := ((N a₁).erase z2).erase z1; set N2'' := ((N a₂).erase z2).erase z1; set N3'' := ((N a₃).erase z2).erase z1
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 obtain ⟨c12, c13, c23, hc123a, hc123b, hc123c, h12a, h12b, h13a, h13b, h23a, h23b, hK3_W4, hK3_W3⟩ :=
   pick_K3_W_any (U3 L c3 a₁) (U3 L c3 a₂) (U3 L c3 a₃) W true (by omega) hU2_3 hU3_3 (fun _ => hU1_2)
 have hcIn_all := mk_cIn_of_three ha12 ha13 ha23 hGin_sub hc123a hc123b hc123c ⟨h12a, h12b⟩ ⟨h13a, h13b⟩ ⟨h23a, h23b⟩
 let cIn : Block → Fin 13 := fun e => if e = {a₁, a₂} then c12 else if e = {a₁, a₃} then c13 else c23
 have hIn_sub1 : (inc G_in a₁).image cIn ⊆ {c12, c13} := fun x hx => by
   obtain ⟨e, he, rfl⟩ := mem_image.mp hx; rw [inc, mem_filter] at he
   rcases hcIn_all.2.2 e he.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; · rw [show cIn e = c12 from h]; simp
   · rw [show cIn e = c13 from h]; simp
   · exfalso; rw [mem_insert, mem_singleton] at he; rcases he.2 with h' | h' <;> [exact ha12 h'; exact ha13 h']
 have hIn_sub2 : (inc G_in a₂).image cIn ⊆ {c12, c23} := fun x hx => by
   obtain ⟨e, he, rfl⟩ := mem_image.mp hx; rw [inc, mem_filter] at he
   rcases hcIn_all.2.2 e he.1 with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; · rw [show cIn e = c12 from h]; simp
   · exfalso; rw [mem_insert, mem_singleton] at he; rcases he.2 with h' | h' <;> [exact ha12 h'.symm; exact ha23 h']
   · rw [show cIn e = c23 from h]; simp
 have hIn_sub3 : (inc G_in a₃).image cIn ⊆ {c13, c23} := fun x hx => by
   obtain ⟨e, he, rfl⟩ := mem_image.mp hx; rw [inc, mem_filter] at he
   rcases hcIn_all.2.2 e he.1 with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
   · exfalso; rw [mem_insert, mem_singleton] at he; rcases he.2 with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]
   · rw [show cIn e = c13 from h]; simp
   · rw [show cIn e = c23 from h]; simp
 obtain ⟨c1u1, h1u1a, h1u1b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c13}) (U3 L c3 u1) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_2 (card_pair_le2 _ _))) le_rfl).trans (by omega))
 obtain ⟨c2u1, h2u1a, h2u1b⟩ := hpick2 (U3 L c3 a₂ ∪ {c12, c23}) (insert c1u1 (U3 L c3 u1)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_pair_le2 _ _))) (card_insert_le _ _)).trans (by omega))
 obtain ⟨c1u2, h1u2a, h1u2b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c13, c1u1}) (U3 L c3 u2) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_2 (card_triple_le3 _ _ _))) le_rfl).trans (by omega))
 obtain ⟨c2u2, h2u2a, h2u2b⟩ := hpick2 (U3 L c3 a₂ ∪ {c12, c23, c2u1}) (insert c1u2 (U3 L c3 u2)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
 set Blk2 := U3 L c3 a₂ ∪ {c12, c23, c2u1, c2u2}; set Blk3p := U3 L c3 a₃ ∪ {c13, c23}
 have hB2_7 : Blk2.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_quad_le4 _ _ _ _))
 obtain ⟨c3v1, hc3v1, hI23⟩ := pick_avoid_set Blk2 Blk3p (F13 L c3 v1) hB2_7 ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_pair_le2 _ _))) hv1_F
 rw [mem_inter, mem_sdiff] at hc3v1
 obtain ⟨c1v1, h1v1a, h1v1b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c13, c1u1, c1u2}) (insert c3v1 (U3 L c3 v1)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_2 (card_quad_le4 _ _ _ _))) (card_insert_le _ _)).trans (by omega))
 obtain ⟨c1v2, h1v2a, h1v2b⟩ := hpick2 (U3 L c3 a₁ ∪ {c12, c13, c1u1, c1u2, c1v1}) (U3 L c3 v2) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_2 (card_quint_le5 _ _ _ _ _))) le_rfl).trans (by omega))
 obtain ⟨c3v2, h3v2a, h3v2b⟩ := hpick2 (U3 L c3 a₃ ∪ {c13, c23, c3v1}) (insert c1v2 (U3 L c3 v2)) ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_triple_le3 _ _ _))) (card_insert_le _ _)).trans (by omega))
 simp only [Blk3p, mem_insert, mem_union, mem_singleton, not_or] at h1u1a h2u1a h2u1b h1u2a h2u2a h2u2b hc3v1 h1v1a h1v1b h1v2a h3v2a h3v2b
 set B1 := U3 L c3 a₁ ∪ {c12, c13, c1u1, c1u2, c1v1, c1v2}; set B3 := U3 L c3 a₃ ∪ {c13, c23, c3v1, c3v2}
 have hB1_8 : B1.card ≤ 8 := (card_union_le _ _).trans (Nat.add_le_add hU1_2 (card_hex_le6 _ _ _ _ _ _))
 have hB3_7 : B3.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_quad_le4 _ _ _ _))
 have hB3eq : Blk3p ∪ {c3v1, c3v2} = B3 := upair_22 _ _ _ _ _
 let f₁ : Fin 13 → Fin 13 := fun u => if u = u1 then c1u1 else if u = u2 then c1u2 else if u = v1 then c1v1 else c1v2
 let f₂ : Fin 13 → Fin 13 := fun u => if u = u1 then c2u1 else c2u2
 let f₃ : Fin 13 → Fin 13 := fun u => if u = v1 then c3v1 else c3v2
 refine contradict_of_3stars_z12 hL hS'L hnot ha12 ha13 ha23 hz12 hG'_hit hb6.1 (cIn := cIn) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (B₁ := B1) (B₂ := Blk2) (B₃ := B3)
   hcIn_all.1 hcIn_all.2.1
   (by change Set.InjOn f₁ (N1'' : Set (Fin 13)); rw [hN1'']
       exact injOn_insert_ite (injOn_insert_ite (injOn_insert_ite (fun x hx y hy _ => (mem_singleton.mp (mem_coe.mp hx)).trans (mem_singleton.mp (mem_coe.mp hy)).symm)
         (fun _ _ => Ne.symm h1v2a.2.2.2.2.2))
         (fun u hu => by rcases mem_insert.mp hu with rfl | hu; simp [Ne.symm h1v1a.2.2.2.2]; rw [mem_singleton.mp hu, if_neg hv12.symm]; exact (Ne.symm h1v2a.2.2.2.2.1)))
         (fun u hu => by rcases mem_insert.mp hu with rfl | hu; simp [Ne.symm h1u2a.2.2.2]; rcases mem_insert.mp hu with rfl | hu; simp [hne_u2_v1.symm, (Ne.symm h1v1a.2.2.2.1)]; rw [mem_singleton.mp hu, if_neg hne_u2_v2.symm, if_neg hv12.symm]; exact (Ne.symm h1v2a.2.2.2.1)))
   (by change Set.InjOn f₂ (N2'' : Set (Fin 13)); rw [hN2'']; exact injOn_insert_ite (fun x hx y hy _ => (mem_singleton.mp (mem_coe.mp hx)).trans (mem_singleton.mp (mem_coe.mp hy)).symm) (fun _ _ => Ne.symm h2u2a.2.2.2))
   (by change Set.InjOn f₃ (N3'' : Set (Fin 13)); rw [hN3'']; exact injOn_insert_ite (fun x hx y hy _ => (mem_singleton.mp (mem_coe.mp hx)).trans (mem_singleton.mp (mem_coe.mp hy)).symm) (fun _ _ => Ne.symm h3v2a.2.2.2))
   (by intro u hu; change u ∈ N1'' at hu; rw [hN1''] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu with rfl | rfl | rfl | rfl
       · exact ⟨by simp [f₁, h1u1a.1], by simp [f₁, h1u1b], fun e he h1e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; rw [show cIn e = c12 from h]; simp [f₁, h1u1a.2.1]; rw [show cIn e = c13 from h]; simp [f₁, h1u1a.2.2]; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']⟩
       · exact ⟨by simp [f₁, hu12.symm, h1u2a.1], by simp [f₁, hu12.symm, h1u2b], fun e he h1e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; rw [show cIn e = c12 from h]; simp [f₁, hu12.symm, h1u2a.2.1]; rw [show cIn e = c13 from h]; simp [f₁, hu12.symm, h1u2a.2.2.1]; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']⟩
       · exact ⟨by simp [f₁, hne_u1_v1.symm, hne_u2_v1.symm, h1v1a.1], by simp [f₁, hne_u1_v1.symm, hne_u2_v1.symm, h1v1b.2], fun e he h1e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; rw [show cIn e = c12 from h]; simp [f₁, hne_u1_v1.symm, hne_u2_v1.symm, h1v1a.2.1]; rw [show cIn e = c13 from h]; simp [f₁, hne_u1_v1.symm, hne_u2_v1.symm, h1v1a.2.2.1]; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']⟩
       · exact ⟨by simp [f₁, hne_u1_v2.symm, hne_u2_v2.symm, hv12.symm, h1v2a.1], by simp [f₁, hne_u1_v2.symm, hne_u2_v2.symm, hv12.symm, h1v2b], fun e he h1e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; rw [show cIn e = c12 from h]; simp [f₁, hne_u1_v2.symm, hne_u2_v2.symm, hv12.symm, h1v2a.2.1]; rw [show cIn e = c13 from h]; simp [f₁, hne_u1_v2.symm, hne_u2_v2.symm, hv12.symm, h1v2a.2.2.1]; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h']⟩)
   (by intro u hu; change u ∈ N2'' at hu; rw [hN2''] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu with rfl | rfl
       · exact ⟨by simp [f₂, h2u1a.1], by simp [f₂, h2u1b.2], fun e he h2e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; rw [show cIn e = c12 from h]; simp [f₂, h2u1a.2.1]; exfalso; rw [mem_insert, mem_singleton] at h2e; rcases h2e with h' | h' <;> [exact ha12 h'.symm; exact ha23 h']; rw [show cIn e = c23 from h]; simp [f₂, h2u1a.2.2]⟩
       · exact ⟨by simp [f₂, hu12.symm, h2u2a.1], by simp [f₂, hu12.symm, h2u2b.2], fun e he h2e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; rw [show cIn e = c12 from h]; simp [f₂, hu12.symm, h2u2a.2.1]; exfalso; rw [mem_insert, mem_singleton] at h2e; rcases h2e with h' | h' <;> [exact ha12 h'.symm; exact ha23 h']; rw [show cIn e = c23 from h]; simp [f₂, hu12.symm, h2u2a.2.2.1]⟩)
   (by intro u hu; change u ∈ N3'' at hu; rw [hN3''] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu with rfl | rfl
       · exact ⟨by simp [f₃, hc3v1.1.2.1], by simp [f₃, mem_F13.mp hc3v1.2], fun e he h3e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; rw [show cIn e = c13 from h]; simp [f₃, hc3v1.1.2.2.1]; rw [show cIn e = c23 from h]; simp [f₃, hc3v1.1.2.2.2]⟩
       · exact ⟨by simp [f₃, hv12.symm, h3v2a.1], by simp [f₃, hv12.symm, h3v2b.2], fun e he h3e => by change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; rw [show cIn e = c13 from h]; simp [f₃, hv12.symm, h3v2a.2.1]; rw [show cIn e = c23 from h]; simp [f₃, hv12.symm, h3v2a.2.2.1]⟩)
   (by intro u hu; change u ∈ N1'' ∩ N2'' at hu; rw [hN1'', hN2''] at hu; rw [mem_inter] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu.2 with rfl | rfl; simp [f₁, f₂, (Ne.symm h2u1b.1)]; simp [f₁, f₂, hu12.symm, (Ne.symm h2u2b.1)])
   (by intro u hu; change u ∈ N1'' ∩ N3'' at hu; rw [hN1'', hN3''] at hu; rw [mem_inter] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu.2 with rfl | rfl; simp [f₁, f₃, hne_u1_v1.symm, hne_u2_v1.symm, h1v1b.1]; simp [f₁, f₃, hne_u1_v2.symm, hne_u2_v2.symm, hv12.symm, (Ne.symm h3v2b.1)])
   (by intro u hu; change u ∈ N2'' ∩ N3'' at hu; rw [hN2'', hN3''] at hu; rw [mem_inter] at hu; simp only [mem_insert, mem_singleton] at hu
       rcases hu.1 with rfl | rfl <;> rcases hu.2 with h | h <;> [exact (hne_u1_v1 h).elim; exact (hne_u1_v2 h).elim; exact (hne_u2_v1 h).elim; exact (hne_u2_v2 h).elim])
   (by change U3 L c3 a₁ ∪ (inc G_in a₁).image cIn ∪ N1''.image f₁ ⊆ B1; rw [hN1'']; refine union_subset (union_subset subset_union_left (hIn_sub1.trans fun x hx => by simp only [B1, mem_union, mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)) fun x hx => ?_
       obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl <;> simp [B1, f₁, hu12.symm, hne_u1_v1.symm, hne_u2_v1.symm, hne_u1_v2.symm, hne_u2_v2.symm, hv12.symm])
   (by change U3 L c3 a₂ ∪ (inc G_in a₂).image cIn ∪ N2''.image f₂ ⊆ Blk2; rw [hN2'']; refine union_subset (union_subset subset_union_left (hIn_sub2.trans fun x hx => by simp only [Blk2, mem_union, mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)) fun x hx => ?_
       obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> simp [Blk2, f₂, hu12.symm])
   (by change U3 L c3 a₃ ∪ (inc G_in a₃).image cIn ∪ N3''.image f₃ ⊆ B3; rw [hN3'']; refine union_subset (union_subset subset_union_left (hIn_sub3.trans fun x hx => by simp only [B3, mem_union, mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)) fun x hx => ?_
       obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> simp [B3, f₃, hv12.symm])
   hB1_8 hB2_7 hB3_7 (hB3eq ▸ hI23 c3v2) hFz1 hW_le4
   (fun hw4 => by
     have h := hK3_W4 hw4
     have hs1 : U3 L c3 a₁ ∪ {c12, c13} ⊆ B1 := u2_sub_u6 _ _ _ _ _ _ _
     have hs2 : U3 L c3 a₂ ∪ {c12, c23} ⊆ Blk2 := u2_sub_u4 _ _ _ _ _
     have hs3 : U3 L c3 a₃ ∪ {c13, c23} ⊆ B3 := u2_sub_u4 _ _ _ _ _
     refine ⟨h.1.trans (card_le_card (inter_subset_inter hs1 Subset.rfl)), h.2.1.trans (card_le_card (inter_subset_inter hs2 Subset.rfl)), h.2.2.1.trans (card_le_card (inter_subset_inter hs3 Subset.rfl)), ?_⟩
     rcases h.2.2.2 with ⟨hf, _⟩ | b | c; · simp at hf
     · exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter hs2 Subset.rfl))))
     · exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter hs3 Subset.rfl)))))
   (fun hw3 => by
     have hs2 : U3 L c3 a₂ ∪ {c12, c23} ⊆ Blk2 := u2_sub_u4 _ _ _ _ _
     have hs3 : U3 L c3 a₃ ∪ {c13, c23} ⊆ B3 := u2_sub_u4 _ _ _ _ _
     rcases hK3_W3 hw3 with b | c; exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter hs2 Subset.rfl)))); exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter hs3 Subset.rfl)))))
private lemma case_H9_3_a2_ein3_668 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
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
   (hZ2 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 2)
   (hGin3 : ((S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)).card = 3) (hd1_8 : deg (S'.filter (fun b => b.card = 2)) a₁ = 8) (hd2_6 : deg (S'.filter (fun b => b.card = 2)) a₂ = 6) (hd3_6 : deg (S'.filter (fun b => b.card = 2)) a₃ = 6) : False := by
 obtain ⟨hGin_sub, _, _, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2); set H9 : Block := {a₁, a₂, a₃}; set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2); set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G'); set Z := U.filter (fun u => deg G' u = 3)
 have ha1H : a₁ ∈ H9 := by simp [H9]
 have ha2H : a₂ ∈ H9 := by simp [H9]
 have ha3H : a₃ ∈ H9 := by simp [H9]
 have hZ_sub_odd : Z ⊆ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1) := fun z hz => mem_filter.mpr ⟨mem_univ z, by rw [(mem_filter.mp hz).2]⟩
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
 have hU5N : ∀ h ∈ H9, ∀ u ∈ N h, (U3 L c3 u).card ≤ 5 ∧ 8 ≤ (F13 L c3 u).card := fun h _ u hu => by
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{h, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
   have := hdeg_bal u; rw [card_U3_eq hb6.1, card_F13_eq hb6.1]; omega
 obtain ⟨z1, z2, hz12, hz_eq⟩ := card_eq_two.mp hZ2
 have hz1m := hz_eq.symm ▸ mem_insert_self z1 {z2}; have hz2m := hz_eq.symm ▸ mem_insert_of_mem (mem_singleton_self z2)
 have hFz1 : 9 ≤ (F13 L c3 z1).card := by rw [card_F13_eq hb6.1]; have := hdeg_bal z1; have := (mem_filter.mp hz1m).2; omega
 have hW_le4 : (U3 L c3 z2).card ≤ 4 := by rw [card_U3_eq hb6.1]; have := hdeg_bal z2; have := (mem_filter.mp hz2m).2; omega
 have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N a₁ then 1 else 0) + (if u ∈ N a₂ then 1 else 0) + (if u ∈ N a₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hdin : deg G_in a₁ = 2 ∧ deg G_in a₂ = 2 ∧ deg G_in a₃ = 2 := by
   have hle2 : ∀ a ∈ H9, deg G_in a ≤ 2 := fun a ha => by
     have hsub : inc G_in a ⊆ (H9.erase a).image (fun q => ({a, q} : Block)) := fun e he => by
       rw [inc, mem_filter] at he; obtain ⟨q, hqa, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp (mem_filter.mp he.1).1).2 he.2
       have heH : ({a, q} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {a, q}) (s₂ := H9)) (by rw [(mem_filter.mp he.1).2, card_pair hqa.symm])).symm ▸ inter_subset_right
       exact mem_image.mpr ⟨q, mem_erase.mpr ⟨hqa, heH (mem_insert_of_mem (mem_singleton_self q))⟩, rfl⟩
     have hc3 : H9.card = 3 := by rw [card_insert_of_notMem, card_pair ha23]; simp [ha12, ha13]
     exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem ha, hc3]))
   have := hle2 a₁ ha1H; have := hle2 a₂ ha2H; have := hle2 a₃ ha3H; omega
 have hN1c : (N a₁).card = 6 := by have := hN_card a₁ ha1H; omega
 have hN2c : (N a₂).card = 4 := by have := hN_card a₂ ha2H; omega
 have hN3c : (N a₃).card = 4 := by have := hN_card a₃ ha3H; omega
 have hno1_a1 : ∀ u ∈ N a₁, 2 ≤ deg G' u := fun u hu => by
   by_contra hlt
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{a₁, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self _)⟩⟩
   have hG17 : G'.card = 17 := by omega
   have hdisj : Disjoint Z {u} := by rw [disjoint_singleton_right]; intro hz; have := (mem_filter.mp hz).2; omega
   have := (card_le_card (union_subset hZ_sub_odd (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ u, by omega⟩)))).trans hodd_le
   rw [card_union_of_disjoint hdisj, card_singleton] at this; omega
 have hD1 := h9_3_D_empty_perm a₁ a₂ a₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt hno1_a1
 have hD2 := h9_3_D_empty_perm a₂ a₁ a₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₂ ha2H (by omega) u hu)
 have hD3 := h9_3_D_empty_perm a₃ a₁ a₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₃ ha3H (by omega) u hu)
 have hvenn := three_set_venn (N a₁) (N a₂) (N a₃); rw [← hZ_eq] at hvenn
 obtain ⟨u1, u2, hu12, hu_eq⟩ := card_eq_two.mp (by omega : ((N a₁ ∩ N a₂) \ N a₃).card = 2)
 obtain ⟨v1, v2, hv12, hv_eq⟩ := card_eq_two.mp (by omega : ((N a₁ ∩ N a₃) \ N a₂).card = 2)
 have hS23_0 : ((N a₂ ∩ N a₃) \ N a₁).card = 0 := by omega
 have hu1m := hu_eq.symm ▸ mem_insert_self u1 {u2}; have hu2m := hu_eq.symm ▸ mem_insert_of_mem (mem_singleton_self u2)
 have hv1m := hv_eq.symm ▸ mem_insert_self v1 {v2}; have hv2m := hv_eq.symm ▸ mem_insert_of_mem (mem_singleton_self v2)
 have hN1'' : ((N a₁).erase z2).erase z1 = {u1, u2, v1, v2} := by
   ext u; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   · rintro ⟨h1, h2, hu⟩; by_cases m2 : u ∈ N a₂ <;> by_cases m3 : u ∈ N a₃
     · exfalso; have : u ∈ ({z1, z2} : Block) := hz_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨hu, m2⟩, m3⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact h1 rfl; exact h2 rfl]
     · have : u ∈ ({u1, u2} : Block) := hu_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu, m2⟩, m3⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
     · have : u ∈ ({v1, v2} : Block) := hv_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu, m3⟩, m2⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
     · exfalso; rw [card_eq_zero] at hD1; exact notMem_empty u (hD1 ▸ mem_sdiff.mpr ⟨hu, by rw [mem_union, not_or]; exact ⟨m2, m3⟩⟩)
   · rintro (rfl | rfl | rfl | rfl)
     · exact ⟨fun h => (mem_sdiff.mp hu1m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz1m)).2), fun h => (mem_sdiff.mp hu1m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz2m)).2), (mem_inter.mp (mem_sdiff.mp hu1m).1).1⟩
     · exact ⟨fun h => (mem_sdiff.mp hu2m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz1m)).2), fun h => (mem_sdiff.mp hu2m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz2m)).2), (mem_inter.mp (mem_sdiff.mp hu2m).1).1⟩
     · exact ⟨fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hv1m).1).1⟩
     · exact ⟨fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hv2m).1).1⟩
 have hN2'' : ((N a₂).erase z2).erase z1 = {u1, u2} := by
   ext u; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   · rintro ⟨h1, h2, hu⟩; by_cases m1 : u ∈ N a₁ <;> by_cases m3 : u ∈ N a₃
     · exfalso; have : u ∈ ({z1, z2} : Block) := hz_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨m1, hu⟩, m3⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact h1 rfl; exact h2 rfl]
     · have hu_in : u ∈ ({u1, u2} : Block) := hu_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨m1, hu⟩, m3⟩; simpa using hu_in
     · exfalso; rw [card_eq_zero] at hS23_0; exact notMem_empty u (hS23_0 ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu, m3⟩, m1⟩)
     · exfalso; rw [card_eq_zero] at hD2; exact notMem_empty u (hD2 ▸ mem_sdiff.mpr ⟨hu, by rw [mem_union, not_or]; exact ⟨m1, m3⟩⟩)
   · rintro (rfl | rfl)
     · exact ⟨fun h => (mem_sdiff.mp hu1m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz1m)).2), fun h => (mem_sdiff.mp hu1m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz2m)).2), (mem_inter.mp (mem_sdiff.mp hu1m).1).2⟩
     · exact ⟨fun h => (mem_sdiff.mp hu2m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz1m)).2), fun h => (mem_sdiff.mp hu2m).2 (h ▸ (mem_inter.mp (hZ_eq ▸ hz2m)).2), (mem_inter.mp (mem_sdiff.mp hu2m).1).2⟩
 have hN3'' : ((N a₃).erase z2).erase z1 = {v1, v2} := by
   ext u; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   · rintro ⟨h1, h2, hu⟩; by_cases m1 : u ∈ N a₁ <;> by_cases m2 : u ∈ N a₂
     · exfalso; have : u ∈ ({z1, z2} : Block) := hz_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨m1, m2⟩, hu⟩; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> [exact h1 rfl; exact h2 rfl]
     · have hu_in : u ∈ ({v1, v2} : Block) := hv_eq ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨m1, hu⟩, m2⟩; simpa using hu_in
     · exfalso; rw [card_eq_zero] at hS23_0; exact notMem_empty u (hS23_0 ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨m2, hu⟩, m1⟩)
     · exfalso; rw [card_eq_zero] at hD3; exact notMem_empty u (hD3 ▸ mem_sdiff.mpr ⟨hu, by rw [mem_union, not_or]; exact ⟨m1, m2⟩⟩)
   · rintro (rfl | rfl)
     · exact ⟨fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hv1m).1).2⟩
     · exact ⟨fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1m)).1).2), fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz2m)).1).2), (mem_inter.mp (mem_sdiff.mp hv2m).1).2⟩
 exact case_H9_3_a2_ein3_668_color hL hS'L hnot ha12 ha13 ha23 hz12 hu12 hv12
   (fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu1m).1).2))
   (fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu1m).1).2))
   (fun h => (mem_sdiff.mp hv1m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu2m).1).2))
   (fun h => (mem_sdiff.mp hv2m).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hu2m).1).2))
   hG'_hit hb6 hGin_sub (by rw [card_U3_eq hb6.1]; have := hdeg_bal a₁; omega)
   ((card_U3_eq hb6.1 _).le.trans (hH9_deg a₂ (hH9_eq.symm ▸ ha2H)).2) ((card_U3_eq hb6.1 _).le.trans (hH9_deg a₃ (hH9_eq.symm ▸ ha3H)).2)
   hFz1 hW_le4 (hU5N a₁ ha1H u1 (mem_inter.mp (mem_sdiff.mp hu1m).1).1).1
   (hU5N a₁ ha1H u2 (mem_inter.mp (mem_sdiff.mp hu2m).1).1).1
   (hU5N a₁ ha1H v1 (mem_inter.mp (mem_sdiff.mp hv1m).1).1).2 (hU5N a₁ ha1H v1 (mem_inter.mp (mem_sdiff.mp hv1m).1).1).1
   (hU5N a₁ ha1H v2 (mem_inter.mp (mem_sdiff.mp hv2m).1).1).1
   hN1'' hN2'' hN3''
private lemma case_H9_3_a2_ein3 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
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
   (hZ2 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 2)
   (hGin3 : ((S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)).card = 3)
   (hd1_or : deg (S'.filter (fun b => b.card = 2)) a₁ = 6 ∨ deg (S'.filter (fun b => b.card = 2)) a₁ = 8)
   (hd2_6 : deg (S'.filter (fun b => b.card = 2)) a₂ = 6) (hd3_6 : deg (S'.filter (fun b => b.card = 2)) a₃ = 6) : False := by
 rcases hd1_or with hd6 | hd8
 · exact case_H9_3_a2_ein3_666 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3 hZ2 hGin3 hd6 hd2_6 hd3_6
 · exact case_H9_3_a2_ein3_668 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3 hZ2 hGin3 hd8 hd2_6 hd3_6
lemma case_H9_3_a_eq_2 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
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
   (hZ2 : ((univ \ ({h₁, h₂, h₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 2) : False := by
 obtain ⟨hGin_sub, hGin_le3, hE2_le18, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq0, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {h₁, h₂, h₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 set Z := U.filter (fun u => deg G' u = 3)
 have h1H : h₁ ∈ H9 := by simp [H9]
 have h2H : h₂ ∈ H9 := by simp [H9]
 have h3H : h₃ ∈ H9 := by simp [H9]
 have hd1 := hH9_deg h₁ (hH9_eq.symm ▸ h1H)
 have hd2 := hH9_deg h₂ (hH9_eq.symm ▸ h2H)
 have hd3 := hH9_deg h₃ (hH9_eq.symm ▸ h3H)
 have hZ_sub_odd : Z ⊆ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1) := fun z hz => mem_filter.mpr ⟨mem_univ z, by rw [(mem_filter.mp hz).2]⟩
 have hG'le17 : G'.card ≤ 17 := by have := (card_le_card hZ_sub_odd).trans hodd_le; omega
 have hGin_pos : 1 ≤ G_in.card := by omega
 have hperm_hit : ∀ (a₁ a₂ a₃ : Fin 13), ({a₁, a₂, a₃} : Block) = H9 → ∀ e ∈ G', a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e := fun a₁ a₂ a₃ haH e he => by
   rcases hG'_hit e he with h | h | h
   · have hm : h₁ ∈ ({a₁, a₂, a₃} : Block) := haH.symm ▸ h1H; simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
   · have hm : h₂ ∈ ({a₁, a₂, a₃} : Block) := haH.symm ▸ h2H; simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
   · have hm : h₃ ∈ ({a₁, a₂, a₃} : Block) := haH.symm ▸ h3H; simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
 rcases (by omega : G_in.card = 1 ∨ G_in.card = 2 ∨ G_in.card = 3) with hGin1 | hGin2 | hGin3
 · obtain ⟨e0, he0_eq⟩ := card_eq_one.mp hGin1
   have he0_mem : e0 ∈ G_in := he0_eq.symm ▸ mem_singleton_self e0
   rcases hGin_sub e0 he0_mem with rfl | rfl | rfl
   · exact case_H9_3_a2_ein1 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 hZ2 he0_eq
   · exact case_H9_3_a2_ein1 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h13 h12 h23.symm (by rw [hH9_eq, tperm132]) (hperm_hit h₁ h₃ h₂ (tperm132 _ _ _)) hall3 (by rw [tperm132]; exact hZ2) (by rw [tperm132]; exact he0_eq)
   · exact case_H9_3_a2_ein1 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h23 h12.symm h13.symm (by rw [hH9_eq, tperm231]) (hperm_hit h₂ h₃ h₁ (tperm231 _ _ _)) hall3 (by rw [tperm231]; exact hZ2) (by rw [tperm231]; exact he0_eq)
 · obtain ⟨e1, e2, he12, hGeq⟩ := card_eq_two.mp hGin2
   have he1m : e1 ∈ G_in := hGeq.symm ▸ mem_insert_self _ _
   have he2m : e2 ∈ G_in := hGeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
   rcases hGin_sub e1 he1m with rfl | rfl | rfl <;> rcases hGin_sub e2 he2m with rfl | rfl | rfl
   · exact (he12 rfl).elim
   · exact case_H9_3_a2_ein2 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12.symm h23 h13 (by rw [hH9_eq, tperm213]) (hperm_hit h₂ h₁ h₃ (tperm213 _ _ _)) hall3 (by rw [tperm213]; exact hZ2) (by rw [tperm213]; change G_in = _; rw [hGeq, pair_comm h₁ h₂])
   · exact case_H9_3_a2_ein2 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 hZ2 hGeq
   · exact case_H9_3_a2_ein2 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12.symm h23 h13 (by rw [hH9_eq, tperm213]) (hperm_hit h₂ h₁ h₃ (tperm213 _ _ _)) hall3 (by rw [tperm213]; exact hZ2) (by rw [tperm213]; change G_in = _; rw [hGeq, pair_comm ({h₁, h₃} : Block), pair_comm h₁ h₂])
   · exact (he12 rfl).elim
   · exact case_H9_3_a2_ein2 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h13 h12 h23.symm (by rw [hH9_eq, tperm132]) (hperm_hit h₁ h₃ h₂ (tperm132 _ _ _)) hall3 (by rw [tperm132]; exact hZ2) (by rw [tperm132]; change G_in = _; rw [hGeq, pair_comm h₂ h₃])
   · exact case_H9_3_a2_ein2 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 hZ2 (by change G_in = _; rw [hGeq, pair_comm ({h₂, h₃} : Block)])
   · exact case_H9_3_a2_ein2 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h13 h12 h23.symm (by rw [hH9_eq, tperm132]) (hperm_hit h₁ h₃ h₂ (tperm132 _ _ _)) hall3 (by rw [tperm132]; exact hZ2) (by rw [tperm132]; change G_in = _; rw [hGeq, pair_comm ({h₂, h₃} : Block), pair_comm h₂ h₃])
   · exact (he12 rfl).elim
 · have hG_or : (deg G' h₁ = 6 ∧ deg G' h₂ = 6 ∧ deg G' h₃ = 6) ∨
       (deg G' h₁ = 8 ∧ deg G' h₂ = 6 ∧ deg G' h₃ = 6) ∨
       (deg G' h₂ = 8 ∧ deg G' h₁ = 6 ∧ deg G' h₃ = 6) ∨
       (deg G' h₃ = 8 ∧ deg G' h₁ = 6 ∧ deg G' h₂ = 6) := by
     have hG15 : 15 ≤ G'.card := by omega
     by_cases h15 : G'.card = 15
     · exact Or.inl ⟨by omega, by omega, by omega⟩
     · by_cases h16 : G'.card = 16
       · exfalso
         have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N h₁ then 1 else 0) + (if u ∈ N h₂ then 1 else 0) + (if u ∈ N h₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
         have hD1 := h9_3_D_empty_perm h₁ h₂ h₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt (fun u hu => hno_deg1 h₁ h1H (by omega) u hu)
         have hD2 := h9_3_D_empty_perm h₂ h₁ h₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 h₂ h2H (by omega) u hu)
         have hD3 := h9_3_D_empty_perm h₃ h₁ h₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 h₃ h3H (by omega) u hu)
         have hvenn := three_set_venn (N h₁) (N h₂) (N h₃); rw [← hZ_eq0] at hvenn
         have := hN_card h₁ h1H; have := hN_card h₂ h2H; have := hN_card h₃ h3H; omega
       · have h17 : G'.card = 17 := by omega
         have hev : ∀ h ∈ H9, deg G' h % 2 = 0 := fun h hh => by
           by_contra hodd
           have hdisj : Disjoint Z {h} := by rw [disjoint_singleton_right]; intro hz; exact (mem_sdiff.mp (mem_filter.mp hz).1).2 hh
           have := (card_le_card (union_subset hZ_sub_odd (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ h, by omega⟩)))).trans hodd_le
           rw [card_union_of_disjoint hdisj, card_singleton] at this; omega
         have := hev h₁ h1H; have := hev h₂ h2H; have := hev h₃ h3H; omega
   rcases hG_or with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
   · exact case_H9_3_a2_ein3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 hZ2 hGin3 (Or.inl h1) h2 h3
   · exact case_H9_3_a2_ein3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 hZ2 hGin3 (Or.inr h1) h2 h3
   · exact case_H9_3_a2_ein3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12.symm h23 h13 (by rw [hH9_eq, tperm213]) (hperm_hit h₂ h₁ h₃ (tperm213 _ _ _)) hall3 (by rw [tperm213]; exact hZ2) (by rw [tperm213]; exact hGin3) (Or.inr h2) h1 h3
   · exact case_H9_3_a2_ein3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h13.symm h23.symm h12 (by rw [hH9_eq, tperm312]) (hperm_hit h₃ h₁ h₂ (tperm312 _ _ _)) hall3 (by rw [tperm312]; exact hZ2) (by rw [tperm312]; exact hGin3) (Or.inr h3) h1 h2
private lemma case_H9_3_a1_ein2_run {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   {a₁ a₂ a₃ z₁ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   {c3 : Block → Fin 13} (hb6 : IsBounded6 L c3)
   (hGeq : (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2) = {{a₁, a₂}, {a₂, a₃}})
   (hne_e : ({a₁, a₂} : Block) ≠ {a₂, a₃})
   (hd1_2 : deg (L3 L) a₁ ≤ 3) (hd2_2 : deg (L3 L) a₂ ≤ 3)
   (hU1_3 : (U3 L c3 a₁).card ≤ 3) (hU2_bal : deg (L3 L) a₂ + deg (S'.filter (fun b => b.card = 2)) a₂ ≤ 9)
   (hU3_bal : deg (L3 L) a₃ + deg (S'.filter (fun b => b.card = 2)) a₃ ≤ 9)
   (hd2_ge6 : 6 ≤ deg (S'.filter (fun b => b.card = 2)) a₂)
   (hd3_ge6 : 6 ≤ deg (S'.filter (fun b => b.card = 2)) a₃)
   (hsumA : 6 + deg (S'.filter (fun b => b.card = 2)) a₂ + deg (S'.filter (fun b => b.card = 2)) a₃ = 19)
   (hW_le4 : (U3 L c3 z₁).card ≤ 4) :
   let G' := S'.filter (fun b => b.card = 2)
   let H9 : Block := {a₁, a₂, a₃}
   let U : Block := univ \ H9
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   let N1' := (N a₁).erase z₁
   let N2' := (N a₂).erase z₁
   let N3' := (N a₃).erase z₁
   let W := U3 L c3 z₁
   (∀ u ∈ N1', deg (L3 L) u ≤ 5) → (∀ u ∈ N2', deg (L3 L) u ≤ 5) →
   N1'.card = 4 → N2'.card = deg G' a₂ - 3 → N3'.card = deg G' a₃ - 2 →
   (N2' ∩ N3').card ≤ (if deg G' a₂ = 6 then 2 else 4) → Disjoint (N1' ∩ N2') (N1' ∩ N3') →
   ∀ (c12 c23 : Fin 13) (f₃ : Fin 13 → Fin 13), c12 ≠ c23 → c12 ∉ U3 L c3 a₁ → c12 ∉ U3 L c3 a₂ → c23 ∉ U3 L c3 a₂ → c23 ∉ U3 L c3 a₃ →
     Set.InjOn f₃ (N3' : Set (Fin 13)) → (∀ u ∈ N3', f₃ u ∈ (F13 L c3 a₃).erase c23 ∧ f₃ u ∉ U3 L c3 u) →
     (W.card = 4 → 1 ≤ ((insert c12 (U3 L c3 a₁)) ∩ W).card ∧ 1 ≤ ((U3 L c3 a₂ ∪ {c12, c23}) ∩ W).card ∧ 1 ≤ ((insert c23 (U3 L c3 a₃) ∪ N3'.image f₃) ∩ W).card ∧
       (2 ≤ ((insert c12 (U3 L c3 a₁)) ∩ W).card ∨ 2 ≤ ((U3 L c3 a₂ ∪ {c12, c23}) ∩ W).card ∨ 2 ≤ ((insert c23 (U3 L c3 a₃) ∪ N3'.image f₃) ∩ W).card)) →
     (W.card = 3 → 1 ≤ ((insert c12 (U3 L c3 a₁)) ∩ W).card ∨ 1 ≤ ((U3 L c3 a₂ ∪ {c12, c23}) ∩ W).card ∨ 1 ≤ ((insert c23 (U3 L c3 a₃) ∪ N3'.image f₃) ∩ W).card) → False := by
 intro G' H9 U N N1' N2' N3' W hdeg1 hdeg2 hN1'c hN2'c hN3'c hN23_b hdisj1 c12 c23 f₃ hc123 h12a h12b h23a h23b hf3i hf3m hW4 hW3
 change deg (L3 L) a₂ + deg G' a₂ ≤ 9 at hU2_bal
 change deg (L3 L) a₃ + deg G' a₃ ≤ 9 at hU3_bal
 change 6 ≤ deg G' a₂ at hd2_ge6
 change 6 ≤ deg G' a₃ at hd3_ge6
 change 6 + deg G' a₂ + deg G' a₃ = 19 at hsumA
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 let F1 : Finset (Fin 13) := (F13 L c3 a₁).erase c12
 let F2 : Finset (Fin 13) := ((F13 L c3 a₂).erase c12).erase c23
 have hF1c : 9 ≤ F1.card := by dsimp only [F1]; rw [card_erase_of_mem (mem_F13.mpr h12a), card_F13_eq hb6.1]; omega
 have hF2c : 11 - deg (L3 L) a₂ ≤ F2.card := by dsimp only [F2]; rw [card_erase_of_mem (mem_erase.mpr ⟨hc123.symm, mem_F13.mpr h23a⟩), card_erase_of_mem (mem_F13.mpr h12b), card_F13_eq hb6.1]; omega
 obtain ⟨f₂, hf2i, hf2m⟩ := hall_step2_pass hL hmax hb6 N2' N3' F2 f₃ hf3i hdeg2 (by
   by_cases hd2_6 : deg G' a₂ = 6
   · simp only [hd2_6, ↓reduceIte] at hN23_b
     exact Or.inr (Or.inr ⟨by omega, by omega, by omega, (card_le_card (filter_subset _ _)).trans hN23_b⟩)
   · simp only [hd2_6, ↓reduceIte] at hN23_b
     exact Or.inr (Or.inl ⟨by omega, by omega, hN23_b⟩))
 have hf2_3 : ∀ u ∈ N2' ∩ N3', f₂ u ≠ f₃ u := fun u hu => by rw [mem_inter] at hu; have h := (hf2m u hu.1).2; rw [if_pos hu.2, mem_insert, not_or] at h; exact h.1
 let Blk1 := fun u => U3 L c3 u ∪ (if u ∈ N3' then {f₃ u} else ∅) ∪ (if u ∈ N2' then {f₂ u} else ∅)
 obtain ⟨f₁, hf1i, hf1m⟩ := hall_color_star N1' F1 Blk1 (by
   intro T hTN hTne
   have hT4 : T.card ≤ 4 := (card_le_card hTN).trans_eq hN1'c
   have hbl := blockers_2prev_linear hL hmax hb6 hf3i hf2i (fun u hu => (hf2_3 u (inter_comm N3' N2' ▸ hu)).symm) hTne F1 (fun u hu => by
     have hnb : u ∉ N3' ∩ N2' := fun hm => by rw [mem_inter] at hm; exact disjoint_left.mp hdisj1 (mem_inter.mpr ⟨hTN hu, hm.2⟩) (mem_inter.mpr ⟨hTN hu, hm.1⟩)
     rw [if_neg hnb]; exact hdeg1 u (hTN hu))
   have hdisjT : Disjoint (T ∩ N3') (T ∩ N2') := by rw [disjoint_left]; intro u h1 h2; rw [mem_inter] at h1 h2; exact disjoint_left.mp hdisj1 (mem_inter.mpr ⟨hTN h1.1, h2.2⟩) (mem_inter.mpr ⟨hTN h1.1, h1.2⟩)
   have hsumT : (T ∩ N3').card + (T ∩ N2').card ≤ T.card := by rw [← card_union_of_disjoint hdisjT]; exact card_le_card (union_subset inter_subset_left inter_subset_left)
   have h1 := hbl.1; have h2 := hbl.2.2.1; have h4 := hbl.2.2.2.2.1; dsimp only [Blk1] at h1 h2 h4 ⊢
   by_cases ht4 : T.card = 4; · have := h4 ht4; omega
   · omega)
 set B1 := insert c12 (U3 L c3 a₁) ∪ N1'.image f₁
 set B2 := U3 L c3 a₂ ∪ {c12, c23} ∪ N2'.image f₂
 set B3 := insert c23 (U3 L c3 a₃) ∪ N3'.image f₃
 have hB1c : B1.card ≤ 8 := (card_union_le _ _).trans (Nat.add_le_add ((card_insert_le _ _).trans (by omega : (U3 L c3 a₁).card + 1 ≤ 4)) (card_image_le.trans (by omega : N1'.card ≤ 4)))
 have hB2c : B2.card ≤ 8 := ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_U3_eq hb6.1 a₂).le (card_pair_le2 _ _))) (card_image_le.trans (by omega : N2'.card ≤ deg G' a₂ - 3)))).trans (by omega)
 have hB3c : B3.card ≤ 8 := ((card_union_le _ _).trans (Nat.add_le_add ((card_insert_le _ _).trans (by rw [card_U3_eq hb6.1] : (U3 L c3 a₃).card + 1 ≤ deg (L3 L) a₃ + 1)) (card_image_le.trans (by omega : N3'.card ≤ deg G' a₃ - 2)))).trans (by omega)
 obtain ⟨g1, g2, g3, hg12, hg13, hg23, hg1, hg2, hg3⟩ := color_z_from_hits B1 B2 B3 W hW_le4 (by omega) hB2c hB3c
   (fun hw4 => by
     have h := hW4 hw4
     refine ⟨h.1.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)), h.2.1.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)), h.2.2.1, ?_⟩
     rcases h.2.2.2 with a | b | c; exact Or.inl ⟨hB1c, a.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))⟩; exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)))); exact Or.inr (Or.inr c))
   (fun hw3 => by rcases hW3 hw3 with a | b | c; exact Or.inl ⟨hB1c, a.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))⟩; exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)))); exact Or.inr (Or.inr c))
 rw [mem_sdiff, mem_sdiff] at hg1 hg2 hg3
 let cIn : Block → Fin 13 := fun e => if e = {a₁, a₂} then c12 else c23
 refine contradict_of_3stars_z hL hS'L hnot (z := z₁) ha12 ha13 ha23 hG'_hit hb6.1 (cIn := cIn) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (g₁ := g1) (g₂ := g2) (g₃ := g3)
   (by intro a ha b hb hne _; change a ∈ G_in at ha; change b ∈ G_in at hb; rw [hGeq, mem_insert, mem_singleton] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl; exact (hne rfl).elim; dsimp only [cIn]; rw [if_pos rfl, if_neg hne_e.symm]; exact hc123; dsimp only [cIn]; rw [if_neg hne_e.symm, if_pos rfl]; exact hc123.symm; exact (hne rfl).elim)
   (by intro e he v hv; change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; dsimp only [cIn]; rw [if_pos rfl]; rw [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption; dsimp only [cIn]; rw [if_neg hne_e.symm]; rw [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
   hf1i hf2i hf3i
   (by intro u hu; have hm := hf1m u hu; dsimp only [F1] at hm; rw [mem_erase, mem_F13] at hm
       refine ⟨hm.1.2, fun hU => hm.2 (mem_union_left _ (mem_union_left _ hU)), fun e he h1e => ?_⟩
       change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; dsimp only [cIn]; rw [if_pos rfl]; exact hm.1.1; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h'])
   (by intro u hu; have hm := hf2m u hu; dsimp only [F2] at hm; rw [mem_erase, mem_erase, mem_F13] at hm
       refine ⟨hm.1.2.2, fun hU => hm.2 (by split_ifs; exact mem_insert_of_mem hU; exact hU), fun e he _ => ?_⟩
       change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; dsimp only [cIn]; rw [if_pos rfl]; exact hm.1.2.1; dsimp only [cIn]; rw [if_neg hne_e.symm]; exact hm.1.1)
   (by intro u hu; have hm := hf3m u hu; rw [mem_erase, mem_F13] at hm
       refine ⟨hm.1.2, hm.2, fun e he h3e => ?_⟩
       change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; dsimp only [cIn]; rw [if_neg hne_e.symm]; exact hm.1.1)
   (by intro u hu; rw [mem_inter] at hu; intro heq; exact (hf1m u hu.1).2 (mem_union_right _ (by rw [if_pos hu.2, mem_singleton]; exact heq)))
   (by intro u hu; rw [mem_inter] at hu; intro heq; exact (hf1m u hu.1).2 (mem_union_left _ (mem_union_right _ (by rw [if_pos hu.2, mem_singleton]; exact heq))))
   hf2_3 hg12 hg13 hg23
   (by refine ⟨fun h => hg1.2 (mem_union_left _ (mem_insert_of_mem h)), hg1.1.2, fun e he h1e => ?_, fun u hu heq => hg1.2 (mem_union_right _ (mem_image.mpr ⟨u, hu, heq.symm⟩))⟩
       change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; dsimp only [cIn]; rw [if_pos rfl]; exact fun h => hg1.2 (mem_union_left _ (h ▸ mem_insert_self _ _)); exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h'])
   (by refine ⟨fun h => hg2.2 (mem_union_left _ (mem_union_left _ h)), hg2.1.2, fun e he _ => ?_, fun u hu heq => hg2.2 (mem_union_right _ (mem_image.mpr ⟨u, hu, heq.symm⟩))⟩
       change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; dsimp only [cIn]; rw [if_pos rfl]; exact fun h => hg2.2 (mem_union_left _ (mem_union_right _ (h ▸ mem_insert_self _ _))); dsimp only [cIn]; rw [if_neg hne_e.symm]; exact fun h => hg2.2 (mem_union_left _ (mem_union_right _ (h ▸ mem_insert_of_mem (mem_singleton_self _)))))
   (by refine ⟨fun h => hg3.2 (mem_union_left _ (mem_insert_of_mem h)), hg3.1.2, fun e he h3e => ?_, fun u hu heq => hg3.2 (mem_union_right _ (mem_image.mpr ⟨u, hu, heq.symm⟩))⟩
       change e ∈ G_in at he; rw [hGeq, mem_insert, mem_singleton] at he; rcases he with rfl | rfl; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; dsimp only [cIn]; rw [if_neg hne_e.symm]; exact fun h => hg3.2 (mem_union_left _ (h ▸ mem_insert_self _ _)))
private lemma case_H9_3_a1_ein2 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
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
   (hZ1 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 1)
   (hGeq : (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2) = {{a₁, a₂}, {a₂, a₃}}) (hG'17 : (S'.filter (fun b => b.card = 2)).card = 17) (hd1_6 : deg (S'.filter (fun b => b.card = 2)) a₁ = 6) : False := by
 obtain ⟨hGin_sub, hGin_le3, hE2_le18, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {a₁, a₂, a₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 set Z := U.filter (fun u => deg G' u = 3)
 have ha1H : a₁ ∈ H9 := by simp [H9]
 have ha2H : a₂ ∈ H9 := by simp [H9]
 have ha3H : a₃ ∈ H9 := by simp [H9]
 have hd1 := hH9_deg a₁ (hH9_eq.symm ▸ ha1H)
 have hd2 := hH9_deg a₂ (hH9_eq.symm ▸ ha2H)
 have hd3 := hH9_deg a₃ (hH9_eq.symm ▸ ha3H)
 have hZ_sub_odd : Z ⊆ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1) := fun z hz => mem_filter.mpr ⟨mem_univ z, by rw [(mem_filter.mp hz).2]⟩
 have hG'le17 : G'.card ≤ 17 := by have := (card_le_card hZ_sub_odd).trans hodd_le; omega
 obtain ⟨z₁, hz1_eq⟩ := card_eq_one.mp hZ1
 have hz1Z : z₁ ∈ Z := hz1_eq.symm ▸ mem_singleton_self z₁
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 have hdeg5N : ∀ h ∈ H9, ∀ u ∈ N h, deg (L3 L) u ≤ 5 := fun h _ u hu => by
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{h, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
   have := hdeg_bal u; omega
 have hW_le4 : (U3 L c3 z₁).card ≤ 4 := by rw [card_U3_eq hb6.1]; have := hdeg_bal z₁; have := (mem_filter.mp hz1Z).2; omega
 set W := U3 L c3 z₁
 have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N a₁ then 1 else 0) + (if u ∈ N a₂ then 1 else 0) + (if u ∈ N a₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hGin2 : G_in.card = 2 := by
   have hne : ({a₁, a₂} : Block) ≠ {a₂, a₃} := fun h => by have hm : a₁ ∈ ({a₂, a₃} : Block) := h ▸ mem_insert_self _ _; rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> [exact ha12 rfl; exact ha13 rfl]
   rw [hGeq, card_pair hne]
 have hsumA : deg G' a₁ + deg G' a₂ + deg G' a₃ = 19 := by omega
 have hd2_ge6 := hd2.1; have hd3_ge6 := hd3.1
 have hne_e : ({a₁, a₂} : Block) ≠ {a₂, a₃} := fun h => by have hm : a₁ ∈ ({a₂, a₃} : Block) := h ▸ mem_insert_self _ _; rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> [exact ha12 rfl; exact ha13 rfl]
 have hdin : deg G_in a₁ = 1 ∧ deg G_in a₂ = 2 ∧ deg G_in a₃ = 1 := by
   have h1 : inc G_in a₁ = {{a₁, a₂}} := by ext e; simp only [inc, hGeq, mem_filter, mem_insert, mem_singleton]; exact ⟨fun ⟨he, h⟩ => by rcases he with rfl | rfl; rfl; exfalso; rw [mem_insert, mem_singleton] at h; rcases h with h' | h' <;> [exact ha12 h'; exact ha13 h'], fun h => ⟨Or.inl h, h ▸ mem_insert_self _ _⟩⟩
   have h2 : inc G_in a₂ = {{a₁, a₂}, {a₂, a₃}} := by ext e; simp only [inc, hGeq, mem_filter, mem_insert, mem_singleton]; exact ⟨And.left, fun h => ⟨h, by rcases h with rfl | rfl <;> simp⟩⟩
   have h3 : inc G_in a₃ = {{a₂, a₃}} := by ext e; simp only [inc, hGeq, mem_filter, mem_insert, mem_singleton]; exact ⟨fun ⟨he, h⟩ => by rcases he with rfl | rfl; exfalso; rw [mem_insert, mem_singleton] at h; rcases h with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; rfl, fun h => ⟨Or.inr h, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
   rw [deg, deg, deg, h1, h2, h3, card_singleton, card_pair hne_e]; exact ⟨rfl, rfl, rfl⟩
 have hN1c : (N a₁).card = 5 := by have := hN_card a₁ ha1H; omega
 have hN2c : (N a₂).card = deg G' a₂ - 2 := by have := hN_card a₂ ha2H; omega
 have hN3c : (N a₃).card = deg G' a₃ - 1 := by have := hN_card a₃ ha3H; omega
 have hz1N1 : z₁ ∈ N a₁ := (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1Z)).1).1
 have hz1N2 : z₁ ∈ N a₂ := (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1Z)).1).2
 have hz1N3 : z₁ ∈ N a₃ := (mem_inter.mp (hZ_eq ▸ hz1Z)).2
 set N1' := (N a₁).erase z₁; set N2' := (N a₂).erase z₁; set N3' := (N a₃).erase z₁
 have hN1'c : N1'.card = 4 := by rw [card_erase_of_mem hz1N1, hN1c]
 have hN2'c : N2'.card = deg G' a₂ - 3 := by rw [card_erase_of_mem hz1N2, hN2c]; omega
 have hN3'c : N3'.card = deg G' a₃ - 2 := by rw [card_erase_of_mem hz1N3, hN3c]; omega
 have hdisj1 : Disjoint (N1' ∩ N2') (N1' ∩ N3') := by
   rw [disjoint_left]; intro u h1 h2; rw [mem_inter, mem_erase] at h1 h2
   exact h1.1.1 (mem_singleton.mp (hz1_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1.1.2, (mem_erase.mp h1.2).2⟩, (mem_erase.mp h2.2).2⟩))
 have hD1 := h9_3_D_empty_perm a₁ a₂ a₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt (fun u hu => hno_deg1 a₁ ha1H (by omega) u hu)
 have hD2 := h9_3_D_empty_perm a₂ a₁ a₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₂ ha2H (by omega) u hu)
 have hD3 := h9_3_D_empty_perm a₃ a₁ a₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₃ ha3H (by omega) u hu)
 have hvenn := three_set_venn (N a₁) (N a₂) (N a₃); rw [← hZ_eq, hZ1] at hvenn
 have hN23'_c : (N2' ∩ N3').card = ((N a₂ ∩ N a₃) \ N a₁).card := by
   congr 1; ext u; simp only [N2', N3', mem_inter, mem_erase, mem_sdiff]
   exact ⟨fun ⟨⟨huz, h2⟩, ⟨_, h3⟩⟩ => ⟨⟨h2, h3⟩, fun h1 => huz (mem_singleton.mp (hz1_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, h2⟩, h3⟩))⟩,
          fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨fun h => h1 (h ▸ hz1N1), h2⟩, ⟨fun h => h1 (h ▸ hz1N1), h3⟩⟩⟩
 have hU1_3 : (U3 L c3 a₁).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg a₁ (hH9_eq.symm ▸ ha1H)).2
 have hU2_3 : (U3 L c3 a₂).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg a₂ (hH9_eq.symm ▸ ha2H)).2
 have hU3_3 : (U3 L c3 a₃).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg a₃ (hH9_eq.symm ▸ ha3H)).2
 have hU2_bal : deg (L3 L) a₂ + deg G' a₂ ≤ 9 := by have := hdeg_bal a₂; omega
 have hU3_bal : deg (L3 L) a₃ + deg G' a₃ ≤ 9 := by have := hdeg_bal a₃; omega
 have hN23_b : (N2' ∩ N3').card ≤ if deg G' a₂ = 6 then 2 else 4 := by split_ifs <;> omega
 have hrun_P3 := case_H9_3_a1_ein2_run hL hmax hS'L hnot ha12 ha13 ha23 hG'_hit hb6 hGeq hne_e hd1.2 hd2.2 hU1_3 hU2_bal hU3_bal hd2_ge6 hd3_ge6 (by change 6 + deg G' a₂ + deg G' a₃ = 19; change deg G' a₁ = 6 at hd1_6; omega) hW_le4 (fun u hu => hdeg5N a₁ ha1H u (mem_of_mem_erase hu)) (fun u hu => hdeg5N a₂ ha2H u (mem_of_mem_erase hu)) hN1'c hN2'c hN3'c hN23_b hdisj1
 by_cases hw4 : W.card = 4
 · rcases pick_P3_hitting_W (U3 L c3 a₁) (U3 L c3 a₂) (U3 L c3 a₃) W hU1_3 hU2_3 hU3_3 hw4 with
       ⟨c12, c23, hne, h12a, h12b, h23a, h23b, hw1, hw2, hw3, hwm⟩ | ⟨hA1e, hA3e, hA2_3⟩
   · have hF3c : 9 ≤ ((F13 L c3 a₃).erase c23).card := by rw [card_erase_of_mem (mem_F13.mpr h23b), card_F13_eq hb6.1]; omega
     obtain ⟨f₃, hf3i, hf3m⟩ := hall_step1_pass hL hmax hb6 N3' ((F13 L c3 a₃).erase c23) (fun u hu => hdeg5N a₃ ha3H u (mem_of_mem_erase hu)) (by omega) (Or.inl (by omega))
     refine hrun_P3 c12 c23 f₃ hne h12a h12b h23a h23b hf3i hf3m (fun _ => ⟨hw1, hw2, hw3.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)), ?_⟩) (fun h => by change W.card = 3 at h; omega)
     rcases hwm with a | b | c; exact Or.inl a; exact Or.inr (Or.inl b); exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))))
   · obtain ⟨c12, hc12⟩ := card_pos.mp (by rw [card_sdiff]; have : (U3 L c3 a₂ ∩ W).card = 3 := hA2_3; omega : 0 < (W \ U3 L c3 a₂).card); rw [mem_sdiff] at hc12
     have h12a : c12 ∉ U3 L c3 a₁ := fun h => notMem_empty c12 (hA1e ▸ mem_inter.mpr ⟨h, hc12.1⟩)
     have hWsub2 : W ⊆ insert c12 (U3 L c3 a₂) := by
       have hsub : W.erase c12 ⊆ U3 L c3 a₂ ∩ W := (eq_of_subset_of_card_le (fun x hx => mem_erase.mpr ⟨fun h => by have hx1 := (mem_inter.mp hx).1; rw [h] at hx1; exact hc12.2 hx1, (mem_inter.mp hx).2⟩) (by rw [card_erase_of_mem hc12.1, hw4, hA2_3])).symm.subset
       intro x hx; by_cases h : x = c12; exact h ▸ mem_insert_self _ _; exact mem_insert_of_mem (mem_inter.mp (hsub (mem_erase.mpr ⟨h, hx⟩))).1
     obtain ⟨c23, h23a, h23b⟩ := hpick2 (insert c12 (U3 L c3 a₂)) (U3 L c3 a₃) ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans (by omega)); rw [mem_insert, not_or] at h23a
     have hb0 := blockers_0prev_le hL hmax hb6 (T := N3') (card_pos.mp (by omega)) (fun u hu => hdeg5N a₃ ha3H u (mem_of_mem_erase hu))
     have hK_le3 : ((univ : Finset (Fin 13)).filter (fun γ => ∀ u ∈ N3', γ ∈ U3 L c3 u)).card ≤ 3 := by have := hb0.2.1; have := hb0.2.2.1; omega
     obtain ⟨wh, hwh⟩ := card_pos.mp (by rw [card_sdiff]; have := (card_le_card (inter_subset_left (s₁ := univ.filter (fun γ => ∀ u ∈ N3', γ ∈ U3 L c3 u)) (s₂ := W))).trans hK_le3; omega : 0 < (W \ (univ.filter (fun γ => ∀ u ∈ N3', γ ∈ U3 L c3 u))).card)
     rw [mem_sdiff, mem_filter] at hwh
     have hnot_all : ¬ ∀ u ∈ N3', wh ∈ U3 L c3 u := fun h => hwh.2 ⟨mem_univ wh, h⟩
     push Not at hnot_all; obtain ⟨x0, hx0N, hwh_nx0⟩ := hnot_all
     have hwh_n3 : wh ∉ U3 L c3 a₃ := fun h => notMem_empty wh (hA3e ▸ mem_inter.mpr ⟨h, hwh.1⟩)
     have hwh_n23 : wh ≠ c23 := fun h => by have := hWsub2 hwh.1; rw [mem_insert] at this; rcases this with rfl | h2 <;> [exact h23a.1 h.symm; exact h23a.2 (h ▸ h2)]
     have hF3m : wh ∈ (F13 L c3 a₃).erase c23 := mem_erase.mpr ⟨hwh_n23, mem_sdiff.mpr ⟨mem_univ _, hwh_n3⟩⟩
     have hF3er : 8 ≤ (((F13 L c3 a₃).erase c23).erase wh).card := by rw [card_erase_of_mem hF3m, card_erase_of_mem (mem_F13.mpr h23b), card_F13_eq hb6.1]; omega
     obtain ⟨f₃', hf3'i, hf3'm⟩ := hall_step1_pass hL hmax hb6 (N3'.erase x0) (((F13 L c3 a₃).erase c23).erase wh)
       (fun u hu => hdeg5N a₃ ha3H u (mem_of_mem_erase (mem_of_mem_erase hu))) (by rw [card_erase_of_mem hx0N]; omega) (Or.inl hF3er)
     let f₃ : Fin 13 → Fin 13 := fun u => if u = x0 then wh else f₃' u
     have hf3i : Set.InjOn f₃ (N3' : Set (Fin 13)) :=
       (injOn_insert_ite hf3'i fun u hu heq => (mem_erase.mp (hf3'm u hu).1).1 heq.symm).mono fun u hu => by
         by_cases h : u = x0; exact mem_coe.mpr (h ▸ mem_insert_self _ _); exact mem_coe.mpr (mem_insert_of_mem (mem_erase.mpr ⟨h, mem_coe.mp hu⟩))
     have hf3m : ∀ u ∈ N3', f₃ u ∈ (F13 L c3 a₃).erase c23 ∧ f₃ u ∉ U3 L c3 u := fun u hu => by
       dsimp only [f₃]; by_cases h : u = x0; rw [if_pos h, h]; exact ⟨hF3m, hwh_nx0⟩
       rw [if_neg h]; have hm := hf3'm u (mem_erase.mpr ⟨h, hu⟩); exact ⟨mem_of_mem_erase hm.1, hm.2⟩
     have hw2_4 : 2 ≤ ((U3 L c3 a₂ ∪ {c12, c23}) ∩ W).card := by rw [inter_eq_right.mpr fun x hx => by have := hWsub2 hx; rw [mem_insert] at this; rcases this with rfl | h2; simp; simp [h2], hw4]; norm_num
     exact hrun_P3 c12 c23 f₃ (Ne.symm h23a.1) h12a hc12.2 h23a.2 h23b hf3i hf3m (fun _ =>
       ⟨card_pos.mpr ⟨c12, mem_inter.mpr ⟨mem_insert_self _ _, hc12.1⟩⟩, by change 1 ≤ ((U3 L c3 a₂ ∪ {c12, c23}) ∩ W).card; omega,
        card_pos.mpr ⟨wh, mem_inter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨x0, hx0N, by simp [f₃]⟩), hwh.1⟩⟩, Or.inr (Or.inl hw2_4)⟩) (fun h => by change W.card = 3 at h; omega)
 · have hP3_3 : ∃ c12 c23 : Fin 13, c12 ≠ c23 ∧ c12 ∉ U3 L c3 a₁ ∧ c12 ∉ U3 L c3 a₂ ∧ c23 ∉ U3 L c3 a₂ ∧ c23 ∉ U3 L c3 a₃ ∧
       (W.card = 3 → 1 ≤ ((insert c12 (U3 L c3 a₁)) ∩ W).card ∨ 1 ≤ ((U3 L c3 a₂ ∪ {c12, c23}) ∩ W).card ∨ 1 ≤ ((insert c23 (U3 L c3 a₃)) ∩ W).card) := by
     by_cases hhit : (U3 L c3 a₁ ∩ W).Nonempty ∨ (U3 L c3 a₂ ∩ W).Nonempty ∨ (U3 L c3 a₃ ∩ W).Nonempty ∨ W.card < 3
     · obtain ⟨c12, h12a, h12b⟩ := hpick2 (U3 L c3 a₁) (U3 L c3 a₂) (by omega)
       obtain ⟨c23, h23a, h23b⟩ := hpick2 (insert c12 (U3 L c3 a₂)) (U3 L c3 a₃) ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans (by omega)); rw [mem_insert, not_or] at h23a
       refine ⟨c12, c23, (Ne.symm h23a.1), h12a, h12b, h23a.2, h23b, fun hw3 => ?_⟩
       rcases hhit with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩ | hlt
       · rw [mem_inter] at hw; exact Or.inl (card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_insert_of_mem hw.1, hw.2⟩⟩)
       · rw [mem_inter] at hw; exact Or.inr (Or.inl (card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_union_left _ hw.1, hw.2⟩⟩))
       · rw [mem_inter] at hw; exact Or.inr (Or.inr (card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_insert_of_mem hw.1, hw.2⟩⟩))
       · omega
     · push Not at hhit; obtain ⟨c12, hc12W⟩ := card_pos.mp (by omega : 0 < W.card)
       obtain ⟨c23, h23a, h23b⟩ := hpick2 (insert c12 (U3 L c3 a₂)) (U3 L c3 a₃) ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans (by omega)); rw [mem_insert, not_or] at h23a
       exact ⟨c12, c23, (Ne.symm h23a.1), fun h => notMem_empty c12 (hhit.1 ▸ mem_inter.mpr ⟨h, hc12W⟩), fun h => notMem_empty c12 (hhit.2.1 ▸ mem_inter.mpr ⟨h, hc12W⟩), h23a.2, h23b,
         fun _ => Or.inl (card_pos.mpr ⟨c12, mem_inter.mpr ⟨mem_insert_self _ _, hc12W⟩⟩)⟩
   obtain ⟨c12, c23, hne, h12a, h12b, h23a, h23b, hW3⟩ := hP3_3
   have hF3c : 9 ≤ ((F13 L c3 a₃).erase c23).card := by rw [card_erase_of_mem (mem_F13.mpr h23b), card_F13_eq hb6.1]; omega
   obtain ⟨f₃, hf3i, hf3m⟩ := hall_step1_pass hL hmax hb6 N3' ((F13 L c3 a₃).erase c23) (fun u hu => hdeg5N a₃ ha3H u (mem_of_mem_erase hu)) (by omega) (Or.inl (by omega))
   refine hrun_P3 c12 c23 f₃ hne h12a h12b h23a h23b hf3i hf3m (fun h => (hw4 h).elim) (fun hw3 => ?_)
   rcases hW3 hw3 with a | b | c; exact Or.inl a; exact Or.inr (Or.inl b); exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))))
private lemma case_H9_3_a1_ein3_color {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
   (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
   {a₁ a₂ a₃ z₁ : Fin 13} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
   (hG'_hit : ∀ e ∈ S'.filter (fun b => b.card = 2), a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e)
   {c3 : Block → Fin 13} (hb6 : IsBounded6 L c3)
   (hGin_sub : ∀ e ∈ (S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2),
     e = {a₁, a₂} ∨ e = {a₁, a₃} ∨ e = {a₂, a₃})
   (hU1_2 : (U3 L c3 a₁).card ≤ 2) (hU2_3 : (U3 L c3 a₂).card ≤ 3) (hU3_3 : (U3 L c3 a₃).card ≤ 3)
   (hW_le4 : (U3 L c3 z₁).card ≤ 4) :
   let G' := S'.filter (fun b => b.card = 2)
   let U : Block := univ \ ({a₁, a₂, a₃} : Block)
   let N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
   let N1' := (N a₁).erase z₁
   let N2' := (N a₂).erase z₁
   let N3' := (N a₃).erase z₁
   (∀ u ∈ N1', deg (L3 L) u ≤ 5) → (∀ u ∈ N2', deg (L3 L) u ≤ 5) → (∀ u ∈ N3', deg (L3 L) u ≤ 5) →
   N1'.card ≤ 5 → N2'.card = 3 → N3'.card = 3 →
   (N2' ∩ N3').card = 1 → (N1' ∩ N2').card = 2 → (N1' ∩ N3').card = 2 →
   Disjoint (N1' ∩ N2') (N1' ∩ N3') → False := by
 intro G' U N N1' N2' N3' hdeg1 hdeg2 hdeg3 hN1'5 hN2'c hN3'c hN23'_1 hN12'_2 hN13'_2 hdisj1
 set W := U3 L c3 z₁
 set G_in := G'.filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)
 obtain ⟨c12, c13, c23, hc123a, hc123b, hc123c, h12a, h12b, h13a, h13b, h23a, h23b, hK3_W4, hK3_W3⟩ :=
   pick_K3_W_any (U3 L c3 a₁) (U3 L c3 a₂) (U3 L c3 a₃) W true (by omega) hU2_3 hU3_3 (fun _ => hU1_2)
 have hcIn_all := mk_cIn_of_three ha12 ha13 ha23 hGin_sub hc123a hc123b hc123c ⟨h12a, h12b⟩ ⟨h13a, h13b⟩ ⟨h23a, h23b⟩
 let cIn : Block → Fin 13 := fun e => if e = {a₁, a₂} then c12 else if e = {a₁, a₃} then c13 else c23
 let F1 : Finset (Fin 13) := ((F13 L c3 a₁).erase c12).erase c13
 let F2 : Finset (Fin 13) := ((F13 L c3 a₂).erase c12).erase c23
 let F3 : Finset (Fin 13) := ((F13 L c3 a₃).erase c13).erase c23
 have hF1c : 9 ≤ F1.card := by dsimp only [F1]; rw [card_erase_of_mem (mem_erase.mpr ⟨hc123a.symm, mem_F13.mpr h13a⟩), card_erase_of_mem (mem_F13.mpr h12a), card_F13_eq hb6.1]; have := card_U3_eq hb6.1 a₁; omega
 have hF2c : 8 ≤ F2.card := by dsimp only [F2]; rw [card_erase_of_mem (mem_erase.mpr ⟨hc123b.symm, mem_F13.mpr h23a⟩), card_erase_of_mem (mem_F13.mpr h12b), card_F13_eq hb6.1]; have := card_U3_eq hb6.1 a₂; omega
 have hF3c : 8 ≤ F3.card := by dsimp only [F3]; rw [card_erase_of_mem (mem_erase.mpr ⟨hc123c.symm, mem_F13.mpr h23b⟩), card_erase_of_mem (mem_F13.mpr h13b), card_F13_eq hb6.1]; have := card_U3_eq hb6.1 a₃; omega
 obtain ⟨f₂, hf2i, hf2m⟩ := hall_step1_pass hL hmax hb6 N2' F2 hdeg2 (by omega) (Or.inl hF2c)
 obtain ⟨f₃, hf3i, hf3m⟩ := hall_step2_pass hL hmax hb6 N3' N2' F3 f₂ hf2i hdeg3
   (Or.inr (Or.inr ⟨hF3c, by omega, by rw [inter_comm]; omega, (card_le_card (filter_subset _ _)).trans (by rw [inter_comm]; omega)⟩))
 have hf2_3 : ∀ u ∈ N2' ∩ N3', f₂ u ≠ f₃ u := fun u hu => by rw [mem_inter] at hu; have h := (hf3m u hu.2).2; rw [if_pos hu.1, mem_insert, not_or] at h; exact (Ne.symm h.1)
 let Blk1 := fun u => U3 L c3 u ∪ (if u ∈ N2' then {f₂ u} else ∅) ∪ (if u ∈ N3' then {f₃ u} else ∅)
 obtain ⟨f₁, hf1i, hf1m⟩ := hall_color_star N1' F1 Blk1 (by
   intro T hTN hTne
   have hT5 : T.card ≤ 5 := (card_le_card hTN).trans hN1'5
   have hbl := blockers_2prev_linear hL hmax hb6 hf2i hf3i hf2_3 hTne F1 (fun u hu => by
     have hnb : u ∉ N2' ∩ N3' := fun hm => by rw [mem_inter] at hm; exact disjoint_left.mp hdisj1 (mem_inter.mpr ⟨hTN hu, hm.1⟩) (mem_inter.mpr ⟨hTN hu, hm.2⟩)
     rw [if_neg hnb]; exact hdeg1 u (hTN hu))
   have hsum4 : (T ∩ N2').card + (T ∩ N3').card ≤ 4 := (Nat.add_le_add (card_le_card (inter_subset_inter hTN Subset.rfl)) (card_le_card (inter_subset_inter hTN Subset.rfl))).trans (by omega)
   have h1 := hbl.1; have h2 := hbl.2.2.1; have h4 := hbl.2.2.2.2.1; have h5 := hbl.2.2.2.2.2.1; dsimp only [Blk1] at h1 h2 h4 h5 ⊢
   by_cases ht5 : T.card = 5; · have := h5 ht5; omega
   · by_cases ht4 : T.card = 4; · have := h4 ht4; omega
     · omega)
 set B1 := U3 L c3 a₁ ∪ {c12, c13} ∪ N1'.image f₁
 set B2 := U3 L c3 a₂ ∪ {c12, c23} ∪ N2'.image f₂
 set B3 := U3 L c3 a₃ ∪ {c13, c23} ∪ N3'.image f₃
 have hB1c : B1.card ≤ 9 := ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU1_2 (card_pair_le2 _ _))) (card_image_le.trans hN1'5))).trans (by omega)
 have hB2c : B2.card ≤ 8 := ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU2_3 (card_pair_le2 _ _))) (card_image_le.trans hN2'c.le))).trans (by omega)
 have hB3c : B3.card ≤ 8 := ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hU3_3 (card_pair_le2 _ _))) (card_image_le.trans hN3'c.le))).trans (by omega)
 obtain ⟨g1, g2, g3, hg12, hg13, hg23, hg1, hg2, hg3⟩ := color_z_from_hits B1 B2 B3 W hW_le4 hB1c hB2c hB3c
   (fun hw4 => by
     have h := hK3_W4 hw4
     refine ⟨h.1.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)), h.2.1.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)), h.2.2.1.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)), ?_⟩
     rcases h.2.2.2 with ⟨hf, _⟩ | b | c; · simp at hf
     · exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))))
     · exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)))))
   (fun hw3 => by rcases hK3_W3 hw3 with b | c; exact Or.inr (Or.inl (b.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)))); exact Or.inr (Or.inr (c.trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl)))))
 rw [mem_sdiff, mem_sdiff] at hg1 hg2 hg3
 refine contradict_of_3stars_z hL hS'L hnot (z := z₁) ha12 ha13 ha23 hG'_hit hb6.1 (cIn := cIn) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (g₁ := g1) (g₂ := g2) (g₃ := g3)
   hcIn_all.1 hcIn_all.2.1 hf1i hf2i hf3i
   (by intro u hu; have hm := hf1m u hu; dsimp only [F1] at hm; rw [mem_erase, mem_erase, mem_F13] at hm
       refine ⟨hm.1.2.2, fun hU => hm.2 (mem_union_left _ (mem_union_left _ hU)), fun e he h1e => ?_⟩
       change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; rw [show cIn e = c12 from h]; exact hm.1.2.1; rw [show cIn e = c13 from h]; exact hm.1.1; exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h'])
   (by intro u hu; have hm := hf2m u hu; dsimp only [F2] at hm; rw [mem_erase, mem_erase, mem_F13] at hm
       refine ⟨hm.1.2.2, hm.2, fun e he h2e => ?_⟩
       change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; rw [show cIn e = c12 from h]; exact hm.1.2.1; exfalso; rw [mem_insert, mem_singleton] at h2e; rcases h2e with h' | h' <;> [exact ha12 h'.symm; exact ha23 h']; rw [show cIn e = c23 from h]; exact hm.1.1)
   (by intro u hu; have hm := hf3m u hu; dsimp only [F3] at hm; rw [mem_erase, mem_erase, mem_F13] at hm
       refine ⟨hm.1.2.2, fun hU => hm.2 (by split_ifs; exact mem_insert_of_mem hU; exact hU), fun e he h3e => ?_⟩
       change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; rw [show cIn e = c13 from h]; exact hm.1.2.1; rw [show cIn e = c23 from h]; exact hm.1.1)
   (by intro u hu; rw [mem_inter] at hu; intro heq; exact (hf1m u hu.1).2 (mem_union_left _ (mem_union_right _ (by rw [if_pos hu.2, mem_singleton]; exact heq))))
   (by intro u hu; rw [mem_inter] at hu; intro heq; exact (hf1m u hu.1).2 (mem_union_right _ (by rw [if_pos hu.2, mem_singleton]; exact heq)))
   hf2_3 hg12 hg13 hg23
   (by refine ⟨fun h => hg1.2 (mem_union_left _ (mem_union_left _ h)), hg1.1.2, fun e he h1e => ?_, fun u hu heq => hg1.2 (mem_union_right _ (mem_image.mpr ⟨u, hu, heq.symm⟩))⟩
       change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩; rw [show cIn e = c12 from h]; exact fun h' => hg1.2 (mem_union_left _ (mem_union_right _ (h' ▸ mem_insert_self _ _))); rw [show cIn e = c13 from h]; exact fun h' => hg1.2 (mem_union_left _ (mem_union_right _ (h' ▸ mem_insert_of_mem (mem_singleton_self _)))); exfalso; rw [mem_insert, mem_singleton] at h1e; rcases h1e with h' | h' <;> [exact ha12 h'; exact ha13 h'])
   (by refine ⟨fun h => hg2.2 (mem_union_left _ (mem_union_left _ h)), hg2.1.2, fun e he h2e => ?_, fun u hu heq => hg2.2 (mem_union_right _ (mem_image.mpr ⟨u, hu, heq.symm⟩))⟩
       change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; rw [show cIn e = c12 from h]; exact fun h' => hg2.2 (mem_union_left _ (mem_union_right _ (h' ▸ mem_insert_self _ _))); exfalso; rw [mem_insert, mem_singleton] at h2e; rcases h2e with h' | h' <;> [exact ha12 h'.symm; exact ha23 h']; rw [show cIn e = c23 from h]; exact fun h' => hg2.2 (mem_union_left _ (mem_union_right _ (h' ▸ mem_insert_of_mem (mem_singleton_self _)))))
   (by refine ⟨fun h => hg3.2 (mem_union_left _ (mem_union_left _ h)), hg3.1.2, fun e he h3e => ?_, fun u hu heq => hg3.2 (mem_union_right _ (mem_image.mpr ⟨u, hu, heq.symm⟩))⟩
       change e ∈ G_in at he; rcases hcIn_all.2.2 e he with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩; exfalso; rw [mem_insert, mem_singleton] at h3e; rcases h3e with h' | h' <;> [exact ha13 h'.symm; exact ha23 h'.symm]; rw [show cIn e = c13 from h]; exact fun h' => hg3.2 (mem_union_left _ (mem_union_right _ (h' ▸ mem_insert_self _ _))); rw [show cIn e = c23 from h]; exact fun h' => hg3.2 (mem_union_left _ (mem_union_right _ (h' ▸ mem_insert_of_mem (mem_singleton_self _)))))
private lemma case_H9_3_a1_ein3 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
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
   (hZ1 : ((univ \ ({a₁, a₂, a₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 1)
   (hGin3 : ((S'.filter (fun b => b.card = 2)).filter (fun e => (e ∩ ({a₁, a₂, a₃} : Block)).card = 2)).card = 3) (hd1_or : deg (S'.filter (fun b => b.card = 2)) a₁ = 7 ∨ deg (S'.filter (fun b => b.card = 2)) a₁ = 8) (hd2_6 : deg (S'.filter (fun b => b.card = 2)) a₂ = 6) (hd3_6 : deg (S'.filter (fun b => b.card = 2)) a₃ = 6) : False := by
 obtain ⟨hGin_sub, hGin_le3, hE2_le18, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge ha12 ha13 ha23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {a₁, a₂, a₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 set Z := U.filter (fun u => deg G' u = 3)
 have ha1H : a₁ ∈ H9 := by simp [H9]
 have ha2H : a₂ ∈ H9 := by simp [H9]
 have ha3H : a₃ ∈ H9 := by simp [H9]
 have hd1 := hH9_deg a₁ (hH9_eq.symm ▸ ha1H)
 have hd2 := hH9_deg a₂ (hH9_eq.symm ▸ ha2H)
 have hd3 := hH9_deg a₃ (hH9_eq.symm ▸ ha3H)
 have hZ_sub_odd : Z ⊆ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1) := fun z hz => mem_filter.mpr ⟨mem_univ z, by rw [(mem_filter.mp hz).2]⟩
 have hG'le17 : G'.card ≤ 17 := by have := (card_le_card hZ_sub_odd).trans hodd_le; omega
 obtain ⟨z₁, hz1_eq⟩ := card_eq_one.mp hZ1
 have hz1Z : z₁ ∈ Z := hz1_eq.symm ▸ mem_singleton_self z₁
 obtain ⟨c3, hb6⟩ := bounded6_coloring_L3 hL hmax hL3 (by omega : 8 ≤ (E2 L).card)
 have hpick2 : ∀ (A B : Finset (Fin 13)), A.card + B.card ≤ 12 → ∃ γ, γ ∉ A ∧ γ ∉ B := fun A B hAB => by
   obtain ⟨γ, hγ⟩ := card_pos.mp (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; have := (card_union_le A B).trans hAB; omega : 0 < (univ \ (A ∪ B)).card)
   rw [mem_sdiff, mem_union, not_or] at hγ; exact ⟨γ, hγ.2.1, hγ.2.2⟩
 have hdeg5N : ∀ h ∈ H9, ∀ u ∈ N h, deg (L3 L) u ≤ 5 := fun h _ u hu => by
   have hpos : 1 ≤ deg G' u := card_pos.mpr ⟨{h, u}, mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_of_mem (mem_singleton_self u)⟩⟩
   have := hdeg_bal u; omega
 have hW_le4 : (U3 L c3 z₁).card ≤ 4 := by rw [card_U3_eq hb6.1]; have := hdeg_bal z₁; have := (mem_filter.mp hz1Z).2; omega
 set W := U3 L c3 z₁
 have hU_pt : ∀ u ∈ U, deg G' u = (if u ∈ N a₁ then 1 else 0) + (if u ∈ N a₂ then 1 else 0) + (if u ∈ N a₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
 have hdin : deg G_in a₁ = 2 ∧ deg G_in a₂ = 2 ∧ deg G_in a₃ = 2 := by
   have hle2 : ∀ a ∈ H9, deg G_in a ≤ 2 := fun a ha => by
     have hsub : inc G_in a ⊆ (H9.erase a).image (fun q => ({a, q} : Block)) := fun e he => by
       rw [inc, mem_filter] at he; obtain ⟨q, hqa, rfl⟩ := pair_eq_of_mem_card2 (mem_filter.mp (mem_filter.mp he.1).1).2 he.2
       have heH : ({a, q} : Block) ⊆ H9 := (eq_of_subset_of_card_le (inter_subset_left (s₁ := {a, q}) (s₂ := H9)) (by rw [(mem_filter.mp he.1).2, card_pair hqa.symm])).symm ▸ inter_subset_right
       exact mem_image.mpr ⟨q, mem_erase.mpr ⟨hqa, heH (mem_insert_of_mem (mem_singleton_self q))⟩, rfl⟩
     have hc3 : H9.card = 3 := by rw [card_insert_of_notMem, card_pair ha23]; simp [ha12, ha13]
     exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem ha, hc3]))
   have := hle2 a₁ ha1H; have := hle2 a₂ ha2H; have := hle2 a₃ ha3H; omega
 have hN1c : (N a₁).card = deg G' a₁ - 2 := by have := hN_card a₁ ha1H; omega
 have hN2c : (N a₂).card = 4 := by have := hN_card a₂ ha2H; omega
 have hN3c : (N a₃).card = 4 := by have := hN_card a₃ ha3H; omega
 have hz1N1 : z₁ ∈ N a₁ := (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1Z)).1).1
 have hz1N2 : z₁ ∈ N a₂ := (mem_inter.mp (mem_inter.mp (hZ_eq ▸ hz1Z)).1).2
 have hz1N3 : z₁ ∈ N a₃ := (mem_inter.mp (hZ_eq ▸ hz1Z)).2
 set N1' := (N a₁).erase z₁; set N2' := (N a₂).erase z₁; set N3' := (N a₃).erase z₁
 have hN1'c : N1'.card = deg G' a₁ - 3 := by rw [card_erase_of_mem hz1N1, hN1c]; omega
 have hN2'c : N2'.card = 3 := by rw [card_erase_of_mem hz1N2, hN2c]
 have hN3'c : N3'.card = 3 := by rw [card_erase_of_mem hz1N3, hN3c]
 have hD2 := h9_3_D_empty_perm a₂ a₁ a₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₂ ha2H (by omega) u hu)
 have hD3 := h9_3_D_empty_perm a₃ a₁ a₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt u hu; omega) (fun u hu => hno_deg1 a₃ ha3H (by omega) u hu)
 have hvenn := three_set_venn (N a₁) (N a₂) (N a₃); rw [← hZ_eq, hZ1] at hvenn
 have hD1_eq : (N a₁ \ (N a₂ ∪ N a₃)).card = deg G' a₁ - 7 := by
   have hD1_1 : ∀ u ∈ N a₁ \ (N a₂ ∪ N a₃), deg G' u = 1 := fun u hu => by
     rw [mem_sdiff, mem_union, not_or] at hu; have hd := hU_pt u (mem_filter.mp hu.1).1
     rw [if_pos hu.1, if_neg hu.2.1, if_neg hu.2.2] at hd; exact hd
   rcases hd1_or with hd7 | hd8
   · have := h9_3_D_empty_perm a₁ a₂ a₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt (fun u hu => hno_deg1 a₁ ha1H (by omega) u hu); omega
   · have hG17 : G'.card = 17 := by omega
     have hdisj : Disjoint Z (N a₁ \ (N a₂ ∪ N a₃)) := by rw [disjoint_left]; intro u h1 h2; have := (mem_filter.mp h1).2; have := hD1_1 u h2; omega
     have := (card_le_card (union_subset hZ_sub_odd fun u hu => mem_filter.mpr ⟨mem_univ u, by rw [hD1_1 u hu]⟩)).trans hodd_le
     rw [card_union_of_disjoint hdisj, hZ1] at this; omega
 have hN23'_1 : (N2' ∩ N3').card = 1 := by
   have heq : N2' ∩ N3' = (N a₂ ∩ N a₃) \ N a₁ := by ext u; simp only [N2', N3', mem_inter, mem_erase, mem_sdiff]; exact ⟨fun ⟨⟨huz, h2⟩, ⟨_, h3⟩⟩ => ⟨⟨h2, h3⟩, fun h1 => huz (mem_singleton.mp (hz1_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, h2⟩, h3⟩))⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨fun h => h1 (h ▸ hz1N1), h2⟩, ⟨fun h => h1 (h ▸ hz1N1), h3⟩⟩⟩
   rw [heq]; omega
 have hN12'_2 : (N1' ∩ N2').card = 2 := by
   have heq : N1' ∩ N2' = (N a₁ ∩ N a₂) \ N a₃ := by ext u; simp only [N1', N2', mem_inter, mem_erase, mem_sdiff]; exact ⟨fun ⟨⟨huz, h1⟩, ⟨_, h2⟩⟩ => ⟨⟨h1, h2⟩, fun h3 => huz (mem_singleton.mp (hz1_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, h2⟩, h3⟩))⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨fun h => h3 (h ▸ hz1N3), h1⟩, ⟨fun h => h3 (h ▸ hz1N3), h2⟩⟩⟩
   rw [heq]; omega
 have hN13'_2 : (N1' ∩ N3').card = 2 := by
   have heq : N1' ∩ N3' = (N a₁ ∩ N a₃) \ N a₂ := by ext u; simp only [N1', N3', mem_inter, mem_erase, mem_sdiff]; exact ⟨fun ⟨⟨huz, h1⟩, ⟨_, h3⟩⟩ => ⟨⟨h1, h3⟩, fun h2 => huz (mem_singleton.mp (hz1_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, h2⟩, h3⟩))⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨fun h => h2 (h ▸ hz1N2), h1⟩, ⟨fun h => h2 (h ▸ hz1N2), h3⟩⟩⟩
   rw [heq]; omega
 have hdisj1 : Disjoint (N1' ∩ N2') (N1' ∩ N3') := by
   rw [disjoint_left]; intro u h1 h2; rw [mem_inter, mem_erase] at h1 h2
   exact h1.1.1 (mem_singleton.mp (hz1_eq ▸ hZ_eq.symm ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1.1.2, (mem_erase.mp h1.2).2⟩, (mem_erase.mp h2.2).2⟩))
 have hU1_2 : (U3 L c3 a₁).card ≤ 2 := by rw [card_U3_eq hb6.1]; have := hdeg_bal a₁; omega
 have hU2_3 : (U3 L c3 a₂).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg a₂ (hH9_eq.symm ▸ ha2H)).2
 have hU3_3 : (U3 L c3 a₃).card ≤ 3 := (card_U3_eq hb6.1 _).le.trans (hH9_deg a₃ (hH9_eq.symm ▸ ha3H)).2
 exact case_H9_3_a1_ein3_color hL hmax hS'L hnot ha12 ha13 ha23 hG'_hit hb6 hGin_sub hU1_2 hU2_3 hU3_3 hW_le4
   (fun u hu => hdeg5N a₁ ha1H u (mem_of_mem_erase hu)) (fun u hu => hdeg5N a₂ ha2H u (mem_of_mem_erase hu))
   (fun u hu => hdeg5N a₃ ha3H u (mem_of_mem_erase hu)) (by change N1'.card ≤ 5; change deg G' a₁ = 7 ∨ deg G' a₁ = 8 at hd1_or; omega) hN2'c hN3'c hN23'_1 hN12'_2 hN13'_2 hdisj1
lemma case_H9_3_a_eq_1 {L S' : Space} (hL : IsLinSpace L) (hmax : ∀ b ∈ L, b.card ≤ 5)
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
   (hZ1 : ((univ \ ({h₁, h₂, h₃} : Block)).filter (fun u => deg (S'.filter (fun b => b.card = 2)) u = 3)).card = 1) : False := by
 obtain ⟨hGin_sub, hGin_le3, hE2_le18, hG'_le_E2, hodd_le, hsumG, hsum_in, hN_card, hdegU_le3, hZ_eq0, hno_deg1⟩ :=
   h9_3_common hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3
 set G' := S'.filter (fun b => b.card = 2)
 set H9 : Block := {h₁, h₂, h₃}
 set U : Block := univ \ H9
 set G_in := G'.filter (fun e => (e ∩ H9).card = 2)
 set N := fun h => U.filter (fun u => ({h, u} : Block) ∈ G')
 set Z := U.filter (fun u => deg G' u = 3)
 have h1H : h₁ ∈ H9 := by simp [H9]
 have h2H : h₂ ∈ H9 := by simp [H9]
 have h3H : h₃ ∈ H9 := by simp [H9]
 have hd1 := hH9_deg h₁ (hH9_eq.symm ▸ h1H)
 have hd2 := hH9_deg h₂ (hH9_eq.symm ▸ h2H)
 have hd3 := hH9_deg h₃ (hH9_eq.symm ▸ h3H)
 have hZ_sub_odd : Z ⊆ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1) := fun z hz => mem_filter.mpr ⟨mem_univ z, by rw [(mem_filter.mp hz).2]⟩
 have hG'le17 : G'.card ≤ 17 := by have := (card_le_card hZ_sub_odd).trans hodd_le; omega
 have hperm_hit : ∀ (a₁ a₂ a₃ : Fin 13), ({a₁, a₂, a₃} : Block) = H9 → ∀ e ∈ G', a₁ ∈ e ∨ a₂ ∈ e ∨ a₃ ∈ e := fun a₁ a₂ a₃ haH e he => by
   rcases hG'_hit e he with h | h | h
   · have hm : h₁ ∈ ({a₁, a₂, a₃} : Block) := haH.symm ▸ h1H; simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
   · have hm : h₂ ∈ ({a₁, a₂, a₃} : Block) := haH.symm ▸ h2H; simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
   · have hm : h₃ ∈ ({a₁, a₂, a₃} : Block) := haH.symm ▸ h3H; simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
 have hnot_666 : deg G' h₁ = 6 → deg G' h₂ = 6 → deg G' h₃ = 6 → False := fun h61 h62 h63 => by
   have hU_pt0 : ∀ u ∈ U, deg G' u = (if u ∈ N h₁ then 1 else 0) + (if u ∈ N h₂ then 1 else 0) + (if u ∈ N h₃ then 1 else 0) := fun u hu => (hdegU_le3 u hu).2
   have hD1 := h9_3_D_empty_perm h₁ h₂ h₃ (fun _ hu => (mem_filter.mp hu).1) hU_pt0 (fun u hu => hno_deg1 h₁ h1H (by omega) u hu)
   have hD2 := h9_3_D_empty_perm h₂ h₁ h₃ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt0 u hu; omega) (fun u hu => hno_deg1 h₂ h2H (by omega) u hu)
   have hD3 := h9_3_D_empty_perm h₃ h₁ h₂ (fun _ hu => (mem_filter.mp hu).1) (fun u hu => by have := hU_pt0 u hu; omega) (fun u hu => hno_deg1 h₃ h3H (by omega) u hu)
   have hvenn := three_set_venn (N h₁) (N h₂) (N h₃); rw [← hZ_eq0] at hvenn
   have := hN_card h₁ h1H; have := hN_card h₂ h2H; have := hN_card h₃ h3H; omega
 have hGin_ge2 : 2 ≤ G_in.card := by by_contra hlt; exact hnot_666 (by omega) (by omega) (by omega)
 rcases (by omega : G_in.card = 2 ∨ G_in.card = 3) with hGin2 | hGin3
 · have hG'17 : G'.card = 17 := by by_contra hne; exact hnot_666 (by omega) (by omega) (by omega)
   have hdisp2 : ∀ (x y z : Fin 13), x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Block) = H9 → G_in = {{x, y}, {y, z}} → False := fun x y z hxy hxz hyz hH hG => by
     have h6_or : deg G' x = 6 ∨ deg G' z = 6 := by
       have hdx := (hH9_deg x (hH9_eq.symm ▸ (hH ▸ by simp))).1
       have hdy := (hH9_deg y (hH9_eq.symm ▸ (hH ▸ by simp))).1
       have hdz := (hH9_deg z (hH9_eq.symm ▸ (hH ▸ by simp))).1
       have h1 : ∑ v ∈ H9, deg G' v = deg G' x + deg G' y + deg G' z := by rw [← hH, sum_insert (by simp [hxy, hxz]), sum_pair hyz]; omega
       have h2 : ∑ v ∈ H9, deg G' v = deg G' h₁ + deg G' h₂ + deg G' h₃ := by rw [sum_insert (by simp [h12, h13]), sum_pair h23]; omega
       omega
     rcases h6_or with hx6 | hz6
     · exact case_H9_3_a1_ein2 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge hxy hxz hyz (hH9_eq.trans hH.symm) (hperm_hit x y z hH) hall3 (by rw [hH]; exact hZ1) (by rw [hH]; exact hG) hG'17 hx6
     · have hH' : ({z, y, x} : Block) = H9 := by rw [← hH, tperm321]
       exact case_H9_3_a1_ein2 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge hyz.symm hxz.symm hxy.symm (hH9_eq.trans hH'.symm) (hperm_hit z y x hH') hall3 (by rw [hH']; exact hZ1) (by rw [hH']; change G_in = _; rw [hG, pair_comm ({x, y} : Block), pair_comm x y, pair_comm y z]) hG'17 hz6
   obtain ⟨e1, e2, he12, hGeq⟩ := card_eq_two.mp hGin2
   have he1m : e1 ∈ G_in := hGeq.symm ▸ mem_insert_self _ _
   have he2m : e2 ∈ G_in := hGeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
   rcases hGin_sub e1 he1m with rfl | rfl | rfl <;> rcases hGin_sub e2 he2m with rfl | rfl | rfl
   · exact (he12 rfl).elim
   · exact hdisp2 h₂ h₁ h₃ h12.symm h23 h13 (tperm213 _ _ _) (by rw [hGeq, pair_comm h₁ h₂])
   · exact hdisp2 h₁ h₂ h₃ h12 h13 h23 rfl hGeq
   · exact hdisp2 h₂ h₁ h₃ h12.symm h23 h13 (tperm213 _ _ _) (by rw [hGeq, pair_comm ({h₁, h₃} : Block), pair_comm h₁ h₂])
   · exact (he12 rfl).elim
   · exact hdisp2 h₁ h₃ h₂ h13 h12 h23.symm (tperm132 _ _ _) (by rw [hGeq, pair_comm h₂ h₃])
   · exact hdisp2 h₁ h₂ h₃ h12 h13 h23 rfl (by rw [hGeq, pair_comm ({h₂, h₃} : Block)])
   · exact hdisp2 h₁ h₃ h₂ h13 h12 h23.symm (tperm132 _ _ _) (by rw [hGeq, pair_comm ({h₂, h₃} : Block), pair_comm h₂ h₃])
   · exact (he12 rfl).elim
 · have hG_or : ((deg G' h₁ = 7 ∨ deg G' h₁ = 8) ∧ deg G' h₂ = 6 ∧ deg G' h₃ = 6) ∨
       ((deg G' h₂ = 7 ∨ deg G' h₂ = 8) ∧ deg G' h₁ = 6 ∧ deg G' h₃ = 6) ∨
       ((deg G' h₃ = 7 ∨ deg G' h₃ = 8) ∧ deg G' h₁ = 6 ∧ deg G' h₂ = 6) := by
     have hG15 : 15 ≤ G'.card := by omega
     by_cases h15 : G'.card = 15; · exact (hnot_666 (by omega) (by omega) (by omega)).elim
     · by_cases h16 : G'.card = 16; · omega
       · have h17 : G'.card = 17 := by omega
         have hk : ∀ x y : Fin 13, x ∈ H9 → y ∈ H9 → x ≠ y → deg G' x % 2 = 1 → deg G' y % 2 = 1 → False := fun x y hx hy hxy hox hoy => by
           have hdisj : Disjoint Z ({x, y} : Block) := by rw [disjoint_left]; intro u hu hm; rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> exact (mem_sdiff.mp (mem_filter.mp hu).1).2 (by assumption)
           have hsubxy : ({x, y} : Block) ⊆ univ.filter (fun v : Fin 13 => deg G' v % 2 = 1) := fun v hv => by rw [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
           have := (card_le_card (union_subset hZ_sub_odd hsubxy)).trans hodd_le
           rw [card_union_of_disjoint hdisj, card_pair hxy, hZ1] at this; omega
         by_cases h1o : deg G' h₁ % 2 = 1
         · have : deg G' h₂ % 2 = 0 := by by_contra h; exact hk h₁ h₂ h1H h2H h12 h1o (by omega)
           have : deg G' h₃ % 2 = 0 := by by_contra h; exact hk h₁ h₃ h1H h3H h13 h1o (by omega)
           omega
         · by_cases h2o : deg G' h₂ % 2 = 1
           · have : deg G' h₃ % 2 = 0 := by by_contra h; exact hk h₂ h₃ h2H h3H h23 h2o (by omega)
             omega
           · omega
   rcases hG_or with ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
   · exact case_H9_3_a1_ein3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 hZ1 hGin3 h1 h2 h3
   · exact case_H9_3_a1_ein3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h12.symm h23 h13 (by rw [hH9_eq, tperm213]) (hperm_hit h₂ h₁ h₃ (tperm213 _ _ _)) hall3 (by rw [tperm213]; exact hZ1) (by rw [tperm213]; exact hGin3) h2 h1 h3
   · exact case_H9_3_a1_ein3 hL hmax hL3 hS'L hnot hmin hdeg_bal hH9_deg hedge h13.symm h23.symm h12 (by rw [hH9_eq, tperm312]) (hperm_hit h₃ h₁ h₂ (tperm312 _ _ _)) hall3 (by rw [tperm312]; exact hZ1) (by rw [tperm312]; exact hGin3) h3 h1 h2
end E19H4
end
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
 intro L hcard hinter hcov _hcore hL3 S' hS'L hmin hH9_3 hle3 hZ12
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
 rcases hZ12 with h1 | h2
 · rw [hH9_eq] at h1
   exact E19H4.case_H9_3_a_eq_1 hL hmax hL3' hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 h1
 · rw [hH9_eq] at h2
   exact E19H4.case_H9_3_a_eq_2 hL hmax hL3' hS'L hnot hmin hdeg_bal hH9_deg hedge h12 h13 h23 hH9_eq hG'_hit hall3 h2
