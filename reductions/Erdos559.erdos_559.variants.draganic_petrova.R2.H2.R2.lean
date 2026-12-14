import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2
import Mathlib

/-!
Reduction Erdos559.erdos_559.variants.draganic_petrova.R2.H2.R2 of step Erdos559.erdos_559.variants.draganic_petrova.R2.H2
Credit: @fufufuyangyang-stack
Splits the Draganić–Petrova host-graph construction (arXiv:2207.05048) into pieces that fit the size cap:
  H1: the random-host lemma that produces the embedding structure from a regular 21-partition (Case I engine)
  H2: Case II: from any such engine and Lemma 5.13, a block/pair host handling colourings where one colour fails
      the tree property on a large set while the other has it on all its large subsets
  H3: Lemma 5.13 (random matchings in a partial Steiner system), as a failure-probability bound
  H4: Case I, the tree host and the assembly at N = q^d, from any engine and any Case II host
The predicate `Q` in H2 and H4 stands for the conclusion of the target; `main` instantiates it.
-/

-- Library lemmas used by the step proofs (no definitions; all proved here).
section
open SimpleGraph
open scoped Classical
namespace OMA
section Basics
variable {V : Type*} [Fintype V] [DecidableEq V]
end Basics
section Embed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {β : Type*} [Fintype β] [DecidableEq β]
lemma card_filter_adj_le (T : SimpleGraph β) (S : Finset β) (u : β) :
  (S.filter (fun b => T.Adj u b)).card ≤ (Finset.univ.filter (fun b => T.Adj u b)).card :=
 Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
lemma peel_leaf (T : SimpleGraph β) (S : Finset β) (hT : T.IsTree)
  (hconn : (T.induce (↑S : Set β)).Connected) (hS2 : 2 ≤ S.card) :
  ∃ v ∈ S, ∃ u ∈ S, u ≠ v ∧ T.Adj u v ∧ (∀ b ∈ S, T.Adj v b → b = u) ∧
   (T.induce (↑(S.erase v) : Set β)).Connected := by
 classical
 obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
 have hnt : Nontrivial ↥(↑S : Set β) :=
  ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
 have htree : (T.induce (↑S : Set β)).IsTree := ⟨hconn, hT.isAcyclic.induce _⟩
 obtain ⟨v, hvdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
 obtain ⟨u, huadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hvdeg
 have hvS : (v : β) ∈ S := v.2
 have huS : (u : β) ∈ S := u.2
 have hadj : T.Adj (v : β) (u : β) := SimpleGraph.induce_adj.mp huadj
 have hne : (u : β) ≠ (v : β) := hadj.ne.symm
 have huniq' : ∀ b ∈ S, T.Adj (v : β) b → b = (u : β) := by
  intro b hb hba
  have h1 : (T.induce (↑S : Set β)).Adj v ⟨b, hb⟩ := by
   rw [SimpleGraph.induce_adj]
   exact hba
  exact congrArg Subtype.val (huniq ⟨b, hb⟩ h1)
 have hcomp : ((T.induce (↑S : Set β)).induce ({v}ᶜ : Set ↥(↑S : Set β))).Connected :=
  Connected.induce_compl_singleton_of_degree_eq_one hconn hvdeg
 have hiso : ((T.induce (↑S : Set β)).induce ({v}ᶜ : Set ↥(↑S : Set β))) ≃g
   (T.induce (↑(S.erase (v : β)) : Set β)) :=
  { toEquiv :=
     { toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h => x.2 (by
         rw [Set.mem_singleton_iff]; exact Subtype.ext h), x.val.2⟩⟩
       invFun := fun y => ⟨⟨y.val, (Finset.mem_erase.mp y.2).2⟩, by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
       left_inv := fun x => Subtype.ext (Subtype.ext rfl)
       right_inv := fun y => Subtype.ext rfl }
    map_rel_iff' := fun {_ _} => by
     simp only [SimpleGraph.induce_adj]
     rfl }
 exact ⟨(v : β), hvS, (u : β), huS, hne, hadj.symm, huniq', hiso.connected_iff.mp hcomp⟩
end Embed
section Bridge
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [Fintype β] [DecidableEq β]
end Bridge
section Sparse
end Sparse
section Count
end Count
end OMA
namespace DPBlowup
open Finset
variable {β V : Type*} [Fintype β] [DecidableEq β] [DecidableEq V]
 (F : SimpleGraph β) [DecidableRel F.Adj] (H : SimpleGraph V) [DecidableRel H.Adj]
 (I : β → Finset V) (t b : ℕ)
end DPBlowup
namespace DPTruncation
open Finset
section Slots
variable {α ι V : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι] [DecidableEq V]
theorem exists_injective_slots (κ : α → ι) (C : ι → Finset V) (P : α → Finset V)
  (hPC : ∀ a, P a ⊆ C (κ a)) (hCd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
  (hcnt : ∀ a, #(univ.filter fun a' => κ a' = κ a) ≤ #(P a)) :
  ∃ f : α → V, Function.Injective f ∧ ∀ a, f a ∈ P a := by
 have hne (a : α) : (P a).Nonempty := by
  rw [← card_pos]
  refine lt_of_lt_of_le ?_ (hcnt a)
  exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
 have key : ∀ S : Finset α, ∃ f : α → V, (∀ a, f a ∈ P a) ∧ Set.InjOn f S := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun a => (hne a).choose, fun a => (hne a).choose_spec, by simp⟩
  | insert a S haS ih =>
   obtain ⟨f, hfP, hfS⟩ := ih
   set U := (S.filter fun b => κ b = κ a).image f
   have hU : #U < #(P a) := by
    refine lt_of_lt_of_le ?_ (hcnt a)
    refine lt_of_le_of_lt card_image_le (card_lt_card ?_)
    refine ⟨fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, fun h => ?_⟩
    exact haS (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _, rfl⟩))).1
   obtain ⟨x, hxP, hxU⟩ := exists_mem_notMem_of_card_lt_card hU
   have hfx (b : α) (hb : b ∈ S) : f b ≠ x := by
    intro hbx
    by_cases hκ : κ b = κ a
    · exact hxU (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hκ⟩, hbx⟩)
    · exact Finset.disjoint_left.mp (hCd _ _ hκ) (hPC b (hfP b)) (hbx ▸ hPC a hxP)
   refine ⟨Function.update f a x, fun b => ?_, ?_⟩
   · by_cases hb : b = a
     · rw [hb, Function.update_self]; exact hxP
     · rw [Function.update_of_ne hb]; exact hfP b
   · intro b hb c hc hbc
     simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hb hc
     rcases hb with rfl | hb <;> rcases hc with rfl | hc
     · rfl
     · rw [Function.update_self, Function.update_of_ne (show c ≠ b by rintro rfl; exact haS hc)] at hbc
       exact absurd hbc.symm (hfx c hc)
     · rw [Function.update_self, Function.update_of_ne (show b ≠ c by rintro rfl; exact haS hb)] at hbc
       exact absurd hbc (hfx b hb)
     · rw [Function.update_of_ne (show b ≠ a by rintro rfl; exact haS hb),
        Function.update_of_ne (show c ≠ a by rintro rfl; exact haS hc)] at hbc
       exact hfS hb hc hbc
 obtain ⟨f, hfP, hfS⟩ := key univ
 exact ⟨f, fun a b h => hfS (by simp) (by simp) h, hfP⟩
end Slots
section Tree
variable {β : Type*} [Fintype β] [DecidableEq β] (r : β) (par : β → β) (dep : β → ℕ)
variable {r par dep}
omit [Fintype β] [DecidableEq β] in
lemma par_ne (hdep : ∀ u, u ≠ r → dep u = dep (par u) + 1) {u : β} (hu : u ≠ r) :
  par u ≠ u := by
 intro h
 have := hdep u hu
 rw [h] at this
 omega
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
end Tree
section Rooting
variable {β : Type*} {T : SimpleGraph β} (hT : T.IsTree) (r : β)
end Rooting
end DPTruncation
namespace DPKST
open Finset
variable {α β : Type*} (r : α → β → Prop)
 [∀ a b, Decidable (r a b)] (A : Finset α) (B : Finset β)
end DPKST
namespace DPBlue
open Finset DPTruncation
section Truncated
variable {β : Type*} [Fintype β] [DecidableEq β] {T : SimpleGraph β} (hT : T.IsTree) (r : β)
variable {hT r}
variable (hT r)
variable {hT r}
end Truncated
end DPBlue
namespace DPClean
open Finset
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 (F : SimpleGraph α) [DecidableRel F.Adj] (P : ι → Finset α) (ε p : ℝ)
variable {F P ε p}
end DPClean
namespace DPEnergy
open Finset
lemma var4 (w₁ w₂ w₃ w₄ x₁ x₂ x₃ x₄ : ℝ) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
  (h₄ : 0 ≤ w₄) (hW : 0 < w₁ + w₂ + w₃ + w₄) :
  w₁ * (x₁ - (w₁ * x₁ + w₂ * x₂ + w₃ * x₃ + w₄ * x₄) / (w₁ + w₂ + w₃ + w₄)) ^ 2 ≤
   (w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2 + w₃ * x₃ ^ 2 + w₄ * x₄ ^ 2) -
    (w₁ * x₁ + w₂ * x₂ + w₃ * x₃ + w₄ * x₄) ^ 2 / (w₁ + w₂ + w₃ + w₄) := by
 set S := w₁ * x₁ + w₂ * x₂ + w₃ * x₃ + w₄ * x₄
 set W := w₁ + w₂ + w₃ + w₄
 have key : (w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2 + w₃ * x₃ ^ 2 + w₄ * x₄ ^ 2) - S ^ 2 / W =
   w₁ * (x₁ - S / W) ^ 2 + w₂ * (x₂ - S / W) ^ 2 + w₃ * (x₃ - S / W) ^ 2 +
    w₄ * (x₄ - S / W) ^ 2 := by
  field_simp; ring
 rw [key]
 nlinarith [mul_nonneg h₂ (sq_nonneg (x₂ - S / W)), mul_nonneg h₃ (sq_nonneg (x₃ - S / W)),
  mul_nonneg h₄ (sq_nonneg (x₄ - S / W))]
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
lemma interedges_union_left (s₁ s₂ t : Finset α) :
  G.interedges (s₁ ∪ s₂) t = G.interedges s₁ t ∪ G.interedges s₂ t := by
 ext x; simp only [SimpleGraph.interedges_def, mem_filter, mem_product, mem_union]; tauto
lemma interedges_union_right (s t₁ t₂ : Finset α) :
  G.interedges s (t₁ ∪ t₂) = G.interedges s t₁ ∪ G.interedges s t₂ := by
 ext x; simp only [SimpleGraph.interedges_def, mem_filter, mem_product, mem_union]; tauto
lemma card_union_left {s₁ s₂ : Finset α} (h : Disjoint s₁ s₂) (t : Finset α) :
  #(G.interedges (s₁ ∪ s₂) t) = #(G.interedges s₁ t) + #(G.interedges s₂ t) := by
 rw [interedges_union_left, card_union_of_disjoint (G.interedges_disjoint_left h t)]
lemma card_union_right (s : Finset α) {t₁ t₂ : Finset α} (h : Disjoint t₁ t₂) :
  #(G.interedges s (t₁ ∪ t₂)) = #(G.interedges s t₁) + #(G.interedges s t₂) := by
 rw [interedges_union_right, card_union_of_disjoint (G.interedges_disjoint_right s h)]
lemma mul_density (s t : Finset α) :
  (#s : ℝ) * #t * (G.edgeDensity s t : ℝ) = #(G.interedges s t) := by
 rw [SimpleGraph.edgeDensity_def]
 push_cast
 rcases eq_or_ne ((#s : ℝ) * #t) 0 with h | h
 · have h0 : #s * #t = 0 := by exact_mod_cast h
   have : #(G.interedges s t) = 0 := Nat.le_zero.mp (h0 ▸ G.card_interedges_le_mul s t)
   rw [this, h]; simp
 · exact mul_div_cancel₀ _ h
theorem energy_increment (U₁ U₂ W₁ W₂ : Finset α) (hU : Disjoint U₁ U₂) (hW : Disjoint W₁ W₂)
  (hU₁ : U₁.Nonempty) (hW₁ : W₁.Nonempty) (ε p : ℝ) (hε : 0 ≤ ε) (hp : 0 ≤ p)
  (hsU : ε * #(U₁ ∪ U₂) ≤ #U₁) (hsW : ε * #(W₁ ∪ W₂) ≤ #W₁)
  (hdev : ε * p ≤ |(G.edgeDensity U₁ W₁ : ℝ) - G.edgeDensity (U₁ ∪ U₂) (W₁ ∪ W₂)|) :
  (#(U₁ ∪ U₂) : ℝ) * #(W₁ ∪ W₂) * (G.edgeDensity (U₁ ∪ U₂) (W₁ ∪ W₂) : ℝ) ^ 2 +
    ε ^ 4 * p ^ 2 * (#(U₁ ∪ U₂) * #(W₁ ∪ W₂)) ≤
   #U₁ * #W₁ * (G.edgeDensity U₁ W₁ : ℝ) ^ 2 + #U₁ * #W₂ * (G.edgeDensity U₁ W₂ : ℝ) ^ 2 +
    #U₂ * #W₁ * (G.edgeDensity U₂ W₁ : ℝ) ^ 2 + #U₂ * #W₂ * (G.edgeDensity U₂ W₂ : ℝ) ^ 2 := by
 set a₁ : ℝ := (#U₁ : ℝ); set a₂ : ℝ := (#U₂ : ℝ); set b₁ : ℝ := (#W₁ : ℝ); set b₂ : ℝ := (#W₂ : ℝ)
 set d₁₁ : ℝ := (G.edgeDensity U₁ W₁ : ℝ); set d₁₂ : ℝ := (G.edgeDensity U₁ W₂ : ℝ)
 set d₂₁ : ℝ := (G.edgeDensity U₂ W₁ : ℝ); set d₂₂ : ℝ := (G.edgeDensity U₂ W₂ : ℝ)
 set D : ℝ := (G.edgeDensity (U₁ ∪ U₂) (W₁ ∪ W₂) : ℝ)
 have hA : (#(U₁ ∪ U₂) : ℝ) = a₁ + a₂ := by rw [card_union_of_disjoint hU]; push_cast; rfl
 have hB : (#(W₁ ∪ W₂) : ℝ) = b₁ + b₂ := by rw [card_union_of_disjoint hW]; push_cast; rfl
 have ha₁ : 0 < a₁ := Nat.cast_pos.mpr hU₁.card_pos
 have hb₁ : 0 < b₁ := Nat.cast_pos.mpr hW₁.card_pos
 have ha₂ : 0 ≤ a₂ := Nat.cast_nonneg _
 have hb₂ : 0 ≤ b₂ := Nat.cast_nonneg _
 have hsum : a₁ * b₁ * d₁₁ + a₁ * b₂ * d₁₂ + a₂ * b₁ * d₂₁ + a₂ * b₂ * d₂₂ =
   (a₁ + a₂) * (b₁ + b₂) * D := by
  have e := mul_density G (U₁ ∪ U₂) (W₁ ∪ W₂)
  rw [card_union_left G hU, card_union_right G U₁ hW, card_union_right G U₂ hW] at e
  rw [hA, hB] at e
  rw [e, mul_density G U₁ W₁, mul_density G U₁ W₂, mul_density G U₂ W₁, mul_density G U₂ W₂]
  push_cast; ring
 have hWpos : 0 < a₁ * b₁ + a₁ * b₂ + a₂ * b₁ + a₂ * b₂ := by positivity
 have hWeq : a₁ * b₁ + a₁ * b₂ + a₂ * b₁ + a₂ * b₂ = (a₁ + a₂) * (b₁ + b₂) := by ring
 have hv := var4 (a₁ * b₁) (a₁ * b₂) (a₂ * b₁) (a₂ * b₂) d₁₁ d₁₂ d₂₁ d₂₂ (by positivity)
  (by positivity) (by positivity) (by positivity) hWpos
 rw [hsum, hWeq] at hv
 have hmean : (a₁ + a₂) * (b₁ + b₂) * D / ((a₁ + a₂) * (b₁ + b₂)) = D := by
  field_simp
 rw [hmean] at hv
 have hsq : ((a₁ + a₂) * (b₁ + b₂) * D) ^ 2 / ((a₁ + a₂) * (b₁ + b₂)) =
   (a₁ + a₂) * (b₁ + b₂) * D ^ 2 := by
  field_simp
 rw [hsq] at hv
 have hdev2 : (ε * p) ^ 2 ≤ (d₁₁ - D) ^ 2 := by
  have := pow_le_pow_left₀ (mul_nonneg hε hp) hdev 2
  rwa [sq_abs] at this
 have hgain : ε ^ 4 * p ^ 2 * ((a₁ + a₂) * (b₁ + b₂)) ≤ a₁ * b₁ * (d₁₁ - D) ^ 2 := by
  have h1 : ε * (a₁ + a₂) ≤ a₁ := by rw [← hA]; exact hsU
  have h2 : ε * (b₁ + b₂) ≤ b₁ := by rw [← hB]; exact hsW
  have h3 : 0 ≤ ε * (a₁ + a₂) := by positivity
  have h4 : 0 ≤ ε * (b₁ + b₂) := by positivity
  calc ε ^ 4 * p ^ 2 * ((a₁ + a₂) * (b₁ + b₂))
      = (ε * (a₁ + a₂)) * (ε * (b₁ + b₂)) * (ε * p) ^ 2 := by ring
    _ ≤ a₁ * b₁ * (d₁₁ - D) ^ 2 :=
        mul_le_mul (mul_le_mul h1 h2 h4 ha₁.le) hdev2 (by positivity) (by positivity)
 rw [hA, hB]
 linarith
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
theorem energy_refine {U W : Finset α} (P : Finpartition U) (Q : Finpartition W) :
  (#U : ℝ) * #W * (G.edgeDensity U W : ℝ) ^ 2 ≤
   ∑ ab ∈ P.parts ×ˢ Q.parts, (#ab.1 : ℝ) * #ab.2 * (G.edgeDensity ab.1 ab.2 : ℝ) ^ 2 := by
 have hpos (ab : Finset α × Finset α) (h : ab ∈ P.parts ×ˢ Q.parts) :
   (0 : ℝ) < (#ab.1 : ℝ) * #ab.2 := by
  obtain ⟨h1, h2⟩ := mem_product.mp h
  exact mul_pos (Nat.cast_pos.mpr (P.nonempty_of_mem_parts h1).card_pos)
   (Nat.cast_pos.mpr (Q.nonempty_of_mem_parts h2).card_pos)
 have hterm (ab : Finset α × Finset α) (h : ab ∈ P.parts ×ˢ Q.parts) :
   (#ab.1 : ℝ) * #ab.2 * (G.edgeDensity ab.1 ab.2 : ℝ) ^ 2 =
    (#(G.interedges ab.1 ab.2) : ℝ) ^ 2 / ((#ab.1 : ℝ) * #ab.2) := by
  rw [← mul_density G ab.1 ab.2]
  have := hpos ab h
  field_simp
 rw [sum_congr rfl hterm]
 have hE : (#(G.interedges U W) : ℝ) = ∑ ab ∈ P.parts ×ˢ Q.parts, (#(G.interedges ab.1 ab.2) : ℝ) := by
  exact_mod_cast Rel.card_interedges_finpartition G.Adj P Q
 have hS : (#U : ℝ) * #W = ∑ ab ∈ P.parts ×ˢ Q.parts, (#ab.1 : ℝ) * #ab.2 := by
  rw [sum_product, ← P.sum_card_parts, ← Q.sum_card_parts]
  push_cast
  rw [sum_mul_sum]
 rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ (#U : ℝ) * #W) with h0 | h0
 · rw [← h0, zero_mul]
   exact sum_nonneg fun ab h => by rw [← hterm ab h]; positivity
 · have hLHS : (#U : ℝ) * #W * (G.edgeDensity U W : ℝ) ^ 2 =
     (#(G.interedges U W) : ℝ) ^ 2 / ((#U : ℝ) * #W) := by
    rw [← mul_density G U W]; field_simp
   rw [hLHS, hE, hS]
   exact sq_sum_div_le_sum_sq_div _ _ hpos
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
lemma parts_disjoint {U₁ U₂ : Finset α} (h : Disjoint U₁ U₂) (P₁ : Finpartition U₁)
  (P₂ : Finpartition U₂) : Disjoint P₁.parts P₂.parts := by
 rw [Finset.disjoint_left]
 intro a h1 h2
 obtain ⟨x, hx⟩ := P₁.nonempty_of_mem_parts h1
 exact Finset.disjoint_left.mp h (P₁.le h1 hx) (P₂.le h2 hx)
theorem split_gain (U₁ U₂ W₁ W₂ : Finset α) (hU : Disjoint U₁ U₂) (hW : Disjoint W₁ W₂)
  (hU₁ : U₁.Nonempty) (hW₁ : W₁.Nonempty) (ε p : ℝ) (hε : 0 ≤ ε) (hp : 0 ≤ p)
  (hsU : ε * #(U₁ ∪ U₂) ≤ #U₁) (hsW : ε * #(W₁ ∪ W₂) ≤ #W₁)
  (hdev : ε * p ≤ |(G.edgeDensity U₁ W₁ : ℝ) - G.edgeDensity (U₁ ∪ U₂) (W₁ ∪ W₂)|)
  (P₁ : Finpartition U₁) (P₂ : Finpartition U₂) (Q₁ : Finpartition W₁)
  (Q₂ : Finpartition W₂) :
  (#(U₁ ∪ U₂) : ℝ) * #(W₁ ∪ W₂) * (G.edgeDensity (U₁ ∪ U₂) (W₁ ∪ W₂) : ℝ) ^ 2 +
    ε ^ 4 * p ^ 2 * (#(U₁ ∪ U₂) * #(W₁ ∪ W₂)) ≤
   ∑ ab ∈ (P₁.parts ∪ P₂.parts) ×ˢ (Q₁.parts ∪ Q₂.parts),
    (#ab.1 : ℝ) * #ab.2 * (G.edgeDensity ab.1 ab.2 : ℝ) ^ 2 := by
 have hP := parts_disjoint hU P₁ P₂
 have hQ := parts_disjoint hW Q₁ Q₂
 set f : Finset α × Finset α → ℝ := fun ab => (#ab.1 : ℝ) * #ab.2 * (G.edgeDensity ab.1 ab.2 : ℝ) ^ 2
 have hsplit : ∑ ab ∈ (P₁.parts ∪ P₂.parts) ×ˢ (Q₁.parts ∪ Q₂.parts), f ab =
   (∑ ab ∈ P₁.parts ×ˢ Q₁.parts, f ab) + (∑ ab ∈ P₁.parts ×ˢ Q₂.parts, f ab) +
    (∑ ab ∈ P₂.parts ×ˢ Q₁.parts, f ab) + (∑ ab ∈ P₂.parts ×ˢ Q₂.parts, f ab) := by
  rw [union_product, sum_union (disjoint_product.mpr (Or.inl hP)), product_union,
   product_union, sum_union (disjoint_product.mpr (Or.inr hQ)),
   sum_union (disjoint_product.mpr (Or.inr hQ))]
  ring
 rw [hsplit]
 have h := energy_increment G U₁ U₂ W₁ W₂ hU hW hU₁ hW₁ ε p hε hp hsU hsW hdev
 have e11 := energy_refine G P₁ Q₁
 have e12 := energy_refine G P₁ Q₂
 have e21 := energy_refine G P₂ Q₁
 have e22 := energy_refine G P₂ Q₂
 simp only [f]
 linarith
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
lemma sup_filter_left {U₁ U₂ : Finset α} (h : Disjoint U₁ U₂) (A : Finpartition (U₁ ∪ U₂))
  (hA : ∀ a ∈ A.parts, a ⊆ U₁ ∨ a ⊆ U₂) : (A.parts.filter (· ⊆ U₁)).sup id = U₁ := by
 apply le_antisymm
 · exact Finset.sup_le fun a ha => (mem_filter.mp ha).2
 · intro x hx
   obtain ⟨a, ha, hxa⟩ := A.exists_mem (mem_union_left _ hx)
   have haU : a ⊆ U₁ := (hA a ha).resolve_right fun h2 => Finset.disjoint_left.mp h hx (h2 hxa)
   exact mem_sup.mpr ⟨a, mem_filter.mpr ⟨ha, haU⟩, hxa⟩
lemma sup_filter_right {U₁ U₂ : Finset α} (h : Disjoint U₁ U₂) (A : Finpartition (U₁ ∪ U₂))
  (hA : ∀ a ∈ A.parts, a ⊆ U₁ ∨ a ⊆ U₂) : (A.parts.filter (¬ · ⊆ U₁)).sup id = U₂ := by
 apply le_antisymm
 · exact Finset.sup_le fun a ha => (hA a (mem_filter.mp ha).1).resolve_left (mem_filter.mp ha).2
 · intro x hx
   obtain ⟨a, ha, hxa⟩ := A.exists_mem (mem_union_right _ hx)
   have haU : ¬ a ⊆ U₁ := fun h1 => Finset.disjoint_left.mp h (h1 hxa) hx
   exact mem_sup.mpr ⟨a, mem_filter.mpr ⟨ha, haU⟩, hxa⟩
theorem refine_gain (U₁ U₂ W₁ W₂ : Finset α) (hU : Disjoint U₁ U₂) (hW : Disjoint W₁ W₂)
  (hU₁ : U₁.Nonempty) (hW₁ : W₁.Nonempty) (ε p : ℝ) (hε : 0 ≤ ε) (hp : 0 ≤ p)
  (hsU : ε * #(U₁ ∪ U₂) ≤ #U₁) (hsW : ε * #(W₁ ∪ W₂) ≤ #W₁)
  (hdev : ε * p ≤ |(G.edgeDensity U₁ W₁ : ℝ) - G.edgeDensity (U₁ ∪ U₂) (W₁ ∪ W₂)|)
  (A : Finpartition (U₁ ∪ U₂)) (B : Finpartition (W₁ ∪ W₂))
  (hA : ∀ a ∈ A.parts, a ⊆ U₁ ∨ a ⊆ U₂) (hB : ∀ b ∈ B.parts, b ⊆ W₁ ∨ b ⊆ W₂) :
  (#(U₁ ∪ U₂) : ℝ) * #(W₁ ∪ W₂) * (G.edgeDensity (U₁ ∪ U₂) (W₁ ∪ W₂) : ℝ) ^ 2 +
    ε ^ 4 * p ^ 2 * (#(U₁ ∪ U₂) * #(W₁ ∪ W₂)) ≤
   ∑ ab ∈ A.parts ×ˢ B.parts, (#ab.1 : ℝ) * #ab.2 * (G.edgeDensity ab.1 ab.2 : ℝ) ^ 2 := by
 let P₁ := A.ofSubset (filter_subset (· ⊆ U₁) _) (sup_filter_left hU A hA)
 let P₂ := A.ofSubset (filter_subset (¬ · ⊆ U₁) _) (sup_filter_right hU A hA)
 let Q₁ := B.ofSubset (filter_subset (· ⊆ W₁) _) (sup_filter_left hW B hB)
 let Q₂ := B.ofSubset (filter_subset (¬ · ⊆ W₁) _) (sup_filter_right hW B hB)
 have hAp : A.parts = P₁.parts ∪ P₂.parts := by
  simp only [P₁, P₂, Finpartition.ofSubset_parts]; exact (filter_union_filter_not_eq _ _).symm
 have hBp : B.parts = Q₁.parts ∪ Q₂.parts := by
  simp only [Q₁, Q₂, Finpartition.ofSubset_parts]; exact (filter_union_filter_not_eq _ _).symm
 rw [hAp, hBp]
 exact split_gain G U₁ U₂ W₁ W₂ hU hW hU₁ hW₁ ε p hε hp hsU hsW hdev P₁ P₂ Q₁ Q₂
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
lemma atom_sub_or {s t : Finset α} {F : Finset (Finset α)} (ht : t ∈ F) {u : Finset α}
  (hu : u ∈ (Finpartition.atomise s F).parts) : u ⊆ t ∨ u ⊆ s \ t := by
 obtain ⟨-, Q, -, rfl⟩ := Finpartition.mem_atomise.mp hu
 by_cases htQ : t ∈ Q
 · left; intro x hx
   exact ((mem_filter.mp hx).2 t ht).mp htQ
 · right; intro x hx
   obtain ⟨hxs, hx'⟩ := mem_filter.mp hx
   exact mem_sdiff.mpr ⟨hxs, fun hxt => htQ ((hx' t ht).mpr hxt)⟩
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α]
theorem exists_pieces (m : ℕ) (hm : 0 < m) : ∀ s : Finset α, ∃ F : Finset (Finset α),
  (∀ x ∈ F, x ⊆ s ∧ #x = m) ∧ (F : Set (Finset α)).PairwiseDisjoint id ∧
   #(s \ F.biUnion id) < m := by
 intro s
 induction s using Finset.strongInduction with
 | H s ih =>
  by_cases hs : #s < m
  · exact ⟨∅, by simp, by simp, by simpa using hs⟩
  · rw [not_lt] at hs
    obtain ⟨x, hxs, hxc⟩ := exists_subset_card_eq hs
    have hxne : x.Nonempty := by rw [← card_pos, hxc]; exact hm
    have hss : s \ x ⊂ s := by
     refine ⟨sdiff_subset, fun h => ?_⟩
     obtain ⟨y, hy⟩ := hxne
     exact (mem_sdiff.mp (h (hxs hy))).2 hy
    obtain ⟨F, hF, hFd, hFr⟩ := ih (s \ x) hss
    have hxF : x ∉ F := by
     intro h
     obtain ⟨y, hy⟩ := hxne
     exact (mem_sdiff.mp ((hF x h).1 hy)).2 hy
    refine ⟨insert x F, fun y hy => ?_, ?_, ?_⟩
    · rcases mem_insert.mp hy with rfl | hy
      · exact ⟨hxs, hxc⟩
      · exact ⟨(hF y hy).1.trans sdiff_subset, (hF y hy).2⟩
    · rw [coe_insert]
      refine hFd.insert fun y hy hne => ?_
      simp only [id]
      exact disjoint_of_subset_right (hF y hy).1 disjoint_sdiff
    · have : s \ (insert x F).biUnion id = (s \ x) \ F.biUnion id := by
       ext z; simp only [mem_sdiff, biUnion_insert, id, mem_union, not_or]; tauto
      rw [this]; exact hFr
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α]
theorem exists_respecting_pieces (x : Finset α) (W : Finset (Finset α)) (m' : ℕ) (hm' : 0 < m') :
  ∃ P : Finset (Finset α), ((P : Set (Finset α)).PairwiseDisjoint id) ∧
   (∀ u ∈ P, u ⊆ x ∧ #u = m') ∧ (∀ u ∈ P, ∀ t ∈ W, u ⊆ t ∨ Disjoint u t) ∧
   #(x \ P.biUnion id) ≤ 2 ^ #W * m' := by
 classical
 set A := Finpartition.atomise x W
 have hQ (a : Finset α) : ∃ Q : Finset (Finset α), (∀ u ∈ Q, u ⊆ a ∧ #u = m') ∧
   (Q : Set (Finset α)).PairwiseDisjoint id ∧ #(a \ Q.biUnion id) < m' := exists_pieces m' hm' a
 choose Q hQsub hQd hQr using hQ
 refine ⟨A.parts.biUnion Q, ?_, ?_, ?_, ?_⟩
 · intro u hu v hv huv
   obtain ⟨a, ha, hua⟩ := mem_biUnion.mp (mem_coe.mp hu)
   obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp (mem_coe.mp hv)
   by_cases hab : a = b
   · subst hab; exact hQd a (mem_coe.mpr hua) (mem_coe.mpr hvb) huv
   · exact disjoint_of_subset_left (hQsub a u hua).1
      (disjoint_of_subset_right (hQsub b v hvb).1 (A.disjoint ha hb hab))
 · intro u hu
   obtain ⟨a, ha, hua⟩ := mem_biUnion.mp hu
   exact ⟨(hQsub a u hua).1.trans (A.le ha), (hQsub a u hua).2⟩
 · intro u hu t ht
   obtain ⟨a, ha, hua⟩ := mem_biUnion.mp hu
   rcases atom_sub_or ht ha with h | h
   · exact Or.inl ((hQsub a u hua).1.trans h)
   · right
     exact disjoint_of_subset_left ((hQsub a u hua).1.trans h) disjoint_sdiff_self_left
 · have hcover : x \ (A.parts.biUnion Q).biUnion id ⊆ A.parts.biUnion fun a => a \ (Q a).biUnion id := by
    intro z hz
    obtain ⟨hzx, hzn⟩ := mem_sdiff.mp hz
    obtain ⟨a, ha, hza⟩ := A.exists_mem hzx
    refine mem_biUnion.mpr ⟨a, ha, mem_sdiff.mpr ⟨hza, fun h => hzn ?_⟩⟩
    obtain ⟨u, hu, hzu⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨u, mem_biUnion.mpr ⟨a, ha, hu⟩, hzu⟩
   calc #(x \ (A.parts.biUnion Q).biUnion id)
       ≤ #(A.parts.biUnion fun a => a \ (Q a).biUnion id) := card_le_card hcover
     _ ≤ ∑ a ∈ A.parts, #(a \ (Q a).biUnion id) := card_biUnion_le
     _ ≤ ∑ _a ∈ A.parts, m' := sum_le_sum fun a _ => (hQr a).le
     _ = #A.parts * m' := by rw [sum_const, smul_eq_mul]
     _ ≤ 2 ^ #W * m' := Nat.mul_le_mul_right _ Finpartition.card_atomise_le
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
lemma card_union_pieces (F : Finset (Finset α)) (hFd : (F : Set (Finset α)).PairwiseDisjoint id)
  (m : ℕ) (hFm : ∀ x ∈ F, #x = m) : #(F.biUnion id) = #F * m := by
 rw [card_biUnion hFd]; simp only [id]
 rw [sum_congr rfl hFm, sum_const, smul_eq_mul]
end DPEnergy
namespace DPEnergy
open Finset
lemma nat_div_ge (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
 have h := Nat.div_add_mod n d
 have hm := Nat.mod_lt n hd
 have hdR : (0 : ℝ) < d := by exact_mod_cast hd
 rw [div_sub_one hdR.ne', div_le_iff₀ hdR]
 have : (n : ℝ) = d * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) := by exact_mod_cast h.symm
 have hm' : ((n % d : ℕ) : ℝ) < d := by exact_mod_cast hm
 nlinarith
end DPEnergy
namespace DPChernoff
open Finset
variable {β : Type*} [DecidableEq β]
lemma sum_biUnion_le' {ι : Type*} (I : Finset ι) (B : ι → Finset (Finset β))
  (f : Finset β → ℝ) (hf : ∀ S, 0 ≤ f S) :
  ∑ S ∈ I.biUnion B, f S ≤ ∑ i ∈ I, ∑ S ∈ B i, f S := by
 classical
 induction I using Finset.induction_on with
 | empty => simp
 | insert i I hi ih =>
  rw [biUnion_insert, sum_insert hi]
  have hu := sum_union_inter (s₁ := B i) (s₂ := I.biUnion B) (f := f)
  have hnn : 0 ≤ ∑ S ∈ B i ∩ I.biUnion B, f S := sum_nonneg fun S _ => hf S
  linarith
end DPChernoff
namespace DPReduced2
open Finset
theorem clique_of_many_edges {V : Type*} [Fintype V] [DecidableEq V] (Gd : SimpleGraph V)
  [DecidableRel Gd.Adj] (r : ℕ) (hr : 0 < r)
  (hmany : (r - 1) * Fintype.card V ^ 2 + r ^ 3 < 2 * r * #Gd.edgeFinset) :
  ∃ X : Finset V, Gd.IsNClique (r + 1) X := by
 set t := Fintype.card V
 by_contra hno
 have cf : Gd.CliqueFree (r + 1) := fun X hX => hno ⟨X, hX⟩
 have hb := cf.card_edgeFinset_le
 set m := t % r
 have hm : m < r := Nat.mod_lt _ hr
 have h1 : (t ^ 2 - m ^ 2) * (r - 1) / (2 * r) * (2 * r) ≤ (r - 1) * t ^ 2 := by
  calc (t ^ 2 - m ^ 2) * (r - 1) / (2 * r) * (2 * r) ≤ (t ^ 2 - m ^ 2) * (r - 1) :=
        Nat.div_mul_le_self _ _
    _ ≤ t ^ 2 * (r - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = (r - 1) * t ^ 2 := by ring
 have h2 : m.choose 2 * (2 * r) ≤ r ^ 3 := by
  have hc : 2 * m.choose 2 ≤ m * m := by
   rw [Nat.choose_two_right]
   have := Nat.div_mul_le_self (m * (m - 1)) 2
   have h3 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
   omega
  have hmm : m * m ≤ r * r := Nat.mul_le_mul hm.le hm.le
  calc m.choose 2 * (2 * r) = (2 * m.choose 2) * r := by ring
    _ ≤ (m * m) * r := Nat.mul_le_mul_right _ hc
    _ ≤ (r * r) * r := Nat.mul_le_mul_right _ hmm
    _ = r ^ 3 := by ring
 have : #Gd.edgeFinset * (2 * r) ≤ (r - 1) * t ^ 2 + r ^ 3 := by
  calc #Gd.edgeFinset * (2 * r)
      ≤ ((t ^ 2 - m ^ 2) * (r - 1) / (2 * r) + m.choose 2) * (2 * r) :=
        Nat.mul_le_mul_right _ hb
    _ = (t ^ 2 - m ^ 2) * (r - 1) / (2 * r) * (2 * r) + m.choose 2 * (2 * r) := by ring
    _ ≤ (r - 1) * t ^ 2 + r ^ 3 := Nat.add_le_add h1 h2
 have e : 2 * r * #Gd.edgeFinset = #Gd.edgeFinset * (2 * r) := by ring
 omega
end DPReduced2
namespace DPAffine
open Finset
variable {q d : ℕ} [Fact q.Prime]
lemma card_points : Fintype.card (Fin d → ZMod q) = q ^ d := by
 rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
end DPAffine
namespace DPMatchSet
open Finset
variable {α : Type*} [DecidableEq α]
theorem many_good_blocks (V : Finset α) (M : Finset (Finset α)) (C : ℕ) (hC : 0 < C)
  (hM : ∀ h ∈ M, h ⊆ V ∧ #h = C) (hdisj : ∀ h ∈ M, ∀ h' ∈ M, h ≠ h' → Disjoint h h')
  {γ : ℝ} (hγ : 0 ≤ γ) (hcov : (1 - γ) * #V ≤ #(M.biUnion id)) (S : Finset α) (hS : S ⊆ V)
  (hS4 : 4 * γ * #V ≤ #S) :
  (#S : ℝ) / (2 * C) ≤ #(M.filter fun h => γ * C / 2 ≤ #(h ∩ S)) := by
 set U := M.biUnion id
 have hpd : (M : Set (Finset α)).PairwiseDisjoint id := fun h hh h' hh' hne => hdisj h hh h' hh' hne
 have hUc : #U = ∑ h ∈ M, #h := card_biUnion hpd
 have hMC : #U = #M * C := by rw [hUc, sum_congr rfl fun h hh => (hM h hh).2, sum_const, smul_eq_mul]
 have hUV : U ⊆ V := biUnion_subset.mpr fun h hh => (hM h hh).1
 have hUVc : #U ≤ #V := card_le_card hUV
 have hout : (#(S \ U) : ℝ) ≤ γ * #V := by
  have h1 : #(S \ U) ≤ #(V \ U) := card_le_card (sdiff_subset_sdiff hS subset_rfl)
  have h2 : #(V \ U) = #V - #U := card_sdiff_of_subset hUV
  have h3 : (#(S \ U) : ℝ) ≤ #V - #U := by
   rw [h2] at h1; have := Nat.cast_le (α := ℝ) |>.mpr h1; rw [Nat.cast_sub hUVc] at this; exact this
  linarith
 have hin : #(S ∩ U) = ∑ h ∈ M, #(h ∩ S) := by
  have : S ∩ U = M.biUnion fun h => h ∩ S := by
   ext x; simp only [mem_inter, U, mem_biUnion, id]
   constructor
   · rintro ⟨hx, h, hh, hxh⟩; exact ⟨h, hh, hxh, hx⟩
   · rintro ⟨h, hh, hx1, hx2⟩; exact ⟨hx2, h, hh, hx1⟩
  rw [this, card_biUnion]
  intro h hh h' hh' hne
  exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left
   (hdisj h hh h' hh' hne))
 have hsplitS : (#S : ℝ) = #(S \ U) + #(S ∩ U) := by
  have := card_sdiff_add_card_inter S U
  exact_mod_cast this.symm
 set Gd := M.filter fun h => γ * C / 2 ≤ #(h ∩ S)
 have hsum : (∑ h ∈ M, (#(h ∩ S) : ℝ)) ≤ #Gd * C + #M * (γ * C / 2) := by
  rw [← sum_filter_add_sum_filter_not M (fun h => γ * C / 2 ≤ (#(h ∩ S) : ℝ))]
  have e1 : ∑ h ∈ M.filter (fun h => γ * C / 2 ≤ (#(h ∩ S) : ℝ)), (#(h ∩ S) : ℝ) ≤ #Gd * C := by
   calc _ ≤ ∑ h ∈ M.filter (fun h => γ * C / 2 ≤ (#(h ∩ S) : ℝ)), (C : ℝ) := by
         refine sum_le_sum fun h hh => ?_
         have := (hM h (mem_filter.mp hh).1).2
         have : #(h ∩ S) ≤ #h := card_le_card inter_subset_left
         exact_mod_cast (by omega : #(h ∩ S) ≤ C)
     _ = #Gd * C := by rw [sum_const, nsmul_eq_mul]
  have e2 : ∑ h ∈ M.filter (fun h => ¬ γ * C / 2 ≤ (#(h ∩ S) : ℝ)), (#(h ∩ S) : ℝ) ≤ #M * (γ * C / 2) := by
   calc _ ≤ ∑ h ∈ M.filter (fun h => ¬ γ * C / 2 ≤ (#(h ∩ S) : ℝ)), γ * C / 2 :=
         sum_le_sum fun h hh => le_of_lt (not_le.mp (mem_filter.mp hh).2)
     _ = #(M.filter (fun h => ¬ γ * C / 2 ≤ (#(h ∩ S) : ℝ))) * (γ * C / 2) := by
         rw [sum_const, nsmul_eq_mul]
     _ ≤ #M * (γ * C / 2) := by
         have : (0 : ℝ) ≤ γ * C / 2 := by positivity
         exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) this
  linarith
 have hMCr : (#M : ℝ) * C ≤ #V := by exact_mod_cast hMC ▸ hUVc
 have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
 have hin' : (#(S ∩ U) : ℝ) = ∑ h ∈ M, (#(h ∩ S) : ℝ) := by rw [hin]; push_cast; rfl
 have key : (#S : ℝ) ≤ γ * #V + #Gd * C + γ * #V / 2 := by
  have : (#M : ℝ) * (γ * C / 2) ≤ γ * #V / 2 := by nlinarith
  linarith
 rw [div_le_iff₀ (by positivity)]
 nlinarith
end DPMatchSet
namespace DPIterClean
open Finset DPEnergy
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 (G : SimpleGraph α) [DecidableRel G.Adj] (P : ι → Finset α) (Z₀ : Finset α) (D : ℝ)
variable {G P Z₀ D}
end DPIterClean
namespace DPIterClean
open Finset DPEnergy
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 {G : SimpleGraph α} [DecidableRel G.Adj] {P : ι → Finset α} {Z₀ : Finset α} {D : ℝ}
end DPIterClean
namespace DPLemma58
open Finset
variable {α : Type*} [DecidableEq α]
theorem steiner_offDiag (𝔅 : Finset (Finset α))
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) (V : Finset α) :
  ∑ B ∈ 𝔅, #((B ∩ V).offDiag) = #V.offDiag := by
 have e : V.offDiag = 𝔅.biUnion fun B => (B ∩ V).offDiag := by
  ext ⟨u, v⟩
  simp only [mem_offDiag, mem_biUnion, mem_inter]
  constructor
  · rintro ⟨hu, hv, huv⟩
    obtain ⟨B, hB, h1, h2⟩ := hcov u v huv
    exact ⟨B, hB, ⟨h1, hu⟩, ⟨h2, hv⟩, huv⟩
  · rintro ⟨B, -, ⟨-, hu⟩, ⟨-, hv⟩, huv⟩; exact ⟨hu, hv, huv⟩
 rw [e, card_biUnion]
 intro B hB B' hB' hne
 simp only [Function.onFun]
 rw [Finset.disjoint_left]
 rintro ⟨u, v⟩ h1 h2
 simp only [mem_offDiag, mem_inter] at h1 h2
 exact hne (hst B hB B' hB' u v h1.2.2 h1.1.1 h1.2.1.1 h2.1.1 h2.2.1.1)
lemma offDiag_card_real (s : Finset α) : (#s.offDiag : ℝ) = (#s : ℝ) ^ 2 - #s := by
 rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
lemma sum_sq_sub_ge {ι : Type*} (I : Finset ι) (a : ι → ℝ) (hI : 0 < #I) :
  (∑ i ∈ I, a i) ^ 2 / #I - ∑ i ∈ I, a i ≤ ∑ i ∈ I, (a i ^ 2 - a i) := by
 have h := sq_sum_le_card_mul_sum_sq (s := I) (f := a)
 have hIr : (0 : ℝ) < #I := by exact_mod_cast hI
 rw [sum_sub_distrib]
 have : (∑ i ∈ I, a i) ^ 2 / #I ≤ ∑ i ∈ I, a i ^ 2 := by
  rw [div_le_iff₀ hIr]; linarith
 linarith
set_option maxHeartbeats 1000000 in
theorem lemma58 {ι : Type*} [DecidableEq ι] (𝔅 : Finset (Finset α))
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) (I : Finset ι) (V : ι → Finset α)
  (hVd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j)) (B0 : Finset α → Finset α)
  (hB0 : ∀ B ∈ 𝔅, B0 B ⊆ B) (A : ℕ) (hA : ∀ B ∈ 𝔅, #((I.biUnion V) ∩ B0 B) = A)
  (k : ℕ) (hk : k < #I) (θ : ℝ) (hθ : 0 ≤ θ) (hAk : k * θ ≤ A) :
  (#(𝔅.filter fun B => ∃ J ⊆ I, #J = k ∧ ∀ i ∈ J, (#(B0 B ∩ V i) : ℝ) < θ) : ℝ) *
    (((A : ℝ) - k * θ) ^ 2 / (#I - k) - (A : ℝ) ^ 2 / #I) ≤
   ∑ i ∈ I, ((#(V i) : ℝ) ^ 2 - #(V i)) - #𝔅 * ((A : ℝ) ^ 2 / #I - A) := by
 classical
 have hI : 0 < #I := by omega
 have hIr : (0 : ℝ) < #I := by exact_mod_cast hI
 set X : Finset α → ℝ := fun B => ∑ i ∈ I, ((#(B0 B ∩ V i) : ℝ) ^ 2 - #(B0 B ∩ V i))
 have hsumA : ∀ B ∈ 𝔅, ∑ i ∈ I, (#(B0 B ∩ V i) : ℝ) = A := by
  intro B hB
  have e : (I.biUnion V) ∩ B0 B = I.biUnion fun i => B0 B ∩ V i := by
   ext x; simp only [mem_inter, mem_biUnion]; tauto
  have hd : (I : Set ι).PairwiseDisjoint fun i => B0 B ∩ V i := by
   intro i hi j hj hij
   exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right
    (hVd i hi j hj hij))
  have := hA B hB
  rw [e, card_biUnion hd] at this
  exact_mod_cast this
 have hup : ∑ B ∈ 𝔅, X B ≤ ∑ i ∈ I, ((#(V i) : ℝ) ^ 2 - #(V i)) := by
  simp only [X]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have h1 : ∀ B ∈ 𝔅, ((#(B0 B ∩ V i) : ℝ) ^ 2 - #(B0 B ∩ V i)) ≤ #((B ∩ V i).offDiag) := by
   intro B hB
   rw [← offDiag_card_real]
   exact_mod_cast card_le_card (offDiag_mono (inter_subset_inter_right (hB0 B hB)))
  calc ∑ B ∈ 𝔅, ((#(B0 B ∩ V i) : ℝ) ^ 2 - #(B0 B ∩ V i)) ≤ ∑ B ∈ 𝔅, (#((B ∩ V i).offDiag) : ℝ) :=
        sum_le_sum h1
    _ = #(V i).offDiag := by exact_mod_cast steiner_offDiag 𝔅 hst hcov (V i)
    _ = (#(V i) : ℝ) ^ 2 - #(V i) := offDiag_card_real _
 have hgood : ∀ B ∈ 𝔅, (A : ℝ) ^ 2 / #I - A ≤ X B := by
  intro B hB
  have := sum_sq_sub_ge I (fun i => (#(B0 B ∩ V i) : ℝ)) hI
  rw [hsumA B hB] at this
  exact this
 have hbad : ∀ B ∈ 𝔅, (∃ J ⊆ I, #J = k ∧ ∀ i ∈ J, (#(B0 B ∩ V i) : ℝ) < θ) →
   ((A : ℝ) - k * θ) ^ 2 / (#I - k) - A ≤ X B := by
  intro B hB ⟨J, hJI, hJk, hJ⟩
  set a : ι → ℝ := fun i => (#(B0 B ∩ V i) : ℝ)
  have ha0 : ∀ i, 0 ≤ a i := fun i => Nat.cast_nonneg _
  have hJs : ∑ i ∈ J, a i ≤ k * θ := by
   calc ∑ i ∈ J, a i ≤ ∑ _i ∈ J, θ := sum_le_sum fun i hi => (hJ i hi).le
     _ = k * θ := by rw [sum_const, hJk, nsmul_eq_mul]
  have hsplit : ∑ i ∈ I, a i = ∑ i ∈ I \ J, a i + ∑ i ∈ J, a i := by
   rw [sum_sdiff hJI]
  have hR : (A : ℝ) - k * θ ≤ ∑ i ∈ I \ J, a i := by
   have := hsumA B hB; simp only [a] at hsplit; linarith
  have hcard : #(I \ J) = #I - k := by rw [card_sdiff_of_subset hJI, hJk]
  have hcpos : 0 < #(I \ J) := by omega
  have hcr : ((#(I \ J) : ℕ) : ℝ) = (#I : ℝ) - k := by
   rw [hcard, Nat.cast_sub hk.le]
  have hCS := sum_sq_sub_ge (I \ J) a hcpos
  rw [hcr] at hCS
  have hpos : (0 : ℝ) < #I - k := by
   have : (k : ℝ) < #I := by exact_mod_cast hk
   linarith
  have hsq : ((A : ℝ) - k * θ) ^ 2 ≤ (∑ i ∈ I \ J, a i) ^ 2 :=
   pow_le_pow_left₀ (by linarith) hR 2
  have hJsq : ∑ i ∈ J, (a i ^ 2 - a i) ≥ -(∑ i ∈ J, a i) := by
   rw [sum_sub_distrib]
   have : 0 ≤ ∑ i ∈ J, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
   linarith
  have hX : X B = ∑ i ∈ I \ J, (a i ^ 2 - a i) + ∑ i ∈ J, (a i ^ 2 - a i) := by
   simp only [X, a]; rw [sum_sdiff hJI]
  have hdiv : ((A : ℝ) - k * θ) ^ 2 / (#I - k) ≤ (∑ i ∈ I \ J, a i) ^ 2 / (#I - k) :=
   div_le_div_of_nonneg_right hsq hpos.le
  have := hsumA B hB
  simp only [a] at hsplit
  linarith
 set Bad := 𝔅.filter fun B => ∃ J ⊆ I, #J = k ∧ ∀ i ∈ J, (#(B0 B ∩ V i) : ℝ) < θ
 have hsplitB : ∑ B ∈ 𝔅, X B = ∑ B ∈ Bad, X B + ∑ B ∈ 𝔅.filter (fun B => ¬ ∃ J ⊆ I, #J = k ∧
   ∀ i ∈ J, (#(B0 B ∩ V i) : ℝ) < θ), X B := (sum_filter_add_sum_filter_not _ _ _).symm
 have h1 : ∑ B ∈ Bad, X B ≥ #Bad * (((A : ℝ) - k * θ) ^ 2 / (#I - k) - A) := by
  rw [ge_iff_le, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun B hB => hbad B (mem_filter.mp hB).1 (mem_filter.mp hB).2
 have h2 : ∑ B ∈ 𝔅.filter (fun B => ¬ ∃ J ⊆ I, #J = k ∧ ∀ i ∈ J, (#(B0 B ∩ V i) : ℝ) < θ), X B ≥
   #(𝔅.filter (fun B => ¬ ∃ J ⊆ I, #J = k ∧ ∀ i ∈ J, (#(B0 B ∩ V i) : ℝ) < θ)) *
    ((A : ℝ) ^ 2 / #I - A) := by
  rw [ge_iff_le, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun B hB => hgood B (mem_filter.mp hB).1
 have hcnt : (#Bad : ℝ) + #(𝔅.filter (fun B => ¬ ∃ J ⊆ I, #J = k ∧
   ∀ i ∈ J, (#(B0 B ∩ V i) : ℝ) < θ)) = #𝔅 := by
  exact_mod_cast card_filter_add_card_filter_not _
 set G := 𝔅.filter (fun B => ¬ ∃ J ⊆ I, #J = k ∧ ∀ i ∈ J, (#(B0 B ∩ V i) : ℝ) < θ)
 set Bv : ℝ := ((A : ℝ) - k * θ) ^ 2 / (#I - k) - A
 set g : ℝ := (A : ℝ) ^ 2 / #I - A
 have key : (#Bad : ℝ) * Bv + (#𝔅 - #Bad) * g ≤ ∑ i ∈ I, ((#(V i) : ℝ) ^ 2 - #(V i)) := by
  have hG : (#G : ℝ) = #𝔅 - #Bad := by linarith
  rw [← hG]; linarith
 calc (#Bad : ℝ) * (((A : ℝ) - k * θ) ^ 2 / (#I - k) - (A : ℝ) ^ 2 / #I)
     = (#Bad : ℝ) * Bv + (#𝔅 - #Bad) * g - #𝔅 * g := by simp only [Bv, g]; ring
   _ ≤ _ := by linarith
end DPLemma58
namespace DPLemma59
open Finset
variable {β : Type*} [DecidableEq β]
lemma card_supsets_le {t : ℕ} (r : ℕ) (i j : Fin t) (hij : i ≠ j) :
  #((univ.powersetCard r).filter (fun Q : Finset (Fin t) => i ∈ Q ∧ j ∈ Q)) ≤ (t - 2).choose (r - 2) := by
 have h1 : #((univ \ {i, j} : Finset (Fin t)).powersetCard (r - 2)) = (t - 2).choose (r - 2) := by
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
   card_pair hij]
 rw [← h1]
 refine card_le_card_of_injOn (fun Q => Q \ {i, j}) ?_ ?_
 · intro Q hQ
   rw [mem_coe, mem_filter, mem_powersetCard] at hQ
   rw [mem_coe, mem_powersetCard]
   refine ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, ?_⟩
   have hsub : ({i, j} : Finset (Fin t)) ⊆ Q := by
    intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
    · exact hQ.2.1
    · exact hQ.2.2
   rw [card_sdiff_of_subset hsub, card_pair hij, hQ.1.2]
 · intro Q hQ Q' hQ' h
   rw [mem_coe, mem_filter] at hQ hQ'
   have hs : ∀ Q : Finset (Fin t), i ∈ Q → j ∈ Q → Q = (Q \ {i, j}) ∪ {i, j} := by
    intro Q hi hj
    rw [sdiff_union_of_subset]
    intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
    · exact hi
    · exact hj
   rw [hs Q hQ.2.1 hQ.2.2, hs Q' hQ'.2.1 hQ'.2.2]
   simp only at h
   rw [h]
theorem claim1 (t r k : ℕ) (Irr : Finset (Fin t × Fin t)) (𝔅 : Finset β)
  (nice : β → Finset (Fin t)) (hk : ∀ B ∈ 𝔅, k ≤ #(nice B)) (f : ℝ) (hf0 : 0 ≤ f)
  (hf : f * (t.choose r) + #Irr * ((t - 2).choose (r - 2)) < k.choose r) (h𝔅 : 0 < #𝔅) :
  ∃ Q : Finset (Fin t), #Q = r ∧ (∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (i, j) ∉ Irr) ∧
   f * #𝔅 ≤ #(𝔅.filter fun B => Q ⊆ nice B) := by
 classical
 set P : Finset (Finset (Fin t)) := univ.powersetCard r with hP
 set cnt : Finset (Fin t) → ℕ := fun Q => #(𝔅.filter fun B => Q ⊆ nice B) with hcnt
 have hdc : ∑ Q ∈ P, cnt Q = ∑ B ∈ 𝔅, (#(nice B)).choose r := by
  simp only [hcnt, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← card_powersetCard, ← card_filter]
  congr 1
  ext Q
  simp only [hP, mem_filter, mem_powersetCard, subset_univ, true_and]
  tauto
 have hlow : #𝔅 * k.choose r ≤ ∑ Q ∈ P, cnt Q := by
  rw [hdc]
  calc #𝔅 * k.choose r = ∑ _B ∈ 𝔅, k.choose r := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := sum_le_sum fun B hB => Nat.choose_le_choose r (hk B hB)
 by_contra hcon
 push_neg at hcon
 set bad : Finset (Finset (Fin t)) :=
  P.filter fun Q => ∃ ij ∈ Irr, ij.1 ≠ ij.2 ∧ ij.1 ∈ Q ∧ ij.2 ∈ Q with hbad
 have hbadc : #bad ≤ #Irr * (t - 2).choose (r - 2) := by
  have h1 : bad ⊆ (Irr.filter fun ij => ij.1 ≠ ij.2).biUnion
    (fun ij => P.filter fun Q => ij.1 ∈ Q ∧ ij.2 ∈ Q) := by
   intro Q hQ
   obtain ⟨hQP, ij, hij, hne, h1, h2⟩ := mem_filter.mp hQ
   exact mem_biUnion.mpr ⟨ij, mem_filter.mpr ⟨hij, hne⟩, mem_filter.mpr ⟨hQP, h1, h2⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  calc ∑ ij ∈ Irr.filter (fun ij => ij.1 ≠ ij.2), #(P.filter fun Q => ij.1 ∈ Q ∧ ij.2 ∈ Q)
      ≤ ∑ _ij ∈ Irr.filter (fun ij => ij.1 ≠ ij.2), (t - 2).choose (r - 2) :=
        sum_le_sum fun ij hij => card_supsets_le r ij.1 ij.2 (mem_filter.mp hij).2
    _ ≤ #Irr * (t - 2).choose (r - 2) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_le _ _)
 have hgood : ∀ Q ∈ P \ bad, (cnt Q : ℝ) < f * #𝔅 := by
  intro Q hQ
  obtain ⟨hQP, hQb⟩ := mem_sdiff.mp hQ
  refine hcon Q (mem_powersetCard.mp hQP).2 (fun i hi j hj hij hIrr => hQb ?_)
  exact mem_filter.mpr ⟨hQP, (i, j), hIrr, hij, hi, hj⟩
 have hcntle : ∀ Q, cnt Q ≤ #𝔅 := fun Q => card_filter_le _ _
 have hsplit : (∑ Q ∈ P, cnt Q : ℝ) = ∑ Q ∈ P \ bad, (cnt Q : ℝ) + ∑ Q ∈ bad, (cnt Q : ℝ) := by
  rw [← sum_sdiff (show bad ⊆ P from filter_subset _ _)]
 have hg : ∑ Q ∈ P \ bad, (cnt Q : ℝ) ≤ #(P \ bad) * (f * #𝔅) := by
  calc ∑ Q ∈ P \ bad, (cnt Q : ℝ) ≤ ∑ _Q ∈ P \ bad, f * #𝔅 := sum_le_sum fun Q hQ => (hgood Q hQ).le
    _ = #(P \ bad) * (f * #𝔅) := by rw [sum_const, nsmul_eq_mul]
 have hbd : ∑ Q ∈ bad, (cnt Q : ℝ) ≤ #bad * (#𝔅 : ℝ) := by
  calc ∑ Q ∈ bad, (cnt Q : ℝ) ≤ ∑ _Q ∈ bad, (#𝔅 : ℝ) := sum_le_sum fun Q _ => by exact_mod_cast hcntle Q
    _ = #bad * (#𝔅 : ℝ) := by rw [sum_const, nsmul_eq_mul]
 have hPc : #(P \ bad) ≤ t.choose r := by
  refine (card_le_card (sdiff_subset : P \ bad ⊆ P)).trans (le_of_eq ?_)
  rw [hP, card_powersetCard, card_univ, Fintype.card_fin]
 have hB0 : (0 : ℝ) < #𝔅 := by exact_mod_cast h𝔅
 have hlowR : (#𝔅 : ℝ) * k.choose r ≤ ∑ Q ∈ P, (cnt Q : ℝ) := by exact_mod_cast hlow
 have hbadR : (#bad : ℝ) ≤ #Irr * (t - 2).choose (r - 2) := by exact_mod_cast hbadc
 have hPcR : (#(P \ bad) : ℝ) ≤ t.choose r := by exact_mod_cast hPc
 have hfB : 0 ≤ f * #𝔅 := mul_nonneg hf0 hB0.le
 have e1 : (#(P \ bad) : ℝ) * (f * #𝔅) ≤ t.choose r * (f * #𝔅) :=
  mul_le_mul_of_nonneg_right hPcR hfB
 have e2 : (#bad : ℝ) * #𝔅 ≤ #Irr * (t - 2).choose (r - 2) * #𝔅 :=
  mul_le_mul_of_nonneg_right hbadR hB0.le
 have e3 : (f * (t.choose r) + #Irr * ((t - 2).choose (r - 2))) * #𝔅 < k.choose r * #𝔅 :=
  mul_lt_mul_of_pos_right hf hB0
 have e4 : (t.choose r : ℝ) * (f * #𝔅) + #Irr * (t - 2).choose (r - 2) * #𝔅 =
   (f * (t.choose r) + #Irr * ((t - 2).choose (r - 2))) * #𝔅 := by ring
 have e5 : (#𝔅 : ℝ) * k.choose r = k.choose r * #𝔅 := by ring
 linarith
end DPLemma59
namespace DPHoeff
open Finset MeasureTheory ProbabilityTheory
theorem fin_hoeffding {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
  (hw1 : ∑ i, w i = 1) (X : ι → ℝ) (a b : ℝ) (hX : ∀ i, a ≤ X i ∧ X i ≤ b) (t : ℝ) :
  ∑ i, w i * Real.exp (t * (X i - ∑ j, w j * X j)) ≤ Real.exp ((b - a) ^ 2 * t ^ 2 / 8) := by
 letI : MeasurableSpace ι := ⊤
 have hsum : ∑ i, ENNReal.ofReal (w i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i), hw1, ENNReal.ofReal_one]
 set p := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) hsum with hp
 have hpw : ∀ i, (p i).toReal = w i := fun i => by
  rw [hp, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 i)]
 have hint : ∀ f : ι → ℝ, ∫ i, f i ∂p.toMeasure = ∑ i, w i * f i := by
  intro f
  rw [PMF.integral_eq_sum]
  simp only [hpw, smul_eq_mul]
 have hm : AEMeasurable X p.toMeasure := measurable_from_top.aemeasurable
 have hb : ∀ᵐ i ∂p.toMeasure, X i ∈ Set.Icc a b := Filter.Eventually.of_forall fun i => hX i
 have h := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le t
 unfold mgf at h
 rw [hint X, hint] at h
 have hc : (((‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ) = (b - a) ^ 2 / 4 := by
  push_cast
  rw [Real.norm_eq_abs, div_pow, sq_abs]
  ring
 rw [hc] at h
 convert h using 2
 ring
theorem fin_hoeffding_set {γ : Type*} (A : Finset γ) (w : γ → ℝ) (hw0 : ∀ x ∈ A, 0 ≤ w x)
  (hw1 : ∑ x ∈ A, w x = 1) (X : γ → ℝ) (a b : ℝ) (hX : ∀ x ∈ A, a ≤ X x ∧ X x ≤ b) (t : ℝ) :
  ∑ x ∈ A, w x * Real.exp (t * (X x - ∑ y ∈ A, w y * X y)) ≤ Real.exp ((b - a) ^ 2 * t ^ 2 / 8) := by
 have h := fin_hoeffding (ι := A) (fun i => w i.1) (fun i => hw0 i.1 i.2)
  (by rw [sum_coe_sort A w]; exact hw1) (fun i => X i.1) a b (fun i => hX i.1 i.2) t
 rw [sum_coe_sort A (fun y => w y * X y)] at h
 rw [← sum_coe_sort A (fun x => w x * Real.exp (t * (X x - ∑ y ∈ A, w y * X y)))]
 exact h
end DPHoeff
namespace DPCouple
open Finset DPChernoff
variable {β : Type*} [DecidableEq β] {ι : Type*} [DecidableEq ι]
lemma card_split (I : Finset ι) (E : ι → Finset β)
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) (𝒮 : Finset ι) (h𝒮 : 𝒮 ⊆ I)
  (F : Finset β) (hF : F ⊆ 𝒮.biUnion E) (T : Finset β) :
  ∑ i ∈ 𝒮, #(T ∩ E i ∩ F) = #(T ∩ F) := by
 have hpd : (𝒮 : Set ι).PairwiseDisjoint (fun i => T ∩ E i ∩ F) := by
  intro i hi j hj hij
  simp only [Function.onFun]
  exact disjoint_of_subset_left (inter_subset_left.trans inter_subset_right)
   (disjoint_of_subset_right (inter_subset_left.trans inter_subset_right)
    (hdisj i (h𝒮 hi) j (h𝒮 hj) hij))
 rw [← card_biUnion hpd]
 congr 1
 ext e
 simp only [mem_biUnion, mem_inter]
 constructor
 · rintro ⟨i, -, ⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
 · rintro ⟨h1, h3⟩
   obtain ⟨i, hi, he⟩ := mem_biUnion.mp (hF h3)
   exact ⟨i, hi, ⟨h1, he⟩, h3⟩
end DPCouple
namespace DP522
open Finset
theorem claim4 {ι V : Type*} [DecidableEq V] (P : ι → Finset V) (I : Finset ι) (X : Finset V)
  (hX : X ⊆ I.biUnion P) (m : ℕ) (hm : ∀ k ∈ I, #(P k) ≤ m) {β : ℝ} (hβ : 0 ≤ β)
  (hbig : 2 * β * #I * m < #X) :
  β * #I ≤ #(I.filter fun k => β * m ≤ (#(P k ∩ X) : ℝ)) := by
 classical
 by_contra hlt
 push_neg at hlt
 have h1 : (#X : ℝ) ≤ ∑ k ∈ I, (#(P k ∩ X) : ℝ) := by
  have hsub : X ⊆ I.biUnion fun k => P k ∩ X := by
   intro x hx
   obtain ⟨k, hk, hxk⟩ := mem_biUnion.mp (hX hx)
   exact mem_biUnion.mpr ⟨k, hk, mem_inter.mpr ⟨hxk, hx⟩⟩
  have := (card_le_card hsub).trans card_biUnion_le
  exact_mod_cast this
 have h2 : ∑ k ∈ I, (#(P k ∩ X) : ℝ) ≤
   ∑ k ∈ I, ((if β * m ≤ (#(P k ∩ X) : ℝ) then (m : ℝ) else 0) + β * m) := by
  refine sum_le_sum fun k hk => ?_
  have hle : (#(P k ∩ X) : ℝ) ≤ m := by
   exact_mod_cast (card_le_card inter_subset_left).trans (hm k hk)
  split_ifs with h
  · have : 0 ≤ β * (m : ℝ) := by positivity
    linarith
  · push_neg at h; linarith
 rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h2
 have h3 : (#(I.filter fun k => β * m ≤ (#(P k ∩ X) : ℝ)) : ℝ) * m ≤ β * #I * m :=
  mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg m)
 nlinarith
end DP522
namespace DP522
open Finset
theorem claim5 {V : Type*} [DecidableEq V] (W : Finset (Finset V)) (Vk : Finset V) {θ b : ℝ}
  (hθ : 0 ≤ θ) (hb : b ≤ (#((W.biUnion id) ∩ Vk) : ℝ)) (hsmall : #W * θ ≤ b / 2) :
  b / 2 ≤ (#(((W.filter fun I => θ ≤ (#(I ∩ Vk) : ℝ)).biUnion id) ∩ Vk) : ℝ) := by
 classical
 set Wl := W.filter fun I => θ ≤ (#(I ∩ Vk) : ℝ)
 set Ws := W.filter fun I => ¬ θ ≤ (#(I ∩ Vk) : ℝ)
 have hsub : (W.biUnion id) ∩ Vk ⊆ ((Wl.biUnion id) ∩ Vk) ∪ Ws.biUnion fun I => I ∩ Vk := by
  intro x hx
  obtain ⟨hxW, hxV⟩ := mem_inter.mp hx
  obtain ⟨I, hI, hxI⟩ := mem_biUnion.mp hxW
  by_cases h : θ ≤ (#(I ∩ Vk) : ℝ)
  · exact mem_union_left _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨I, mem_filter.mpr ⟨hI, h⟩, hxI⟩, hxV⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨I, mem_filter.mpr ⟨hI, h⟩, mem_inter.mpr ⟨hxI, hxV⟩⟩)
 have h1 := (card_le_card hsub).trans (card_union_le _ _)
 have h2 : (#(Ws.biUnion fun I => I ∩ Vk) : ℝ) ≤ #W * θ := by
  have h3 : (#(Ws.biUnion fun I => I ∩ Vk) : ℝ) ≤ ∑ I ∈ Ws, (#(I ∩ Vk) : ℝ) := by
   exact_mod_cast card_biUnion_le
  have h4 : ∑ I ∈ Ws, (#(I ∩ Vk) : ℝ) ≤ ∑ _I ∈ Ws, θ :=
   sum_le_sum fun I hI => (lt_of_not_ge (mem_filter.mp hI).2).le
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 : (#Ws : ℝ) * θ ≤ #W * θ :=
   mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) hθ
  linarith
 have h1R : (#((W.biUnion id) ∩ Vk) : ℝ) ≤
   (#((Wl.biUnion id) ∩ Vk) : ℝ) + #(Ws.biUnion fun I => I ∩ Vk) := by exact_mod_cast h1
 linarith
end DP522
namespace DP522
open Finset Fintype
lemma card_pair_fix {ι : Type*} [DecidableEq ι] (I : Finset ι) (a b : Fin 21) (hab : a ≠ b)
  {k l : ι} (hk : k ∈ I) (hl : l ∈ I) :
  #((piFinset fun _ : Fin 21 => I).filter (fun τ => τ a = k ∧ τ b = l)) = #I ^ 19 := by
 have h1 : (piFinset fun _ : Fin 21 => I).filter (fun τ => τ a = k ∧ τ b = l) =
   ((piFinset fun _ : Fin 21 => I).filter (fun τ => τ a = k)).filter (fun τ => τ b = l) := by
  rw [filter_filter]
 have h3 : ((piFinset fun _ : Fin 21 => I).filter fun τ => τ a = k) =
   piFinset (Function.update (fun _ : Fin 21 => I) a {k}) := by
  convert (piFinset_update_singleton_eq_filter_piFinset_eq (fun _ : Fin 21 => I) a hk).symm
 rw [h1, h3]
 have hl' : l ∈ Function.update (fun _ : Fin 21 => I) a {k} b := by
  rw [Function.update_of_ne hab.symm]; exact hl
 rw [card_filter_piFinset_eq_of_mem _ _ hl']
 have h2 : ∀ j, #(Function.update (fun _ : Fin 21 => I) a {k} j) =
   Function.update (fun _ : Fin 21 => #I) a 1 j := by
  intro j
  by_cases hj : j = a
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
 simp_rw [h2]
 have ha : a ∈ univ.erase b := mem_erase.mpr ⟨hab, mem_univ _⟩
 rw [prod_update_of_mem ha, one_mul, prod_const]
 congr 1
 rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha), card_erase_of_mem (mem_univ _), card_univ,
  Fintype.card_fin, card_singleton]
lemma card_pair_in {ι : Type*} [DecidableEq ι] (I : Finset ι) (a b : Fin 21) (hab : a ≠ b)
  (Q : Finset (ι × ι)) (hQ : Q ⊆ I ×ˢ I) :
  #((piFinset fun _ : Fin 21 => I).filter (fun τ => (τ a, τ b) ∈ Q)) ≤ #Q * #I ^ 19 := by
 have hsub : (piFinset fun _ : Fin 21 => I).filter (fun τ => (τ a, τ b) ∈ Q) ⊆
   Q.biUnion fun kl => (piFinset fun _ : Fin 21 => I).filter (fun τ => τ a = kl.1 ∧ τ b = kl.2) := by
  intro τ hτ
  obtain ⟨h1, h2⟩ := mem_filter.mp hτ
  exact mem_biUnion.mpr ⟨_, h2, mem_filter.mpr ⟨h1, rfl, rfl⟩⟩
 refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
 rw [sum_congr rfl fun kl hkl => card_pair_fix I a b hab (mem_product.mp (hQ hkl)).1
  (mem_product.mp (hQ hkl)).2, sum_const, smul_eq_mul]
end DP522
namespace DP522
open Finset Fintype
set_option maxHeartbeats 4000000 in
theorem claim6 {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (Z : Finset κ)
  (good : κ → Fin 21 → ι → Prop) [∀ i a, DecidablePred (good i a)]
  (irr : ι → ι → Prop) [DecidableRel irr] {β ε : ℝ} (hβ : 0 < β)
  (hgood : ∀ i ∈ Z, ∀ a, β * #I ≤ #(I.filter (good i a)))
  (hirr : (#((I ×ˢ I).filter fun p => irr p.1 p.2 ∨ p.1 = p.2) : ℝ) ≤ ε * #I ^ 2)
  (hsmall : 441 * ε ≤ β ^ 21 / 2) (hZ : Z.Nonempty) (hI : 0 < #I) :
  ∃ τ : Fin 21 → ι, (∀ a, τ a ∈ I) ∧ (∀ a b, a ≠ b → ¬ irr (τ a) (τ b) ∧ τ a ≠ τ b) ∧
   β ^ 21 / 2 * #Z ≤ #(Z.filter fun i => ∀ a, good i a (τ a)) := by
 classical
 set t := #I with ht
 set Tup := piFinset fun _ : Fin 21 => I with hTup
 set Q := (I ×ˢ I).filter fun p => irr p.1 p.2 ∨ p.1 = p.2 with hQ
 set BadT := Tup.filter fun τ => ∃ ab ∈ (univ ×ˢ univ : Finset (Fin 21 × Fin 21)).filter
  (fun ab => ab.1 ≠ ab.2), (τ ab.1, τ ab.2) ∈ Q with hBadT
 have htR : (0 : ℝ) < t := by exact_mod_cast hI
 have hBad : (#BadT : ℝ) ≤ 441 * ε * (t : ℝ) ^ 21 := by
  have hsub : BadT ⊆ ((univ ×ˢ univ : Finset (Fin 21 × Fin 21)).filter (fun ab => ab.1 ≠ ab.2)).biUnion
    fun ab => Tup.filter (fun τ => (τ ab.1, τ ab.2) ∈ Q) := by
   intro τ hτ
   obtain ⟨h1, ab, hab, h2⟩ := mem_filter.mp hτ
   exact mem_biUnion.mpr ⟨ab, hab, mem_filter.mpr ⟨h1, h2⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∑ ab ∈ (univ ×ˢ univ : Finset (Fin 21 × Fin 21)).filter (fun ab => ab.1 ≠ ab.2),
    #(Tup.filter (fun τ => (τ ab.1, τ ab.2) ∈ Q)) ≤
    ∑ _ab ∈ (univ ×ˢ univ : Finset (Fin 21 × Fin 21)).filter (fun ab => ab.1 ≠ ab.2), #Q * t ^ 19 :=
   sum_le_sum fun ab hab => card_pair_in I ab.1 ab.2 (mem_filter.mp hab).2 Q (filter_subset _ _)
  rw [sum_const, smul_eq_mul] at h2
  have h3 : #((univ ×ˢ univ : Finset (Fin 21 × Fin 21)).filter (fun ab => ab.1 ≠ ab.2)) ≤ 441 := by
   refine (card_le_card (filter_subset _ _)).trans ?_
   rw [card_product, card_univ, Fintype.card_fin]
  have h4 : #BadT ≤ 441 * (#Q * t ^ 19) := h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
  have h5 : (#BadT : ℝ) ≤ 441 * (#Q * (t : ℝ) ^ 19) := by exact_mod_cast h4
  have h6 : (#Q : ℝ) * (t : ℝ) ^ 19 ≤ ε * (t : ℝ) ^ 2 * (t : ℝ) ^ 19 :=
   mul_le_mul_of_nonneg_right hirr (by positivity)
  have h7 : ε * (t : ℝ) ^ 2 * (t : ℝ) ^ 19 = ε * (t : ℝ) ^ 21 := by ring
  rw [h7] at h6
  linarith
 set GoodT : κ → Finset (Fin 21 → ι) := fun i => piFinset fun a => I.filter (good i a) with hGoodT
 have hGood : ∀ i ∈ Z, (β * t) ^ 21 ≤ (#(GoodT i) : ℝ) := by
  intro i hi
  rw [hGoodT, card_piFinset]
  push_cast
  have e : (β * t) ^ 21 = ∏ _a : Fin 21, (β * (t : ℝ)) := by
   rw [prod_const, card_univ, Fintype.card_fin]
  rw [e]
  exact prod_le_prod (fun _ _ => by positivity) fun a _ => hgood i hi a
 have hGT : ∀ i, GoodT i ⊆ Tup := by
  intro i τ hτ
  rw [mem_piFinset] at hτ ⊢
  exact fun a => (mem_filter.mp (hτ a)).1
 set Gd := Tup \ BadT with hGd
 have hdc : ∑ i ∈ Z, (#(GoodT i \ BadT) : ℝ) =
   ∑ τ ∈ Gd, (#(Z.filter fun i => τ ∈ GoodT i) : ℝ) := by
  have e1 : ∀ i ∈ Z, (#(GoodT i \ BadT) : ℝ) = ∑ τ ∈ Gd, if τ ∈ GoodT i then (1 : ℝ) else 0 := by
   intro i _
   rw [sum_boole]
   congr 2
   ext τ
   simp only [mem_filter, mem_sdiff, hGd]
   constructor
   · rintro ⟨h1, h2⟩; exact ⟨⟨hGT i h1, h2⟩, h1⟩
   · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  rw [sum_congr rfl e1, sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_boole]
 have hlow : ∀ i ∈ Z, β ^ 21 / 2 * (t : ℝ) ^ 21 ≤ (#(GoodT i \ BadT) : ℝ) := by
  intro i hi
  have h1 : (#(GoodT i) : ℝ) - #BadT ≤ #(GoodT i \ BadT) := by
   have := le_card_sdiff BadT (GoodT i)
   have h' : (#(GoodT i) : ℝ) ≤ #(GoodT i \ BadT) + #BadT := by
    have := card_le_card_sdiff_add_card (s := GoodT i) (t := BadT)
    exact_mod_cast this
   linarith
  have h2 := hGood i hi
  have h3 : (β * t) ^ 21 = β ^ 21 * (t : ℝ) ^ 21 := by ring
  have h4 : 441 * ε * (t : ℝ) ^ 21 ≤ β ^ 21 / 2 * (t : ℝ) ^ 21 :=
   mul_le_mul_of_nonneg_right hsmall (by positivity)
  rw [h3] at h2
  linarith
 have hTupc : (#Gd : ℝ) ≤ (t : ℝ) ^ 21 := by
  have : #Gd ≤ #Tup := card_le_card sdiff_subset
  rw [hTup, card_piFinset, prod_const, card_univ, Fintype.card_fin] at this
  exact_mod_cast this
 by_contra hno
 push_neg at hno
 have hlt : ∀ τ ∈ Gd, (#(Z.filter fun i => τ ∈ GoodT i) : ℝ) < β ^ 21 / 2 * #Z := by
  intro τ hτ
  obtain ⟨hτT, hτB⟩ := mem_sdiff.mp hτ
  have hτI : ∀ a, τ a ∈ I := fun a => (mem_piFinset.mp hτT) a
  have hreg : ∀ a b, a ≠ b → ¬ irr (τ a) (τ b) ∧ τ a ≠ τ b := by
   intro a b hab
   by_contra hc
   apply hτB
   refine mem_filter.mpr ⟨hτT, (a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hab⟩, ?_⟩
   refine mem_filter.mpr ⟨mem_product.mpr ⟨hτI a, hτI b⟩, ?_⟩
   by_contra hc'
   push_neg at hc'
   exact hc ⟨hc'.1, hc'.2⟩
  have := hno τ hτI hreg
  have e : (Z.filter fun i => τ ∈ GoodT i) = Z.filter fun i => ∀ a, good i a (τ a) := by
   ext i
   simp only [mem_filter, hGoodT, mem_piFinset]
   constructor
   · rintro ⟨h1, h2⟩; exact ⟨h1, fun a => (h2 a).2⟩
   · rintro ⟨h1, h2⟩; exact ⟨h1, fun a => ⟨hτI a, h2 a⟩⟩
  rw [e]; exact this
 have hZpos : (0 : ℝ) < #Z := by exact_mod_cast hZ.card_pos
 have hL : β ^ 21 / 2 * (t : ℝ) ^ 21 * #Z ≤ ∑ i ∈ Z, (#(GoodT i \ BadT) : ℝ) := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum hlow
 rw [hdc] at hL
 have hpos : 0 < β ^ 21 / 2 * (t : ℝ) ^ 21 * #Z := by positivity
 rcases Gd.eq_empty_or_nonempty with hE | hNE
 · rw [hE, Finset.sum_empty] at hL; linarith
 · have h1 := sum_lt_sum_of_nonempty hNE hlt
   rw [sum_const, nsmul_eq_mul] at h1
   have h2 : (#Gd : ℝ) * (β ^ 21 / 2 * #Z) ≤ (t : ℝ) ^ 21 * (β ^ 21 / 2 * #Z) :=
    mul_le_mul_of_nonneg_right hTupc (by positivity)
   linarith
end DP522
namespace DPWeighted
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
lemma exp_neg_le_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) ≤ 1 - x / 2 := by
 have h := Real.add_one_le_exp x
 have hpos : 0 < 1 + x := by linarith
 rw [Real.exp_neg]
 rw [inv_le_comm₀ (Real.exp_pos x) (by linarith)]
 have : (1 - x / 2)⁻¹ ≤ 1 + x := by
  rw [inv_le_comm₀ (by linarith) hpos]
  rw [le_sub_iff_add_le, ← sub_nonneg]
  have e : (1 + x)⁻¹ = 1 / (1 + x) := by ring
  rw [e]
  have : 1 / (1 + x) ≤ 1 - x / 2 := by
   rw [div_le_iff₀ hpos]; nlinarith
  linarith
 linarith
end DPWeighted
namespace DPBlow
open Finset DPChernoff
variable {V : Type*} [DecidableEq V] {n : ℕ}
lemma sum_inter_blocks (b : Fin n → Finset V) (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c))
  (U : Finset V) (hU : U ⊆ univ.biUnion b) : ∑ a, (#(U ∩ b a) : ℝ) = #U := by
 have hpd : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fun a => U ∩ b a :=
  fun a _ c _ hac => disjoint_of_subset_left inter_subset_right
   (disjoint_of_subset_right inter_subset_right (hbd a c hac))
 have h1 := card_biUnion hpd
 have h2 : univ.biUnion (fun a => U ∩ b a) = U := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_inter]
  constructor
  · rintro ⟨a, hx, _⟩; exact hx
  · intro hx
    obtain ⟨a, _, hxa⟩ := mem_biUnion.mp (hU hx)
    exact ⟨a, hx, hxa⟩
 rw [h2] at h1
 exact_mod_cast h1.symm
end DPBlow
namespace DPBlow
open Finset
variable {V : Type*} [DecidableEq V] {n : ℕ}
lemma D_disj (b : Fin n → Finset V) (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c)) (Ua Ub : Finset V)
  {j h j' h' : Fin n} (hne : (j, h) ≠ (j', h')) :
  Disjoint ((Ua ∩ b j) ×ˢ (Ub ∩ b h)) ((Ua ∩ b j') ×ˢ (Ub ∩ b h')) := by
 rw [Finset.disjoint_left]
 intro uv h1 h2
 obtain ⟨hu, hv⟩ := mem_product.mp h1
 obtain ⟨hu', hv'⟩ := mem_product.mp h2
 have hj : j = j' := by
  by_contra hc
  exact Finset.disjoint_left.mp (hbd j j' hc) (mem_inter.mp hu).2 (mem_inter.mp hu').2
 have hh : h = h' := by
  by_contra hc
  exact Finset.disjoint_left.mp (hbd h h' hc) (mem_inter.mp hv).2 (mem_inter.mp hv').2
 exact hne (by rw [hj, hh])
end DPBlow
namespace DP522
open Finset
theorem select21 {V κ : Type*} [DecidableEq V] (F : Finset (Finset V)) (m : ℕ)
  (hFm : ∀ x ∈ F, #x = m) (irr : Finset V → Finset V → Prop) [DecidableRel irr] {β ε : ℝ}
  (hβ : 0 < β) (hirr : (#((F ×ˢ F).filter fun p => irr p.1 p.2 ∨ p.1 = p.2) : ℝ) ≤ ε * #F ^ 2)
  (hsmall : 441 * ε ≤ β ^ 21 / 2) (Z : Finset κ) (hZ : Z.Nonempty) (hF : 0 < #F)
  (X : κ → Fin 21 → Finset V) (hX : ∀ i ∈ Z, ∀ a, X i a ⊆ F.biUnion id)
  (hXbig : ∀ i ∈ Z, ∀ a, 2 * β * #F * m < #(X i a)) :
  ∃ τ : Fin 21 → Finset V, (∀ a, τ a ∈ F) ∧ (∀ a b, a ≠ b → ¬ irr (τ a) (τ b) ∧ τ a ≠ τ b) ∧
   β ^ 21 / 2 * #Z ≤ #(Z.filter fun i => ∀ a, β * m ≤ (#(τ a ∩ X i a) : ℝ)) := by
 classical
 have hgood : ∀ i ∈ Z, ∀ a, β * #F ≤ #(F.filter fun k => β * m ≤ (#(k ∩ X i a) : ℝ)) := by
  intro i hi a
  have := claim4 id F (X i a) (hX i hi a) m (fun k hk => (hFm k hk).le) hβ.le (hXbig i hi a)
  simpa using this
 exact claim6 F Z (fun i a k => β * m ≤ (#(k ∩ X i a) : ℝ)) irr hβ hgood hirr hsmall hZ hF
end DP522
namespace DPBlow
open Finset
theorem mult_sum {α ι : Type*} (Z : Finset ι) (X : Finset α) (P : α → Prop) [DecidablePred P]
  (Q : ι → α → Prop) [∀ i, DecidablePred (Q i)] (k : ℕ)
  (hmult : ∀ x ∈ X, P x → #(Z.filter fun i => Q i x) ≤ k) :
  ∑ i ∈ Z, #(X.filter fun x => P x ∧ Q i x) ≤ k * #(X.filter P) := by
 classical
 have h1 : ∑ i ∈ Z, #(X.filter fun x => P x ∧ Q i x) =
   ∑ x ∈ X.filter P, #(Z.filter fun i => Q i x) := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : P x <;> simp [hx]
 rw [h1]
 calc ∑ x ∈ X.filter P, #(Z.filter fun i => Q i x) ≤ ∑ _x ∈ X.filter P, k :=
       sum_le_sum fun x hx => hmult x (mem_filter.mp hx).1 (mem_filter.mp hx).2
   _ = k * #(X.filter P) := by rw [sum_const, smul_eq_mul, mul_comm]
end DPBlow
namespace DPBlow
open Finset
variable {V : Type*} [DecidableEq V] {n : ℕ}
lemma pieces_half (R : SimpleGraph V) [DecidableRel R.Adj] (Pa Pb : Finset (Finset V))
  (hPa : ∀ I ∈ Pa, ∀ I' ∈ Pa, I ≠ I' → Disjoint I I')
  (hPb : ∀ I ∈ Pb, ∀ I' ∈ Pb, I ≠ I' → Disjoint I I')
  (hhalf : ∀ I ∈ Pa, ∀ I' ∈ Pb, #I * #I' ≤ 2 * #((I ×ˢ I').filter fun uv => R.Adj uv.1 uv.2)) :
  #(Pa.biUnion id) * #(Pb.biUnion id) ≤
   2 * #((Pa.biUnion id ×ˢ Pb.biUnion id).filter fun uv => R.Adj uv.1 uv.2) := by
 have ha := card_biUnion (s := Pa) (t := id) fun I hI I' hI' h => hPa I hI I' hI' h
 have hb := card_biUnion (s := Pb) (t := id) fun I hI I' hI' h => hPb I hI I' hI' h
 have hpd : ((Pa ×ˢ Pb : Finset (Finset V × Finset V)) : Set (Finset V × Finset V)).PairwiseDisjoint
   fun q => (q.1 ×ˢ q.2).filter fun uv => R.Adj uv.1 uv.2 := by
  intro q hq q' hq' hne
  obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hq)
  obtain ⟨h1', h2'⟩ := mem_product.mp (mem_coe.mp hq')
  simp only [Function.onFun]
  refine disjoint_filter_filter ?_
  rw [Finset.disjoint_left]
  intro uv hu hu'
  obtain ⟨a1, a2⟩ := mem_product.mp hu
  obtain ⟨b1, b2⟩ := mem_product.mp hu'
  apply hne
  refine Prod.ext ?_ ?_
  · by_contra hc; exact Finset.disjoint_left.mp (hPa _ h1 _ h1' hc) a1 b1
  · by_contra hc; exact Finset.disjoint_left.mp (hPb _ h2 _ h2' hc) a2 b2
 have hsub : (Pa ×ˢ Pb).biUnion (fun q => (q.1 ×ˢ q.2).filter fun uv => R.Adj uv.1 uv.2) ⊆
   (Pa.biUnion id ×ˢ Pb.biUnion id).filter fun uv => R.Adj uv.1 uv.2 := by
  intro uv huv
  obtain ⟨q, hq, hx⟩ := mem_biUnion.mp huv
  obtain ⟨h1, h2⟩ := mem_product.mp hq
  obtain ⟨h3, h4⟩ := mem_filter.mp hx
  obtain ⟨h5, h6⟩ := mem_product.mp h3
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨q.1, h1, h5⟩,
   mem_biUnion.mpr ⟨q.2, h2, h6⟩⟩, h4⟩
 have hc := card_le_card hsub
 rw [card_biUnion hpd] at hc
 have hs : ∑ q ∈ Pa ×ˢ Pb, #q.1 * #q.2 ≤
   ∑ q ∈ Pa ×ˢ Pb, 2 * #((q.1 ×ˢ q.2).filter fun uv => R.Adj uv.1 uv.2) :=
  sum_le_sum fun q hq => hhalf _ (mem_product.mp hq).1 _ (mem_product.mp hq).2
 rw [← mul_sum] at hs
 rw [ha, hb, sum_mul_sum, ← sum_product']
 simp only [id]
 omega
end DPBlow
namespace DPBlow
open Finset
theorem kst_numerics (s K : ℕ) : ∃ g₀ : ℕ, ∀ g, g₀ ≤ g → ∃ m' : ℕ, 0 < m'.choose s ∧
  ∀ x y : ℕ, g ≤ x → x ≤ K * g → g ≤ y →
   2 * ((s - 1) * x.choose s * x + y * m' * m'.choose s) ≤ x * y * m'.choose s := by
 refine ⟨8 * s + 8 + 4 * s * (8 * K) ^ s, fun g hg => ⟨g / 4, ?_, ?_⟩⟩
 · have : s ≤ g / 4 := by
    have : 8 * s + 8 ≤ g := le_trans (Nat.le_add_right _ _) hg
    omega
   exact Nat.choose_pos this
 intro x y hx hxK hy
 set M := g / 4 with hM
 have hg8 : 8 * s + 8 ≤ g := le_trans (Nat.le_add_right _ _) hg
 have hg4 : 4 * s * (8 * K) ^ s ≤ g := le_trans (Nat.le_add_left _ _) hg
 have h4M : 4 * M ≤ x := by omega
 have hgM : g ≤ 8 * (M + 1 - s) := by omega
 have hx8 : x ≤ 8 * K * (M + 1 - s) := by
  calc x ≤ K * g := hxK
    _ ≤ K * (8 * (M + 1 - s)) := Nat.mul_le_mul_left _ hgM
    _ = 8 * K * (M + 1 - s) := by ring
 have hdesc : x.descFactorial s ≤ (8 * K) ^ s * M.descFactorial s := by
  calc x.descFactorial s ≤ x ^ s := Nat.descFactorial_le_pow x s
    _ ≤ (8 * K * (M + 1 - s)) ^ s := Nat.pow_le_pow_left hx8 s
    _ = (8 * K) ^ s * (M + 1 - s) ^ s := by rw [mul_pow]
    _ ≤ (8 * K) ^ s * M.descFactorial s :=
        Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial M s)
 have hch : x.choose s ≤ (8 * K) ^ s * M.choose s := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have : s.factorial * x.choose s ≤ s.factorial * ((8 * K) ^ s * M.choose s) := by
   calc _ ≤ _ := hdesc
     _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this s.factorial_pos
 have h1 : 4 * ((s - 1) * x.choose s) ≤ y * M.choose s := by
  calc 4 * ((s - 1) * x.choose s) ≤ 4 * (s * ((8 * K) ^ s * M.choose s)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hch)
    _ = (4 * s * (8 * K) ^ s) * M.choose s := by ring
    _ ≤ y * M.choose s := Nat.mul_le_mul_right _ (hg4.trans hy)
 have h2 : 4 * (y * M * M.choose s) ≤ x * y * M.choose s := by
  calc 4 * (y * M * M.choose s) = (4 * M) * (y * M.choose s) := by ring
    _ ≤ x * (y * M.choose s) := Nat.mul_le_mul_right _ h4M
    _ = x * y * M.choose s := by ring
 have h3 : 4 * ((s - 1) * x.choose s * x) ≤ x * y * M.choose s := by
  calc 4 * ((s - 1) * x.choose s * x) = x * (4 * ((s - 1) * x.choose s)) := by ring
    _ ≤ x * (y * M.choose s) := Nat.mul_le_mul_left _ h1
    _ = x * y * M.choose s := by ring
 omega
variable {V : Type*} [DecidableEq V] {n : ℕ}
end DPBlow
namespace DPBlow
open Finset DPChernoff
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (nn : κ → ℕ) {V : Type*} [DecidableEq V]
lemma sum_inter_le {n : ℕ} (b : Fin n → Finset V) (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c))
  (U : Finset V) : ∑ a, (#(U ∩ b a) : ℝ) ≤ #U := by
 have hpd : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fun a => U ∩ b a :=
  fun a _ c _ hac => disjoint_of_subset_left inter_subset_right
   (disjoint_of_subset_right inter_subset_right (hbd a c hac))
 have h1 := card_biUnion hpd
 have h2 : #(univ.biUnion fun a => U ∩ b a) ≤ #U :=
  card_le_card (biUnion_subset.mpr fun a _ => inter_subset_left)
 rw [h1] at h2
 exact_mod_cast h2
end DPBlow
namespace DPKLR
open Finset DPChernoff DPEnergy DPCouple
variable {N : ℕ}
lemma excess_mono {β γ : Type*} [DecidableEq β] [DecidableEq γ] (f : β → γ) {X Y : Finset β}
  (h : X ⊆ Y) : #X + #(Y.image f) ≤ #Y + #(X.image f) := by
 have h1 : #(Y.image f) ≤ #(X.image f) + #((Y \ X).image f) := by
  have : Y.image f = X.image f ∪ (Y \ X).image f := by
   rw [← image_union, union_sdiff_of_subset h]
  rw [this]; exact card_union_le _ _
 have h2 : #((Y \ X).image f) ≤ #(Y \ X) := card_image_le
 have h3 := card_sdiff_add_card_eq_card h
 omega
end DPKLR
namespace DPBlow
open Finset DPChernoff
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (nn : κ → ℕ) {V : Type*} [DecidableEq V]
variable (b : ∀ i, Fin (nn i) → Finset V) (hbd : ∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c))
include hbd in
lemma blk_unique {i : κ} {w : V} {a c : Fin (nn i)} (h1 : w ∈ b i a) (h2 : w ∈ b i c) : a = c := by
 by_contra hc; exact Finset.disjoint_left.mp (hbd i a c hc) h1 h2
lemma bonf {ι β : Type*} [DecidableEq ι] [DecidableEq β] (A : ι → Finset β) (S : Finset ι) :
  ∑ x ∈ S, #(A x) ≤ #(S.biUnion A) + ∑ q ∈ S.offDiag, #(A q.1 ∩ A q.2) := by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
  rw [sum_insert ha, biUnion_insert]
  have h1 := card_union_add_card_inter (A a) (S.biUnion A)
  have h2 : #(A a ∩ S.biUnion A) ≤ ∑ x ∈ S, #(A a ∩ A x) := by
   rw [inter_biUnion]; exact card_biUnion_le
  have h3 : ∑ q ∈ S.offDiag, #(A q.1 ∩ A q.2) + ∑ x ∈ S, #(A a ∩ A x) ≤
    ∑ q ∈ (insert a S).offDiag, #(A q.1 ∩ A q.2) := by
   rw [offDiag_insert ha]
   have hd : Disjoint (S.offDiag) ({a} ×ˢ S) := by
    rw [Finset.disjoint_left]
    rintro q h h'
    have := (mem_product.mp h').1
    rw [mem_singleton] at this
    exact ha (this ▸ (mem_offDiag.mp h).1)
   calc _ = ∑ q ∈ S.offDiag ∪ {a} ×ˢ S, #(A q.1 ∩ A q.2) := by
         rw [sum_union hd, sum_product, sum_singleton]
     _ ≤ _ := sum_le_sum_of_subset subset_union_left
  omega
end DPBlow
namespace DPCaseII
open Finset
lemma choose_half (t k r : ℕ) (hk : 4 * k ≤ t) (hr : 2 * r ≤ t) :
  t.choose r ≤ 2 ^ r * (t - k).choose r := by
 have h : t.descFactorial r ≤ 2 ^ r * (t - k).descFactorial r := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  have : (2 : ℕ) ^ r = ∏ _i ∈ range r, 2 := by rw [prod_const, card_range]
  rw [this, ← prod_mul_distrib]
  refine prod_le_prod' fun i hi => ?_
  have := mem_range.mp hi
  omega
 rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
 have h' : r.factorial * t.choose r ≤ r.factorial * (2 ^ r * (t - k).choose r) := by
  calc _ ≤ _ := h
    _ = _ := by ring
 exact Nat.le_of_mul_le_mul_left h' r.factorial_pos
lemma choose_pairs (t r : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r) :
  t * (t - 1) * (t - 2).choose (r - 2) = r * (r - 1) * t.choose r := by
 obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
 obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
 have h1 := Nat.add_one_mul_choose_eq (t' + 1) (r' + 1)
 have h2 := Nat.add_one_mul_choose_eq t' r'
 have e1 : t' + 2 - 1 = t' + 1 := by omega
 have e2 : t' + 2 - 2 = t' := by omega
 have e3 : r' + 2 - 1 = r' + 1 := by omega
 have e4 : r' + 2 - 2 = r' := by omega
 rw [e1, e2, e3, e4]
 calc (t' + 2) * (t' + 1) * t'.choose r' = (t' + 2) * ((t' + 1) * t'.choose r') := by ring
   _ = (t' + 2) * ((t' + 1).choose (r' + 1) * (r' + 1)) := by rw [h2]
   _ = ((t' + 1 + 1) * (t' + 1).choose (r' + 1)) * (r' + 1) := by ring
   _ = ((t' + 1 + 1).choose (r' + 1 + 1) * (r' + 1 + 1)) * (r' + 1) := by rw [h1]
   _ = (r' + 2) * (r' + 1) * (t' + 2).choose (r' + 2) := by ring
lemma claim1_num (t1 k r0 Irr : ℕ) (ε : ℝ) (hk : 4 * k ≤ t1) (hr : 2 * r0 ≤ t1) (hr2 : 2 ≤ r0)
  (hIrr : (Irr : ℝ) ≤ ε * t1 ^ 2) (hε0 : 0 ≤ ε) (hε : ε * (8 * (r0 : ℝ) ^ 2) ≤ 1 / 2 ^ r0) :
  (1 / 2 ^ r0 / 4 : ℝ) * (t1.choose r0) + Irr * ((t1 - 2).choose (r0 - 2)) < (t1 - k).choose r0 := by
 have hX : 0 < t1.choose r0 := Nat.choose_pos (by omega)
 have hXR : (0 : ℝ) < t1.choose r0 := by exact_mod_cast hX
 have h2 : (0 : ℝ) < 2 ^ r0 := by positivity
 have ha : (t1.choose r0 : ℝ) ≤ 2 ^ r0 * (t1 - k).choose r0 := by exact_mod_cast choose_half t1 k r0 hk hr
 have ha' : (1 / 2 ^ r0 : ℝ) * t1.choose r0 ≤ (t1 - k).choose r0 := by
  rw [one_div, inv_mul_le_iff₀ h2]; exact ha
 have hp := choose_pairs t1 r0 (by omega) hr2
 have hp' : (t1 : ℝ) * (t1 - 1) * ((t1 - 2).choose (r0 - 2) : ℝ) = r0 * (r0 - 1) * t1.choose r0 := by
  have h1 : ((t1 - 1 : ℕ) : ℝ) = t1 - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h3 : ((r0 - 1 : ℕ) : ℝ) = r0 - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [← h1, ← h3]; exact_mod_cast hp
 have ht4 : (4 : ℝ) ≤ t1 := by exact_mod_cast (by omega : 4 ≤ t1)
 have hr0 : (2 : ℝ) ≤ r0 := by exact_mod_cast hr2
 set Y : ℝ := ((t1 - 2).choose (r0 - 2) : ℝ)
 have hY0 : 0 ≤ Y := Nat.cast_nonneg _
 have h5 : (t1 : ℝ) ^ 2 * Y ≤ 2 * (r0 ^ 2 * t1.choose r0) := by
  have a1 : (t1 : ℝ) ^ 2 ≤ 2 * (t1 * (t1 - 1)) := by nlinarith
  have a2 := mul_le_mul_of_nonneg_right a1 hY0
  have a3 : (r0 : ℝ) * (r0 - 1) * t1.choose r0 ≤ r0 ^ 2 * t1.choose r0 :=
   mul_le_mul_of_nonneg_right (by nlinarith) hXR.le
  nlinarith
 have h6 : (Irr : ℝ) * Y ≤ ε * (2 * (r0 ^ 2 * t1.choose r0)) := by
  calc (Irr : ℝ) * Y ≤ ε * t1 ^ 2 * Y := mul_le_mul_of_nonneg_right hIrr hY0
    _ = ε * (t1 ^ 2 * Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hε0
 have h7 : ε * (2 * ((r0 : ℝ) ^ 2 * t1.choose r0)) ≤ 1 / 2 ^ r0 / 4 * t1.choose r0 := by
  have := mul_le_mul_of_nonneg_right hε hXR.le
  nlinarith
 have h8 : 0 < (1 / 2 ^ r0 : ℝ) * t1.choose r0 := by positivity
 nlinarith
lemma Lb_num (C' s : ℕ) (hC' : 2 ≤ C') (hs : 4 * C' ≤ s) :
  (C' - 1) * s ^ 2 + (C' - 1) * (2 * C' * s ^ 2) + ((C' - 1 - 1) * (2 * C' * s) ^ 2 + (C' - 1) ^ 3) <
   (C' - 1) * ((2 * C' * s) ^ 2 - 2 * C' * s) + (C' - 1) := by
 obtain ⟨r, rfl⟩ : ∃ r, C' = r + 2 := ⟨C' - 2, by omega⟩
 obtain ⟨u, rfl⟩ : ∃ u, s = 4 * (r + 2) + u := ⟨s - 4 * (r + 2), by omega⟩
 have e1 : r + 2 - 1 = r + 1 := by omega
 have e2 : r + 2 - 1 - 1 = r := by omega
 rw [e2, e1]
 set s := 4 * (r + 2) + u
 have hle : 2 * (r + 2) * s ≤ (2 * (r + 2) * s) ^ 2 := by
  rw [sq]; exact Nat.le_mul_of_pos_left _ (by positivity)
 zify [hle]
 have hs : (4 * ((r : ℤ) + 2)) ≤ s := by simp only [s]; push_cast; linarith
 have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg r
 have key : (r : ℤ) + 1 + 2 * (r + 1) * (r + 2) + 1 ≤ 4 * (r + 2) ^ 2 - (r + 2) ^ 2 := by nlinarith
 have hs0 : (0 : ℤ) ≤ s := by linarith
 have h1 : ((r : ℤ) + 1) * (2 * (r + 2) * s) ≤ (r + 2) ^ 2 * s ^ 2 - (r + 2) ^ 2 * s := by nlinarith [mul_nonneg hs0 hr, mul_nonneg (mul_nonneg hs0 hr) hr, mul_le_mul_of_nonneg_left hs hs0]
 have h2 : ((r : ℤ) + 1) ^ 3 ≤ (r + 2) ^ 2 * s := by nlinarith [mul_nonneg hr hr, mul_le_mul_of_nonneg_left hs (sq_nonneg ((r : ℤ) + 2))]
 have h3 := mul_le_mul_of_nonneg_right key (sq_nonneg (s : ℤ))
 nlinarith [sq_nonneg (s : ℤ)]
set_option maxHeartbeats 4000000 in
lemma frag_num {N C A t k m B α β ρ : ℝ} (hN : 2 ≤ N) (hC : 2 ≤ C) (hA1 : (1 - ρ) * C ≤ A) (hA2 : A ≤ C)
  (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 8) (ht : 2 ≤ t) (hB : B * (C * (C - 1)) = N * (N - 1)) (hm0 : 0 ≤ m)
  (hm : m * (t - 1) ≤ N) (hk1 : α / 32 * t ≤ k) (hk2 : 4 * k ≤ t) (hα : 0 < α) (hβ : 0 < β)
  (hbr : 1 / (t - 1) + 1 / N + 2 * ρ + 2 * t / C ≤ β * α / 512) :
  0 < (A - k * (A / (4 * t))) ^ 2 / (t - k) - A ^ 2 / t ∧
  m * N - B * (A ^ 2 / t - A) ≤ β * B * ((A - k * (A / (4 * t))) ^ 2 / (t - k) - A ^ 2 / t) := by
 have ht0 : 0 < t := by linarith
 have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk1
 have htk : 0 < t - k := by linarith
 have hA0 : 0 < A := lt_of_lt_of_le (by nlinarith) hA1
 have hC1 : 0 < C - 1 := by linarith
 have hB0 : 0 < B := by
  by_contra h
  have : B * (C * (C - 1)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
  nlinarith
 have hΦ : A ^ 2 / t * (k / (4 * t)) ≤ (A - k * (A / (4 * t))) ^ 2 / (t - k) - A ^ 2 / t := by
  rw [le_sub_iff_add_le, le_div_iff₀ htk]
  have e : (A - k * (A / (4 * t))) ^ 2 = A ^ 2 * (1 - k / (4 * t)) ^ 2 := by ring
  have e2 : (A ^ 2 / t * (k / (4 * t)) + A ^ 2 / t) * (t - k) =
    A ^ 2 * ((1 + k / (4 * t)) * (1 - k / t)) := by field_simp; ring
  rw [e, e2]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
  set x := k / t with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 4 := by rw [hx, div_le_iff₀ ht0]; linarith
  have e3 : k / (4 * t) = x / 4 := by rw [hx]; field_simp
  rw [e3]; nlinarith
 have hΦ0 : 0 < A ^ 2 / t * (k / (4 * t)) := by positivity
 refine ⟨lt_of_lt_of_le hΦ0 hΦ, ?_⟩
 set U := N ^ 2 / t with hU
 have hU0 : 0 < U := by positivity
 have hNN : N * (N - 1) / t = U * (1 - 1 / N) := by rw [hU]; field_simp
 have hQ : U * (1 - 1 / N) * (1 - 2 * ρ) ≤ B * (A ^ 2 / t) := by
  have a1 : (1 - 2 * ρ) * (C * (C - 1)) ≤ A ^ 2 := by
   have b1 : 0 ≤ (1 - ρ) * C := by nlinarith
   have b2 : ((1 - ρ) * C) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ b1 hA1 2
   nlinarith [sq_nonneg (ρ * C)]
  have a2 : (1 - 2 * ρ) * (N * (N - 1)) ≤ B * A ^ 2 := by
   rw [← hB]
   have := mul_le_mul_of_nonneg_left a1 hB0.le
   linarith
  rw [← hNN]
  have e : N * (N - 1) / t * (1 - 2 * ρ) = ((1 - 2 * ρ) * (N * (N - 1))) / t := by ring
  have e' : B * (A ^ 2 / t) = (B * A ^ 2) / t := by ring
  rw [e, e']
  exact div_le_div_of_nonneg_right a2 ht0.le
 have hBA : B * A ≤ U * (2 * t / C) := by
  have a1 : B * (C * (C - 1)) ≤ N ^ 2 := by rw [hB]; nlinarith
  have a2 : B * C * C ≤ 2 * N ^ 2 := by
   have : C ≤ 2 * (C - 1) := by linarith
   have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ B * C)
   nlinarith
  have e : U * (2 * t / C) = 2 * N ^ 2 / C := by rw [hU]; field_simp
  rw [e, le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hA2 hB0.le
  nlinarith
 have hmN : m * N ≤ U * (1 + 1 / (t - 1)) := by
  have ht1 : 0 < t - 1 := by linarith
  have a1 : m ≤ N / (t - 1) := by rw [le_div_iff₀ ht1]; exact hm
  have e : U * (1 + 1 / (t - 1)) = N / (t - 1) * N := by rw [hU]; field_simp; ring
  rw [e]; exact mul_le_mul_of_nonneg_right a1 (by linarith)
 have hiN : 1 / N ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
 have hiN0 : 0 < 1 / N := by positivity
 have hL : m * N - B * (A ^ 2 / t - A) ≤ U * (1 / (t - 1) + 1 / N + 2 * ρ + 2 * t / C) := by
  have a1 : U * (1 - 1 / N - 2 * ρ) ≤ U * (1 - 1 / N) * (1 - 2 * ρ) := by
   rw [mul_assoc]
   exact mul_le_mul_of_nonneg_left (by nlinarith) hU0.le
  nlinarith
 have hR : U * (β * α / 512) ≤ β * B * (A ^ 2 / t * (k / (4 * t))) := by
  have a1 : α / 128 ≤ k / (4 * t) := by
   rw [le_div_iff₀ (by positivity)]
   have : α / 128 * (4 * t) = α / 32 * t := by ring
   linarith
  have a2 : U * (1 / 4) ≤ B * (A ^ 2 / t) := by
   refine le_trans ?_ hQ
   rw [mul_assoc]
   refine mul_le_mul_of_nonneg_left ?_ hU0.le
   have c1 : (1 : ℝ) / 2 ≤ 1 - 1 / N := by linarith
   have c2 : (1 : ℝ) / 2 ≤ 1 - 2 * ρ := by linarith
   have := mul_le_mul c1 c2 (by norm_num) (by linarith)
   linarith
  have a3 : U * (1 / 4) * (α / 128) ≤ B * (A ^ 2 / t) * (k / (4 * t)) :=
   mul_le_mul a2 a1 (by positivity) (by positivity)
  have a4 := mul_le_mul_of_nonneg_left a3 hβ.le
  have e1 : β * (U * (1 / 4) * (α / 128)) = U * (β * α / 512) := by ring
  have e2 : β * (B * (A ^ 2 / t) * (k / (4 * t))) = β * B * (A ^ 2 / t * (k / (4 * t))) := by ring
  linarith
 have hfin := mul_le_mul_of_nonneg_left hΦ (by positivity : 0 ≤ β * B)
 have := mul_le_mul_of_nonneg_left hbr hU0.le
 linarith
end DPCaseII
namespace DPHost
open Finset DPChernoff DPKLR
lemma ev_pow (δ K : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  K ≤ (N : ℝ) ^ δ ∧ K * Real.log N ≤ (N : ℝ) ^ δ := by
 have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
 have h2 := h1.eventually_ge_atTop K
 have h3 := (isLittleO_log_rpow_atTop hδ).bound (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
 have h4 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h3
 obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h2.and (h4.and (Filter.eventually_ge_atTop 1)))
 refine ⟨N₀, fun N hN => ?_⟩
 obtain ⟨a1, a2, a3⟩ := hN₀ N hN
 refine ⟨a1, ?_⟩
 have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast a3
 have hl : 0 ≤ Real.log N := Real.log_nonneg hN1
 have hp : 0 ≤ (N : ℝ) ^ δ := by positivity
 rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp, one_div, inv_mul_eq_div,
  le_div_iff₀ (by positivity)] at a2
 have : K * Real.log N ≤ (|K| + 1) * Real.log N :=
  mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hl
 linarith
end DPHost
namespace DPCaseII
open Finset DPChernoff DPEnergy DPCouple DPKLR
lemma exp9 : (3528 : ℝ) ≤ Real.exp 9 := by
 have h := Real.exp_one_gt_d9
 have h2 : (2.7 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
 rw [← Real.exp_nat_mul] at h2
 norm_num at h2 ⊢
 linarith
lemma four_pow_le (N : ℕ) : (4 : ℝ) ^ N ≤ Real.exp (2 * N) := by
 have : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_gt_d9
  rw [h1]; nlinarith
 calc (4 : ℝ) ^ N ≤ Real.exp 2 ^ N := pow_le_pow_left₀ (by norm_num) this N
   _ = Real.exp (2 * N) := by rw [← Real.exp_nat_mul]; ring_nf
end DPCaseII
namespace DPCaseII
open Finset DPChernoff DPEnergy DPCouple DPKLR DPBlow
lemma pz_half (pt : ℝ) (z : ℕ) (h0 : 0 ≤ pt) (h1 : pt ≤ 1) (hs : 1 - (1 - pt) ^ z ≤ 1 / 2) :
  z * pt / 2 ≤ 1 - (1 - pt) ^ z ∧ 1 - (1 - pt) ^ z ≤ z * pt := by
 set x : ℝ := z * pt with hx
 have hx0 : 0 ≤ x := by positivity
 have ha : (1 - pt) ^ z ≤ Real.exp (-x) := by
  have h2 : 1 - pt ≤ Real.exp (-pt) := by have := Real.add_one_le_exp (-pt); linarith
  calc (1 - pt) ^ z ≤ Real.exp (-pt) ^ z := pow_le_pow_left₀ (by linarith) h2 z
    _ = Real.exp (-x) := by rw [← Real.exp_nat_mul, hx]; ring_nf
 have hb : Real.exp (-x) * (1 + x) ≤ 1 := by
  have h3 : 1 + x ≤ Real.exp x := by have := Real.add_one_le_exp x; linarith
  have h4 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-x)).le
  linarith
 have hc : x ≤ (1 - (1 - pt) ^ z) * (1 + x) := by nlinarith
 have hx1 : x ≤ 1 := by nlinarith
 refine ⟨by nlinarith, ?_⟩
 have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -pt by linarith) z
 have e : (1 : ℝ) + -pt = 1 - pt := by ring
 rw [e] at h
 rw [hx]; linarith
end DPCaseII
namespace DPTree
open Finset DPChernoff
lemma sum_union_le_of_nonneg {γ : Type*} [DecidableEq γ] (A B : Finset γ) (f : γ → ℝ)
  (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
 rw [← sum_union_inter]
 have := sum_nonneg (s := A ∩ B) fun x _ => hf x
 linarith
end DPTree
namespace DPAffine
open Finset
theorem steiner_count {N q : ℕ} (𝔅 : Finset (Finset (Fin N))) (hq : ∀ B ∈ 𝔅, #B = q)
  (huniq : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) :
  #𝔅 * (q * (q - 1)) = N * (N - 1) ∧ ∀ v, #(𝔅.filter fun B => v ∈ B) * (q - 1) = N - 1 := by
 classical
 constructor
 · have h1 : #(𝔅.sigma fun B => B.offDiag) = #𝔅 * (q * (q - 1)) := by
    rw [card_sigma, sum_congr rfl fun B hB => (show #B.offDiag = q * (q - 1) by
     rw [offDiag_card, hq B hB, Nat.mul_sub_one]), sum_const, smul_eq_mul]
   have h2 : #(𝔅.sigma fun B => B.offDiag) = #((univ : Finset (Fin N)).offDiag) := by
    refine card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      obtain ⟨-, hx2⟩ := mem_sigma.mp hx
      obtain ⟨-, -, huv⟩ := mem_offDiag.mp hx2
      exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, huv⟩
    · rintro ⟨B, u, v⟩ hx ⟨B', u', v'⟩ hy hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      obtain ⟨hB, hx2⟩ := mem_sigma.mp hx
      obtain ⟨hB', hy2⟩ := mem_sigma.mp hy
      obtain ⟨hu, hv, huv⟩ := mem_offDiag.mp hx2
      obtain ⟨hu', hv', -⟩ := mem_offDiag.mp hy2
      rw [huniq B hB B' hB' u v huv hu hv hu' hv']
    · rintro ⟨u, v⟩ h
      obtain ⟨-, -, huv⟩ := mem_offDiag.mp h
      obtain ⟨B, hB, hu, hv⟩ := hcov u v huv
      exact ⟨⟨B, (u, v)⟩, mem_sigma.mpr ⟨hB, mem_offDiag.mpr ⟨hu, hv, huv⟩⟩, rfl⟩
   rw [← h1, h2, offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
 · intro v
   have h1 : #((𝔅.filter fun B => v ∈ B).sigma fun B => B.erase v) =
     #(𝔅.filter fun B => v ∈ B) * (q - 1) := by
    rw [card_sigma, sum_congr rfl fun B hB => (show #(B.erase v) = q - 1 by
     rw [card_erase_of_mem (mem_filter.mp hB).2, hq B (mem_filter.mp hB).1]), sum_const, smul_eq_mul]
   have h2 : #((𝔅.filter fun B => v ∈ B).sigma fun B => B.erase v) =
     #((univ : Finset (Fin N)).erase v) := by
    refine card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      obtain ⟨-, hx2⟩ := mem_sigma.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx2).1, mem_univ _⟩
    · rintro ⟨B, u⟩ hx ⟨B', u'⟩ hy hxy
      simp only at hxy
      subst hxy
      obtain ⟨hB, hx2⟩ := mem_sigma.mp hx
      obtain ⟨hB', hy2⟩ := mem_sigma.mp hy
      obtain ⟨huv, hu⟩ := mem_erase.mp hx2
      obtain ⟨-, hu'⟩ := mem_erase.mp hy2
      rw [huniq B (mem_filter.mp hB).1 B' (mem_filter.mp hB').1 u v huv hu (mem_filter.mp hB).2 hu'
       (mem_filter.mp hB').2]
    · intro u h
      have huv : u ≠ v := (mem_erase.mp h).1
      obtain ⟨B, hB, hu, hv⟩ := hcov u v huv
      exact ⟨⟨B, u⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨hB, hv⟩, mem_erase.mpr ⟨huv, hu⟩⟩, rfl⟩
   rw [← h1, h2, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
end DPAffine
namespace DPFinal
open Finset
theorem match_index {α : Type*} [DecidableEq α] {C : ℕ} (G : Finset ℕ) (Mc : ℕ → Finset (Finset α))
  (hd : ∀ c, ∀ e ∈ Mc c, ∀ f ∈ Mc c, e ≠ f → Disjoint e f)
  (hD : ∀ c c', c ≠ c' → Disjoint (Mc c) (Mc c'))
  (hcard : ∀ c ∈ G, ∀ B ∈ Mc c, #B = C) :
  ∃ (nn : Fin #G → ℕ) (b : ∀ i, Fin (nn i) → Finset α),
   (∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) ∧ (∀ i a, #(b i a) = C) ∧
   (∀ i j a c, b i a = b j c → i = j) ∧
   (∀ i, #(univ.biUnion (b i)) = C * nn i) ∧
   (∀ i, ∃ c ∈ G, nn i = #(Mc c)) ∧
   (∀ i a, ∃ c ∈ G, b i a ∈ Mc c) := by
 set g : Fin #G ↪o ℕ := G.orderEmbOfFin rfl with hg
 have hgG : ∀ i, g i ∈ G := fun i => G.orderEmbOfFin_mem rfl i
 refine ⟨fun i => #(Mc (g i)), fun i a => ((Mc (g i)).equivFin.symm a).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro i a c hac
   refine hd (g i) _ ((Mc (g i)).equivFin.symm a).2 _ ((Mc (g i)).equivFin.symm c).2 ?_
   intro h
   exact hac ((Mc (g i)).equivFin.symm.injective (Subtype.ext h))
 · intro i a
   exact hcard (g i) (hgG i) _ ((Mc (g i)).equivFin.symm a).2
 · intro i j a c h
   by_contra hij
   have hne : g i ≠ g j := fun h' => hij (g.injective h')
   have h1 := ((Mc (g i)).equivFin.symm a).2
   have h2 := ((Mc (g j)).equivFin.symm c).2
   have h' : ((Mc (g i)).equivFin.symm a).1 = ((Mc (g j)).equivFin.symm c).1 := h
   rw [h'] at h1
   exact Finset.disjoint_left.mp (hD _ _ hne) h1 h2
 · intro i
   rw [card_biUnion]
   · refine (sum_congr rfl fun a _ => hcard (g i) (hgG i) _ ((Mc (g i)).equivFin.symm a).2).trans ?_
     rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
   · intro a _ c _ hac
     refine hd (g i) _ ((Mc (g i)).equivFin.symm a).2 _ ((Mc (g i)).equivFin.symm c).2 ?_
     intro h
     exact hac ((Mc (g i)).equivFin.symm.injective (Subtype.ext h))
 · intro i
   exact ⟨g i, hgG i, rfl⟩
 · intro i a
   exact ⟨g i, hgG i, ((Mc (g i)).equivFin.symm a).2⟩
end DPFinal
namespace DPFinal
lemma log10_le : Real.log 10 ≤ 3 := by
 rw [Real.log_le_iff_le_exp (by norm_num)]
 have h := Real.exp_one_gt_d9
 have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
  rw [← Real.exp_add, ← Real.exp_add]; norm_num
 rw [this]; nlinarith
lemma log40_le : Real.log 40 ≤ 4 := by
 rw [Real.log_le_iff_le_exp (by norm_num)]
 have h := Real.exp_one_gt_d9
 have : Real.exp 4 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
 have hx : (2.7 : ℝ) < Real.exp 1 := by linarith
 have h2 : (7.29 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
 rw [this]; nlinarith [mul_lt_mul'' h2 h2 (by norm_num) (by norm_num)]
lemma ev_exp1 (κ A e : ℝ) (hκ : 0 < κ) (hA : 1 ≤ A) (he : 1 < e) :
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → A ^ N * ((N : ℝ) + 1) * Real.exp (-(κ * (N : ℝ) ^ e)) ≤ 1 / 10 := by
 obtain ⟨n₁, hn₁⟩ := DPHost.ev_pow (e - 1) ((Real.log A + 1 + 3) / κ) (by linarith)
 refine ⟨max n₁ 1, fun N hN => ?_⟩
 obtain ⟨h1, -⟩ := hn₁ N ((le_max_left _ _).trans hN)
 have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
 have hNpos : (0 : ℝ) < N := by linarith
 have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
 have hA0 : 0 < A := by linarith
 have hNe : (N : ℝ) ^ e = N * (N : ℝ) ^ (e - 1) := by
  rw [← Real.rpow_one_add' hNpos.le (by linarith)]; congr 1; ring
 have hk : Real.log A + 1 + 3 ≤ κ * (N : ℝ) ^ (e - 1) := by
  rw [div_le_iff₀ hκ] at h1; linarith
 have hexp : κ * (N : ℝ) ^ e ≥ N * (Real.log A + 1) + 3 := by
  rw [hNe]
  have := mul_le_mul_of_nonneg_left hk hNpos.le
  nlinarith
 have hAN : A ^ N = Real.exp (N * Real.log A) := by
  rw [← Real.exp_log (pow_pos hA0 N), Real.log_pow]
 have hN1e : (N : ℝ) + 1 ≤ Real.exp N := by
  have := Real.add_one_le_exp (N : ℝ); linarith
 calc A ^ N * ((N : ℝ) + 1) * Real.exp (-(κ * (N : ℝ) ^ e))
     ≤ Real.exp (N * Real.log A) * Real.exp N * Real.exp (-(κ * (N : ℝ) ^ e)) := by
       rw [hAN]; gcongr
   _ = Real.exp (N * (Real.log A + 1) - κ * (N : ℝ) ^ e) := by
       rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
   _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
   _ ≤ 1 / 10 := by
       rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
       have := log10_le
       have h10 : (10 : ℝ) = Real.exp (Real.log 10) := (Real.exp_log (by norm_num)).symm
       have : Real.exp (Real.log 10) ≤ Real.exp 3 := Real.exp_le_exp.mpr this
       linarith
lemma ev_exp2 (κ e : ℝ) (hκ : 0 < κ) (he : 0 < e) :
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ((N : ℝ) + 1) ^ 2 * Real.exp (-(κ * (N : ℝ) ^ e)) ≤ 1 / 10 := by
 obtain ⟨n₁, hn₁⟩ := DPHost.ev_pow e (12 / κ) he
 refine ⟨max n₁ 1, fun N hN => ?_⟩
 obtain ⟨h1, h2⟩ := hn₁ N ((le_max_left _ _).trans hN)
 have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
 have hNpos : (0 : ℝ) < N := by linarith
 have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
 have hk1 : 12 ≤ κ * (N : ℝ) ^ e := by rw [div_le_iff₀ hκ] at h1; linarith
 have hk2 : 12 * Real.log N ≤ κ * (N : ℝ) ^ e := by
  have : 12 / κ * Real.log N = 12 * Real.log N / κ := by ring
  rw [this, div_le_iff₀ hκ] at h2; linarith
 have h40 := log40_le
 have hsq : ((N : ℝ) + 1) ^ 2 ≤ Real.exp (2 * Real.log N + Real.log 4) := by
  rw [Real.exp_add, Real.exp_log (by norm_num), show 2 * Real.log N = Real.log ((N : ℝ) ^ 2) by
   rw [Real.log_pow] <;> norm_num, Real.exp_log (by positivity)]
  nlinarith
 have hl4 : Real.log 4 ≤ Real.log 40 := Real.log_le_log (by norm_num) (by norm_num)
 calc ((N : ℝ) + 1) ^ 2 * Real.exp (-(κ * (N : ℝ) ^ e))
     ≤ Real.exp (2 * Real.log N + Real.log 4) * Real.exp (-(κ * (N : ℝ) ^ e)) := by gcongr
   _ = Real.exp (2 * Real.log N + Real.log 4 - κ * (N : ℝ) ^ e) := by
       rw [← Real.exp_add]; congr 1 <;> ring
   _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
   _ ≤ 1 / 10 := by
       rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
       have h10 : (10 : ℝ) = Real.exp (Real.log 10) := (Real.exp_log (by norm_num)).symm
       have : Real.exp (Real.log 10) ≤ Real.exp 3 := Real.exp_le_exp.mpr log10_le
       linarith
lemma ev_poly (K e ε : ℝ) (he : e < 0) (hε : 0 < ε) :
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * (N : ℝ) ^ e ≤ ε := by
 obtain ⟨n₁, hn₁⟩ := DPHost.ev_pow (-e) (max K 0 / ε + 1) (by linarith)
 refine ⟨max n₁ 1, fun N hN => ?_⟩
 obtain ⟨h1, -⟩ := hn₁ N ((le_max_left _ _).trans hN)
 have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
 have hNpos : (0 : ℝ) < N := by linarith
 have hpos : 0 < (N : ℝ) ^ (-e) := Real.rpow_pos_of_pos hNpos _
 have hinv : (N : ℝ) ^ e = 1 / (N : ℝ) ^ (-e) := by
  rw [Real.rpow_neg hNpos.le, one_div, inv_inv]
 rw [hinv, mul_one_div, div_le_iff₀ hpos]
 have : max K 0 / ε ≤ (N : ℝ) ^ (-e) := by linarith
 rw [div_le_iff₀ hε] at this
 have hK : K ≤ max K 0 := le_max_left _ _
 nlinarith
end DPFinal
namespace DPFinal
open Finset DPChernoff DPBlow
lemma bern2 (x : ℝ) (n : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hn : n * x ≤ 1 / 2) :
  n * x / 2 ≤ 1 - (1 - x) ^ n ∧ 1 - (1 - x) ^ n ≤ n * x := by
 have hb : 1 + (n : ℝ) * (-x) ≤ (1 + -x) ^ n := one_add_mul_le_pow (by linarith) n
 have h2 : (1 + -x) = 1 - x := by ring
 rw [h2] at hb
 have hup : 1 - (1 - x) ^ n ≤ n * x := by linarith
 exact DPCaseII.pz_half x n h0 h1 (by linarith)
lemma bern_le_one (x : ℝ) (n : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 - (1 - x) ^ n ≤ 1 := by
 have : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
 linarith
theorem blocks_of_Q {N C : ℕ} (𝒮 : Finset (Finset (Fin N))) (hBC : ∀ B ∈ 𝒮, #B = C)
  {η x : ℝ} (K : ℕ) (Mc : ℕ → Finset (Finset (Fin N))) (G : Finset ℕ)
  (hGK : G ⊆ range K) (hMc : ∀ c, Mc c ⊆ 𝒮)
  (hd : ∀ c, ∀ e ∈ Mc c, ∀ f ∈ Mc c, e ≠ f → Disjoint e f)
  (hD : ∀ c c', c ≠ c' → Disjoint (Mc c) (Mc c')) (hG : (1 - η) * x ≤ #G) (hK : (K : ℝ) ≤ x)
  (hcov : ∀ c ∈ G, (#(univ : Finset (Fin N)) : ℝ) - C * #(Mc c) ≤ η * #(univ : Finset (Fin N))) :
  ∃ z : ℕ, (1 - η) * x ≤ z ∧ (z : ℝ) ≤ x ∧ ∃ (nn : Fin z → ℕ) (b : ∀ i, Fin (nn i) → Finset (Fin N)),
   (∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) ∧ (∀ i a, #(b i a) = C) ∧
   (∀ i j a c, b i a = b j c → i = j) ∧
   (∀ i, (1 - η) * N ≤ #(univ.biUnion (b i))) ∧ (∀ i, C * nn i ≤ N) ∧ (∀ i a, b i a ∈ 𝒮) := by
 obtain ⟨nn, b, hbd, hbC, hbinj, hcard, hnn, hmem⟩ :=
  match_index G Mc hd hD (fun c _ B hB => hBC B (hMc c hB))
 refine ⟨#G, hG, ?_, nn, b, hbd, hbC, hbinj, fun i => ?_, fun i => ?_, fun i a => ?_⟩
 · have h1 : #G ≤ K := by simpa using card_le_card hGK
   have h2 : (#G : ℝ) ≤ K := by exact_mod_cast h1
   linarith
 · obtain ⟨c, hc, hnc⟩ := hnn i
   have h1 := hcov c hc
   rw [card_univ, Fintype.card_fin] at h1
   rw [hcard i, hnc]
   push_cast
   linarith
 · rw [← hcard i]
   have := card_le_univ (univ.biUnion (b i))
   rwa [Fintype.card_fin] at this
 · obtain ⟨c, -, hc⟩ := hmem i a
   exact hMc c hc
end DPFinal
namespace DPFinal
open Filter
lemma evA (κ A e : ℝ) (hκ : 0 < κ) (hA : 1 ≤ A) (he : 1 < e) :
  ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, κ * (N : ℝ) ^ e ≤ y →
   A ^ N * ((N : ℝ) + 1) * Real.exp (-y) ≤ 1 / 10 := by
 obtain ⟨N₀, h⟩ := ev_exp1 κ A e hκ hA he
 refine eventually_atTop.mpr ⟨N₀, fun N hN y hy => le_trans ?_ (h N hN)⟩
 exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
  (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))
lemma evB (κ e : ℝ) (hκ : 0 < κ) (he : 0 < e) :
  ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, κ * (N : ℝ) ^ e ≤ y → ((N : ℝ) + 1) ^ 2 * Real.exp (-y) ≤ 1 / 10 := by
 obtain ⟨N₀, h⟩ := ev_exp2 κ e hκ he
 refine eventually_atTop.mpr ⟨N₀, fun N hN y hy => le_trans ?_ (h N hN)⟩
 exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
lemma evP (K e ε : ℝ) (he : e < 0) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ e ≤ ε := by
 obtain ⟨N₀, h⟩ := ev_poly K e ε he hε
 exact eventually_atTop.mpr ⟨N₀, h⟩
lemma evG (K e : ℝ) (he : 0 < e) : ∀ᶠ N : ℕ in atTop, K ≤ (N : ℝ) ^ e := by
 obtain ⟨N₀, h⟩ := DPHost.ev_pow e K he
 exact eventually_atTop.mpr ⟨N₀, fun N hN => (h N hN).1⟩
lemma evN (K : ℝ) : ∀ᶠ N : ℕ in atTop, K ≤ (N : ℝ) :=
 tendsto_natCast_atTop_atTop.eventually_ge_atTop K
lemma rp_add {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) : (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) := by
 have : (0 : ℝ) < N := by exact_mod_cast hN
 rw [Real.rpow_add this]
lemma rp_mulN {N : ℕ} (hN : 1 ≤ N) (a : ℝ) : (N : ℝ) ^ a * N = (N : ℝ) ^ (a + 1) := by
 have : (0 : ℝ) < N := by exact_mod_cast hN
 rw [Real.rpow_add this, Real.rpow_one]
lemma rp_mono {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
 Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hab
lemma rp_pos {N : ℕ} (hN : 1 ≤ N) (a : ℝ) : 0 < (N : ℝ) ^ a :=
 Real.rpow_pos_of_pos (by exact_mod_cast hN) a
lemma rp_pow {N : ℕ} (hN : 1 ≤ N) (a : ℝ) (k : ℕ) : ((N : ℝ) ^ a) ^ k = (N : ℝ) ^ (a * k) := by
 have : (0 : ℝ) ≤ N := by positivity
 rw [← Real.rpow_natCast, ← Real.rpow_mul this]
end DPFinal
namespace DPFinal
lemma count_IIb {α pb z B N t q : ℝ} (hα : 0 < α) (hα1 : α ≤ 1 / 2) (hpb : 0 ≤ pb) (hq : 0 < q)
  (hN : 0 ≤ N) (ht : 0 ≤ t) (hB : B * q = N * t) (hz : (1 - α / 4) * (pb * t) ≤ z) :
  α / 32 * pb * B ≤ z * (α * N) / (8 * q) := by
 rw [le_div_iff₀ (by positivity)]
 have h1 : α / 32 * pb * B * (8 * q) = α / 4 * pb * (N * t) := by
  have : α / 32 * pb * B * (8 * q) = α / 4 * pb * (B * q) := by ring
  rw [this, hB]
 rw [h1]
 have h2 : (7 / 8) * (pb * t) ≤ z := by nlinarith [mul_nonneg hpb ht]
 have h3 : 0 ≤ α * N := by positivity
 nlinarith [mul_le_mul_of_nonneg_left h2 h3, mul_nonneg (mul_nonneg hα.le hN) (mul_nonneg hpb ht)]
lemma edge_total {nS nb na nT E B Ea N q pt pb pG pta z w X : ℝ}
  (hq : 2 ≤ q) (hN : 1 ≤ N) (hpt : 0 ≤ pt) (hpta : 0 ≤ pta) (hz : 0 ≤ z)
  (hS : nS ≤ 4 * (pt * E)) (hE : E ≤ N * N)
  (hnb : nb ≤ 4 * (pb * B)) (hpb : pb ≤ q * (q - 1) / 2 * pt)
  (hB : B * (q * (q - 1)) = N * (N - 1)) (hB0 : 0 ≤ B)
  (hna : na ≤ 4 * (pG * Ea)) (hpG : pG ≤ q * q * pta) (hEa : Ea * (q * q) ≤ z * (N * N))
  (hEa0 : 0 ≤ Ea) (hw : pta * z = w) (hT : nT ≤ X) (hX : X ≤ w * (N * N)) (hptw : pt ≤ w) :
  nS + nb * (q * q) + na * (q * q) + nT ≤ (6 * q ^ 2 + 5) * (w * (N * N)) := by
 have hNN : 0 ≤ N * N := by positivity
 have h1 : nS ≤ 4 * (w * (N * N)) := by
  nlinarith [mul_le_mul_of_nonneg_left hE hpt, mul_le_mul_of_nonneg_right hptw hNN]
 have h2 : nb * (q * q) ≤ 2 * q ^ 2 * (w * (N * N)) := by
  have hqq : 0 ≤ q * q := by positivity
  have e1 : nb * (q * q) ≤ 4 * (pb * B) * (q * q) := mul_le_mul_of_nonneg_right hnb hqq
  have e2 : pb * B ≤ q * (q - 1) / 2 * pt * B := mul_le_mul_of_nonneg_right hpb hB0
  have e3 : q * (q - 1) / 2 * pt * B = pt / 2 * (N * (N - 1)) := by rw [← hB]; ring
  have e4 : pt / 2 * (N * (N - 1)) ≤ w / 2 * (N * N) := by
   have : N * (N - 1) ≤ N * N := by nlinarith
   have h' : 0 ≤ N * (N - 1) := by nlinarith
   nlinarith [mul_le_mul hptw this h' (by linarith)]
  nlinarith
 have h3 : na * (q * q) ≤ 4 * q ^ 2 * (w * (N * N)) := by
  have hqq : 0 ≤ q * q := by positivity
  have e1 : na * (q * q) ≤ 4 * (pG * Ea) * (q * q) := mul_le_mul_of_nonneg_right hna hqq
  have e2 : pG * Ea ≤ q * q * pta * Ea := mul_le_mul_of_nonneg_right hpG hEa0
  have e3 : q * q * pta * Ea * (q * q) ≤ q * q * pta * (z * (N * N)) :=
   by rw [mul_assoc (q * q * pta)]; exact mul_le_mul_of_nonneg_left hEa (by positivity)
  have e4 : q * q * pta * (z * (N * N)) = q ^ 2 * (w * (N * N)) := by rw [← hw]; ring
  nlinarith
 nlinarith
lemma ovl_num {εa γ ηa N q pta pG z w Kτ τ : ℝ} (hεa : 0 < εa) (hγ : 0 < γ) (hηa : 0 < ηa)
  (hN : 0 < N) (hq : 0 < q) (hpta : 0 < pta) (hpG0 : 0 < pG) (hpG : pG ≤ q * q * pta) (hz : 0 < z)
  (hw : pta * z = w) (hKτ : Kτ = εa / 2 * ((γ / 4) ^ 23 / 1280 / 2) * (εa * ηa) ^ 2)
  (hK : 3 * q ^ 4 / Kτ * w ≤ 1 / 10)
  (hτ : τ = εa / 2 * (pta / pG) * ((γ / 4) ^ 23 / 1280 / 2 * (z * pG) *
   (εa * (ηa * N) * (εa * (ηa * N)))) / 3) :
  0 < τ ∧ pG ^ 2 * (N ^ 2 * z ^ 2) / τ ≤ 1 / 10 := by
 have hKτ0 : 0 < Kτ := by rw [hKτ]; positivity
 have hw0 : 0 < w := by rw [← hw]; positivity
 have hτ' : τ = Kτ * w * N ^ 2 / 3 := by
  rw [hτ, hKτ, ← hw]; field_simp <;> ring
 refine ⟨by rw [hτ']; positivity, ?_⟩
 rw [hτ', div_le_iff₀ (by positivity)]
 have h1 : pG * z ≤ q * q * w := by rw [← hw]; nlinarith
 have h3 : 3 * q ^ 4 * w ≤ Kτ / 10 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hKτ0] at hK; linarith
 calc pG ^ 2 * (N ^ 2 * z ^ 2) = (pG * z) ^ 2 * N ^ 2 := by ring
   _ ≤ (q * q * w) ^ 2 * N ^ 2 := by gcongr
   _ = (q ^ 4 * w) * w * N ^ 2 := by ring
   _ ≤ (Kτ / 30) * w * N ^ 2 := by gcongr; linarith
   _ = 1 / 10 * (Kτ * w * N ^ 2 / 3) := by ring
lemma blow_num {pG q pta z w pt M N θ g : ℝ} (hq : 0 < q) (hpt : 0 < pt) (hN : 0 < N) (hM : 0 < M)
  (hpta : 0 < pta) (hz : 0 < z)
  (hpG : q * q * pta / 2 ≤ pG) (hw : pta * z = w) (hwM : w = pt * M) (hzN : z ≤ q / 2 * (pt * N))
  (hθ : θ = g * N) (hθq : 2 * q ≤ θ) :
  g ^ 2 / (16 * q) * (M * N) ≤ pG * (θ * (θ - q)) / (4 * (2 * q ^ 2)) := by
 have hpG0 : 0 ≤ pG := le_trans (by positivity) hpG
 have h1 : q * q * (pt * M) / 2 ≤ pG * z := by
  rw [← hwM, ← hw]; nlinarith [mul_le_mul_of_nonneg_right hpG hz.le]
 have h2 : pG * z ≤ pG * (q / 2 * (pt * N)) := mul_le_mul_of_nonneg_left hzN hpG0
 have h3 : q * M ≤ pG * N := by
  have h4 : q * pt / 2 * (q * M) ≤ q * pt / 2 * (pG * N) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)
 have h4 : θ ^ 2 / 2 ≤ θ * (θ - q) := by nlinarith
 have h5 : pG * (θ ^ 2 / 2) ≤ pG * (θ * (θ - q)) := mul_le_mul_of_nonneg_left h4 hpG0
 have h6 : pG * (θ ^ 2 / 2) = (pG * N) * (g ^ 2 * N) / 2 := by rw [hθ]; ring
 have h7 : q * M * (g ^ 2 * N) / 2 ≤ (pG * N) * (g ^ 2 * N) / 2 := by
  have : 0 ≤ g ^ 2 * N := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 this]
 rw [le_div_iff₀ (by positivity)]
 have h8 : g ^ 2 / (16 * q) * (M * N) * (4 * (2 * q ^ 2)) = q * M * (g ^ 2 * N) / 2 := by
  field_simp; ring
 linarith
lemma pbt_lo {pb q pt t N : ℝ} (hq : 2 ≤ q) (hpt : 0 ≤ pt) (ht : 0 ≤ t) (hN : 2 ≤ N)
  (hpb : q * (q - 1) / 2 * pt / 2 ≤ pb) (htq : t * (q - 1) = N - 1) : q / 8 * (pt * N) ≤ pb * t := by
 have h1 := mul_le_mul_of_nonneg_right hpb ht
 have h2 : q * (q - 1) / 2 * pt / 2 * t = q / 4 * pt * (N - 1) := by
  have : q * (q - 1) / 2 * pt / 2 * t = q / 4 * pt * (t * (q - 1)) := by ring
  rw [this, htq]
 have h3 : q / 8 * (pt * N) ≤ q / 4 * pt * (N - 1) := by
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ q) hpt) (by linarith : (0 : ℝ) ≤ N - 2)]
 linarith
lemma pbt_hi {pb q pt t N z : ℝ} (hq : 1 ≤ q) (hpt : 0 ≤ pt) (ht : 0 ≤ t) (hN : 1 ≤ N)
  (hpb : pb ≤ q * (q - 1) / 2 * pt) (htq : t * (q - 1) = N - 1) (hz : z ≤ pb * t) :
  z ≤ q / 2 * (pt * N) := by
 have h1 := mul_le_mul_of_nonneg_right hpb ht
 have h2 : q * (q - 1) / 2 * pt * t = q / 2 * pt * (N - 1) := by
  have : q * (q - 1) / 2 * pt * t = q / 2 * pt * (t * (q - 1)) := by ring
  rw [this, htq]
 have h3 : q / 2 * pt * (N - 1) ≤ q / 2 * (pt * N) := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) hpt]
 linarith
lemma frag_lo {pb q pt B N φ : ℝ} (hq : 2 ≤ q) (hpt : 0 ≤ pt) (hB : 0 ≤ B) (hN : 2 ≤ N) (hφ : 0 ≤ φ)
  (hpb : q * (q - 1) / 2 * pt / 2 ≤ pb) (hBq : B * (q * (q - 1)) = N * (N - 1)) :
  φ / 32 * (pt * (N * N)) ≤ 2 * (pb * (φ / 8 * B)) := by
 have h1 := mul_le_mul_of_nonneg_right hpb hB
 have h2 : q * (q - 1) / 2 * pt / 2 * B = pt / 4 * (N * (N - 1)) := by
  have : q * (q - 1) / 2 * pt / 2 * B = pt / 4 * (B * (q * (q - 1))) := by ring
  rw [this, hBq]
 have h3 : pt / 8 * (N * N) ≤ pt / 4 * (N * (N - 1)) := by
  nlinarith [mul_nonneg (mul_nonneg hpt (by linarith : (0 : ℝ) ≤ N)) (by linarith : (0 : ℝ) ≤ N - 2)]
 have h4 : pt / 8 * (N * N) ≤ pb * B := by linarith
 nlinarith [mul_le_mul_of_nonneg_left h4 hφ]
lemma eblk_lo {pb q pt N m θ : ℝ} (hq : 2 ≤ q) (hpt : 0 ≤ pt)
  (hpb : q * (q - 1) / 2 * pt / 2 ≤ pb) (hθ : θ = m * N) :
  m ^ 2 / 192 * (pt * (N * N)) ≤ pb * (θ * θ) / (24 * (q * q)) := by
 rw [le_div_iff₀ (by positivity), hθ]
 have h1 : q * q / 8 * pt ≤ pb := by
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ q - 2)) hpt]
 have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (m * N))
 nlinarith
lemma l519_lo {z pG q pta w e N m₀ : ℝ} (hq : 0 < q) (hz : 0 ≤ z) (hpG : q * q * pta / 2 ≤ pG)
  (hw : pta * z = w) (hm : m₀ = e * N) :
  e ^ 2 / 2 * (w * (N * N)) ≤ z * pG * m₀ ^ 2 / q ^ 2 := by
 have h1 : q * q * w / 2 ≤ z * pG := by
  rw [← hw]; nlinarith [mul_le_mul_of_nonneg_left hpG hz]
 rw [le_div_iff₀ (by positivity), hm]
 nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (e * N))]
end DPFinal
namespace DPFinal
open Finset DPChernoff DPBlow Filter
lemma steiner_t0 {N q : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) (𝔅 : Finset (Finset (Fin N)))
  (hdeg : ∀ v, #(𝔅.filter fun B => v ∈ B) * (q - 1) = N - 1) :
  ∃ t₀ : ℕ, t₀ * (q - 1) = N - 1 ∧ ∀ v, #(𝔅.filter fun B => v ∈ B) = t₀ := by
 refine ⟨#(𝔅.filter fun B => (⟨0, by omega⟩ : Fin N) ∈ B), hdeg _, fun v => ?_⟩
 have h1 := hdeg v
 have h2 := hdeg ⟨0, by omega⟩
 have hq1 : 0 < q - 1 := by omega
 exact Nat.eq_of_mul_eq_mul_right hq1 (h1.trans h2.symm)
lemma le_mul_succ {A : ℝ} (hA : 0 ≤ A) (N : ℕ) : A ≤ A * ((N : ℝ) + 1) := by
 nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
lemma l520 {N : ℕ} (hN : 1 ≤ N) {zpG q a : ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ zpG)
  (h : zpG ≤ q * q * (N : ℝ) ^ a)
  (hK : Real.exp 1 * q ^ 12 * (N : ℝ) ^ (2 + a * 6) ≤ 1 / 10) :
  (N : ℝ) ^ 2 * (Real.exp 1 * zpG ^ 6) ≤ 1 / 10 := by
 have h6 : zpG ^ 6 ≤ (q * q * (N : ℝ) ^ a) ^ 6 := pow_le_pow_left₀ h0 h 6
 have hpow : (N : ℝ) ^ 2 * ((N : ℝ) ^ a) ^ 6 = (N : ℝ) ^ (2 + a * 6) := by
  rw [rp_pow hN, ← Real.rpow_natCast (N : ℝ) 2, rp_add hN]
  norm_num
 calc (N : ℝ) ^ 2 * (Real.exp 1 * zpG ^ 6)
     ≤ (N : ℝ) ^ 2 * (Real.exp 1 * (q * q * (N : ℝ) ^ a) ^ 6) := by gcongr
   _ = Real.exp 1 * q ^ 12 * ((N : ℝ) ^ 2 * ((N : ℝ) ^ a) ^ 6) := by ring
   _ = Real.exp 1 * q ^ 12 * (N : ℝ) ^ (2 + a * 6) := by rw [hpow]
   _ ≤ 1 / 10 := hK
lemma rp_NN {N : ℕ} (hN : 1 ≤ N) (a : ℝ) : (N : ℝ) ^ a * ((N : ℝ) * N) = (N : ℝ) ^ (a + 2) := by
 rw [← mul_assoc, rp_mulN hN, rp_mulN hN]
 congr 1; ring
end DPFinal
end


namespace OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2

open Finset SimpleGraph

def H1 : Prop :=
  open scoped Classical in
 ∀ ℓ:ℕ, 3≤ℓ → ∀ δ τ:ℝ, 0< δ → 1< δ*(4*ℓ-6) → 0< τ → τ≤1 → ∃ e:ℝ, 0< e ∧ ∀ η:ℝ, 0< η → η≤1 → ∃ c₁:ℝ, 0< c₁ ∧
  ∀ c:ℝ, 0< c → c≤ c₁ → ∃ N₀:ℕ, ∀ (N:ℕ) (p:ℝ), N₀≤ N → (N:ℝ)^(-(1/2:ℝ)+δ)≤ p → p≤(N:ℝ)^(-(1/4:ℝ)) →
  let E := (univ:Finset (Fin N)).sym2.filter (¬·.IsDiag)
  let Tr := (fun (C:SimpleGraph (Fin N)) (U:Finset (Fin N)) => ∀ (m:ℕ) (T:SimpleGraph (Fin m)), 1≤ m → (m:ℝ)≤ c*N →
    T.IsTree → T.maxDegree≤400*ℓ → ∃ ψ:Fin m × Fin (400*ℓ) ↪ U, ∀ x y, ((x.1=y.1 ∧ x.2≠y.2) ∨ T.Adj x.1 y.1) → C.Adj (ψ x).1 (ψ y).1)
  ∃ B:Finset (Finset (Sym2 (Fin N))), ∑ S ∈ B, p^#S*(1-p)^#(E\S) ≤ 1/100 ∧ ∀ S ⊆ E, S ∉ B →
  ∀ Γ R C F:SimpleGraph (Fin N), (C=R ∨ C=Γ\R) → F≤ fromEdgeSet ↑S → F≤ C → ∀ (P:Fin 21 → Finset (Fin N)) (m:ℕ),
  (∀ i j, i≠j → Disjoint (P i) (P j)) → (∀ i, #(P i)=m) → η*N≤ m → ∀ ε:ℝ, 0< ε → ε≤ e →
  (∀ i j, i≠j → (¬∃ U ⊆ P i, ∃ W ⊆ P j, ε*#(P i)≤ #U ∧ ε*#(P j)≤ #W ∧ ε*p≤|(F.edgeDensity U W:ℝ)-F.edgeDensity (P i) (P j)|) ∧
    τ*p≤(F.edgeDensity (P i) (P j):ℝ)) → (∀ U ⊆ P (Fin.last 20), η*N/2≤ #U → Tr C U) →
  ∃ (G:SimpleGraph (Fin N)) (V:Fin 10 → Fin 2 → Finset (Fin N)) (W:Finset (Fin N)) (n:ℕ) (q d K:ℝ),
  (G≤ R ∨ G≤ Γ\R) ∧ 0< q ∧ 0< d ∧ 0< K ∧ 16*c*N*q< n*d ∧ 3*K/q≤ n*d/4 ∧ 1≤ n*d/20 ∧ 2*c*N≤ #W ∧ (∀ a b, #(V a b)=n ∧ Disjoint (V a b) W) ∧
  (∀ a b a' b', (a,b)≠(a',b') → Disjoint (V a b) (V a' b')) ∧ Tr G W ∧
  (∀ u a b, (u∈W ∨ ∃ a' b', a'≠a ∧ u∈V a' b') → n*d/2≤ #((V a b).filter (G.Adj u))) ∧
  (∀ U X:Finset (Fin N), K/q≤ #U → (#X:ℝ)≤ c*N → Disjoint X W → #((U ×ˢ X).filter (fun e => G.Adj e.1 e.2))≤4*#U*(c*N)*q) ∧
  ∀ (L:ℕ) [NeZero L], ℓ≤ L → (L:ℝ)≤ c*N → ∀ (k:Fin L → Fin 10) (b:Fin L → Fin 2) (u:Fin L → Fin N) (S:Fin L → Finset (Fin N)),
  (∀ r, k r≠k (r+1)) → (∀ x, #(univ.filter (u ·=x))≤3) → (∀ r, u r∈W ∨ ∃ a' b', a'≠k r ∧ a'≠k (r+1) ∧ a'≠k (r-1) ∧ u r∈V a' b') →
  (∀ r, S r ⊆ (V (k r) (b r)).filter (G.Adj (u r)) ∧ n*d/20≤ #(S r)) → ∃ f:Fin L ↪ Fin N, (∀ r, f r∈S r) ∧ ∀ r, G.Adj (f r) (f (r+1))

def H2 : Prop :=
  open scoped Classical in
 ∀ Q:(N:ℕ)→ℕ→ℝ→SimpleGraph (Fin N)→SimpleGraph (Fin N)→Prop,
  let Tr:=(fun (ℓ N:ℕ) (c:ℝ) (C:SimpleGraph (Fin N)) (U:Finset (Fin N))=>∀ (m:ℕ) (T:SimpleGraph (Fin m)),1≤ m→(m:ℝ)≤ c*N→
    T.IsTree→T.maxDegree≤400*ℓ→∃ ψ:Fin m×Fin (400*ℓ)↪U,∀ x y,(x.1=y.1∧x.2≠y.2∨T.Adj x.1 y.1)→C.Adj (ψ x).1 (ψ y).1)
  (∀ ℓ:ℕ,3≤ℓ→∀ δ τ:ℝ,0< δ→1< δ*(4*ℓ-6)→0< τ→τ≤1→∃ e:ℝ,0< e∧∀ η:ℝ,0< η→η≤1→∃ c₁:ℝ,0< c₁∧
  ∀ c:ℝ,0< c→c≤ c₁→∃ N₀:ℕ,∀ (N:ℕ) (p:ℝ),N₀≤ N→(N:ℝ)^(-(1/2:ℝ)+δ)≤ p→p≤(N:ℝ)^(-(1/4:ℝ))→
  let E:=(univ:Finset (Fin N)).sym2.filter (¬·.IsDiag)
  ∃ B:Finset (Finset (Sym2 (Fin N))),∑ S ∈ B,p^#S*(1-p)^#(E\S)≤1/100∧∀ S ⊆ E,S∉B→
  ∀ Γ R C F:SimpleGraph (Fin N),(C=R∨C=Γ\R)→F≤ fromEdgeSet ↑S→F≤ C→∀ (P:Fin 21→Finset (Fin N)) (m:ℕ),
  (∀ i j,i≠j→Disjoint (P i) (P j))→(∀ i,#(P i)=m)→η*N≤ m→∀ ε:ℝ,0< ε→ε≤ e→
  (∀ i j,i≠j→(¬∃ U ⊆ P i,∃ W ⊆ P j,ε*#(P i)≤ #U∧ε*#(P j)≤ #W∧ε*p≤|(F.edgeDensity U W:ℝ)-F.edgeDensity (P i) (P j)|)∧
    τ*p≤(F.edgeDensity (P i) (P j):ℝ))→(∀ U ⊆ P (Fin.last 20),η*N/2≤ #U→Tr ℓ N c C U)→Q N ℓ c Γ R)→
  (∀ C:ℕ,2≤ C→∀ η:ℝ,0< η→η≤1→∃ β:ℝ,0< β∧β≤1∧∃ t:ℝ,∀ (N:ℕ) (𝔅:Finset (Finset (Fin N))) (s:ℕ) (p:ℝ),0≤ p→p≤1→t≤ p*s→0< N→
  (∀ B∈𝔅,#B=C)→(∀ x y,x≠y→#(𝔅.filter fun B=>x∈B∧y∈B)≤1)→(∀ v,#(𝔅.filter fun B=>v∈B)=s)→
  ∑ S ∈ 𝔅.powerset.filter (fun S=>¬∃ (K:ℕ) (M:ℕ→Finset (Finset (Fin N))) (G:Finset ℕ),G⊆range K∧(∀ c,M c⊆S)∧
  (∀ c,∀ e∈M c,∀ f∈M c,e≠f→Disjoint e f)∧(∀ c d,c≠d→Disjoint (M c) (M d))∧(1-η)*(p*s)≤ #G∧(K:ℝ)≤ p*s∧
  ∀ c∈G,(N:ℝ)-C*#(M c)≤ η*N),p^#S*(1-p)^#(𝔅\S)≤ N*(Real.exp (-(β^2*p*s/6))+Real.exp (-(β^2*p*s/4))))→
  ∀ ℓ:ℕ,5≤ℓ→∀ δ:ℝ,0< δ→δ≤1/100→1< δ*(4*ℓ-6)→∀ α:ℝ,0< α→α≤1/2→∃ η:ℝ,0< η∧η≤1∧∃ c₁:ℝ,0< c₁∧∀ c:ℝ,0< c→c≤ c₁→
  ∃ q:ℕ,2≤ q∧∃ N₀:ℕ,∀ d:ℕ,N₀≤ q^d→let N:=q^d;∃ X:Finset (Sym2 (Fin N)),(#X:ℝ)≤(N:ℝ)^(3/2+2*δ)/2∧
  ∀ Γ:SimpleGraph (Fin N),(∀ u v,u≠v→s(u,v)∈X→Γ.Adj u v)→∀ R≤ Γ,∀ A B:SimpleGraph (Fin N),(A=R∧B=Γ\R∨A=Γ\R∧B=R)→
  ∀ U:Finset (Fin N),α*N≤ #U→¬Tr ℓ N c B U→(∀ S ⊆ U,η*N/2≤ #S→Tr ℓ N c A S)→Q N ℓ c Γ R

def H3 : Prop :=
  open scoped Classical in
 ∀ C:ℕ,2≤ C→∀ η:ℝ,0< η→η≤1→∃ β:ℝ,0< β∧β≤1∧∃ t:ℝ,∀ (N:ℕ) (𝔅:Finset (Finset (Fin N))) (s:ℕ) (p:ℝ),0≤ p→p≤1→t≤ p*s→0< N→
  (∀ B∈𝔅,#B=C)→(∀ x y,x≠y→#(𝔅.filter fun B=>x∈B∧y∈B)≤1)→(∀ v,#(𝔅.filter fun B=>v∈B)=s)→
  ∑ S ∈ 𝔅.powerset.filter (fun S=>¬∃ (K:ℕ) (M:ℕ→Finset (Finset (Fin N))) (G:Finset ℕ),G⊆range K∧(∀ c,M c⊆S)∧
  (∀ c,∀ e∈M c,∀ f∈M c,e≠f→Disjoint e f)∧(∀ c d,c≠d→Disjoint (M c) (M d))∧(1-η)*(p*s)≤ #G∧(K:ℝ)≤ p*s∧
  ∀ c∈G,(N:ℝ)-C*#(M c)≤ η*N),p^#S*(1-p)^#(𝔅\S)≤ N*(Real.exp (-(β^2*p*s/6))+Real.exp (-(β^2*p*s/4)))

def H4 : Prop :=
  open scoped Classical in
 ∀ Q:(N:ℕ)→ℕ→ℝ→SimpleGraph (Fin N)→SimpleGraph (Fin N)→Prop,
  let Tr:=(fun (ℓ N:ℕ) (c:ℝ) (C:SimpleGraph (Fin N)) (U:Finset (Fin N))=>∀ (m:ℕ) (T:SimpleGraph (Fin m)),1≤ m→(m:ℝ)≤ c*N→
    T.IsTree→T.maxDegree≤400*ℓ→∃ ψ:Fin m×Fin (400*ℓ)↪U,∀ x y,(x.1=y.1∧x.2≠y.2∨T.Adj x.1 y.1)→C.Adj (ψ x).1 (ψ y).1)
  (∀ ℓ:ℕ,3≤ℓ→∀ δ τ:ℝ,0< δ→1< δ*(4*ℓ-6)→0< τ→τ≤1→∃ e:ℝ,0< e∧∀ η:ℝ,0< η→η≤1→∃ c₁:ℝ,0< c₁∧
  ∀ c:ℝ,0< c→c≤ c₁→∃ N₀:ℕ,∀ (N:ℕ) (p:ℝ),N₀≤ N→(N:ℝ)^(-(1/2:ℝ)+δ)≤ p→p≤(N:ℝ)^(-(1/4:ℝ))→
  let E:=(univ:Finset (Fin N)).sym2.filter (¬·.IsDiag)
  ∃ B:Finset (Finset (Sym2 (Fin N))),∑ S ∈ B,p^#S*(1-p)^#(E\S)≤1/100∧∀ S ⊆ E,S∉B→
  ∀ Γ R C F:SimpleGraph (Fin N),(C=R∨C=Γ\R)→F≤ fromEdgeSet ↑S→F≤ C→∀ (P:Fin 21→Finset (Fin N)) (m:ℕ),
  (∀ i j,i≠j→Disjoint (P i) (P j))→(∀ i,#(P i)=m)→η*N≤ m→∀ ε:ℝ,0< ε→ε≤ e→
  (∀ i j,i≠j→(¬∃ U ⊆ P i,∃ W ⊆ P j,ε*#(P i)≤ #U∧ε*#(P j)≤ #W∧ε*p≤|(F.edgeDensity U W:ℝ)-F.edgeDensity (P i) (P j)|)∧
    τ*p≤(F.edgeDensity (P i) (P j):ℝ))→(∀ U ⊆ P (Fin.last 20),η*N/2≤ #U→Tr ℓ N c C U)→Q N ℓ c Γ R)→
  (∀ ℓ:ℕ,5≤ℓ→∀ δ:ℝ,0< δ→δ≤1/100→1< δ*(4*ℓ-6)→∀ α:ℝ,0< α→α≤1/2→∃ η:ℝ,0< η∧η≤1∧∃ c₁:ℝ,0< c₁∧∀ c:ℝ,0< c→c≤ c₁→
  ∃ q:ℕ,2≤ q∧∃ N₀:ℕ,∀ d:ℕ,N₀≤ q^d→let N:=q^d;∃ X:Finset (Sym2 (Fin N)),(#X:ℝ)≤(N:ℝ)^(3/2+2*δ)/2∧
  ∀ Γ:SimpleGraph (Fin N),(∀ u v,u≠v→s(u,v)∈X→Γ.Adj u v)→∀ R≤ Γ,∀ A B:SimpleGraph (Fin N),(A=R∧B=Γ\R∨A=Γ\R∧B=R)→
  ∀ U:Finset (Fin N),α*N≤ #U→¬Tr ℓ N c B U→(∀ S ⊆ U,η*N/2≤ #S→Tr ℓ N c A S)→Q N ℓ c Γ R)→
  ∀ ℓ:ℕ,5≤ℓ→∀ δ:ℝ,0< δ→δ≤1/100→1< δ*(4*ℓ-6)→∃ c:ℝ,0< c∧∃ q:ℕ,2≤ q∧∃ N₀:ℕ,∀ d:ℕ,N₀≤ q^d→let N:=q^d;
  ∃ Γ:SimpleGraph (Fin N),(Γ.edgeSet.ncard:ℝ)≤(N:ℝ)^(3/2+2*δ)∧∀ R:SimpleGraph (Fin N),R≤ Γ→Q N ℓ c Γ R

theorem bodyT {N' N : ℕ} (f : Fin N' ↪ Fin N) (ℓ : ℕ) {c' c : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hcc : c * N ≤ c' * N') (Γ' : SimpleGraph (Fin N')) (R : SimpleGraph (Fin N))
    (B : (N : ℕ) → ℕ → ℝ → SimpleGraph (Fin N) → SimpleGraph (Fin N) → Prop)
    (hB : ∀ (N : ℕ) (ℓ : ℕ) (c : ℝ) (Γ R : SimpleGraph (Fin N)), B N ℓ c Γ R ↔
      open scoped Classical in
      ∃ (F₀ : SimpleGraph (Fin N)) (V : Fin 10 → Fin 2 → Finset (Fin N)) (V₂₁ : Finset (Fin N))
      (nt : ℕ) (p d K₀ : ℝ),
      (F₀ ≤ R ∨ F₀ ≤ Γ \ R) ∧ 0 < p ∧ 0 < d ∧ 0 < K₀ ∧
      16 * c * N * p < nt * d ∧ 3 * K₀ / p ≤ nt * d / 4 ∧ 1 ≤ nt * d / 20 ∧
      2 * c * N ≤ V₂₁.card ∧ (∀ a b, (V a b).card = nt ∧ Disjoint (V a b) V₂₁) ∧
      (∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (V a₁ b₁) (V a₂ b₂)) ∧
      (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * N →
      T.IsTree → T.maxDegree ≤ 400 * ℓ →
      ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁,
      ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F₀.Adj (ψ x).1 (ψ y).1) ∧
      (∀ u a b, (u ∈ V₂₁ ∨ ∃ a' b', a' ≠ a ∧ u ∈ V a' b') →
      nt * d / 2 ≤ ((V a b).filter (F₀.Adj u)).card) ∧
      (∀ U' X' : Finset (Fin N), K₀ / p ≤ U'.card → (X'.card : ℝ) ≤ c * N →
      Disjoint X' V₂₁ →
      ((U' ×ˢ X').filter (fun e => F₀.Adj e.1 e.2)).card ≤ 4 * U'.card * (c * N) * p) ∧
      (∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c * N →
      ∀ (col : Fin L → Fin 10) (bit : Fin L → Fin 2) (u : Fin L → Fin N)
      (S : Fin L → Finset (Fin N)),
      (∀ r, col r ≠ col (r + 1)) →
      (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
      (∀ r, u r ∈ V₂₁ ∨ ∃ a' b', a' ≠ col r ∧ a' ≠ col (r + 1) ∧ a' ≠ col (r - 1) ∧ u r ∈ V a' b') →
      (∀ r, S r ⊆ (V (col r) (bit r)).filter (F₀.Adj (u r)) ∧ nt * d / 20 ≤ (S r).card) →
      ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀.Adj (f r) (f (r + 1))))
    (h : B N' ℓ c' Γ' (R.comap f)) : B N ℓ c (Γ'.map f) R := by
  classical
  rw [hB] at h ⊢
  obtain ⟨F₀, V, V₂₁, nt, p, d, K₀, hF, hp, hd, hK, h16, h3K, h1, hV21, hVc, hVd, htree, hdeg, hUX,
    hcyc⟩ := h
  have hcN : 0 < c * N := by positivity
  have hcN' : 0 < c' * N' := lt_of_lt_of_le hcN hcc
  set lam : ℝ := c' * N' / (c * N) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hcN]; linarith
  have e : c * N * lam = c' * N' := by rw [hlam]; field_simp
  -- `K₀ / p ≤ N'`
  have hV21ne : V₂₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < V₂₁.card := by linarith
    exact_mod_cast this
  obtain ⟨u₀, hu₀⟩ := hV21ne
  have hdeg0 := hdeg u₀ 0 0 (Or.inl hu₀)
  have hnt : (((V 0 0).filter (F₀.Adj u₀)).card : ℝ) ≤ nt := by
    have := card_le_card (filter_subset (F₀.Adj u₀) (V 0 0))
    rw [(hVc 0 0).1] at this
    exact_mod_cast this
  have hntN : (nt : ℝ) ≤ N' := by
    have := card_le_univ (V 0 0)
    rw [(hVc 0 0).1, Fintype.card_fin] at this
    exact_mod_cast this
  have hKp : K₀ / p ≤ N' := by
    have h3 : 3 * (K₀ / p) = 3 * K₀ / p := by ring
    nlinarith
  refine ⟨F₀.map f, fun a b => (V a b).map f, V₂₁.map f, nt, p * lam, d, K₀ * lam, ?_, by positivity, hd,
    by positivity, ?_, ?_, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hF with hF | hF
    · left
      intro u v huv
      obtain ⟨u', v', h', rfl, rfl⟩ := (SimpleGraph.map_adj f _ _ _).mp huv
      exact hF h'
    · right
      intro u v huv
      obtain ⟨u', v', h', rfl, rfl⟩ := (SimpleGraph.map_adj f _ _ _).mp huv
      have h2 := (SimpleGraph.sdiff_adj _ _ _ _).mp (hF h')
      exact (SimpleGraph.sdiff_adj _ _ _ _).mpr ⟨SimpleGraph.map_adj_apply.mpr h2.1, h2.2⟩
  · have : 16 * c * N * (p * lam) = 16 * c' * N' * p := by linear_combination 16 * p * e
    rw [this]; exact h16
  · have : 3 * (K₀ * lam) / (p * lam) = 3 * K₀ / p := by
      rw [mul_div_assoc, mul_div_mul_right _ _ hlam0.ne', ← mul_div_assoc]
    rw [this]; exact h3K
  · rw [card_map]; linarith
  · intro a b
    exact ⟨by rw [card_map]; exact (hVc a b).1, (disjoint_map f).mpr (hVc a b).2⟩
  · intro a₁ b₁ a₂ b₂ hne
    exact (disjoint_map f).mpr (hVd a₁ b₁ a₂ b₂ hne)
  · intro m T hm hmc hT hTd
    obtain ⟨ψ, hψ⟩ := htree m T hm (hmc.trans hcc) hT hTd
    refine ⟨ψ.trans ⟨fun x => ⟨f x.1, mem_map_of_mem f x.2⟩, fun x y hxy =>
      Subtype.ext (f.injective (congrArg Subtype.val hxy))⟩, fun x y hxy => ?_⟩
    show (F₀.map f).Adj (f (ψ x).1) (f (ψ y).1)
    exact SimpleGraph.map_adj_apply.mpr (hψ x y hxy)
  · intro u a b hu
    obtain ⟨u', hu'⟩ : ∃ u', f u' = u ∧ (u' ∈ V₂₁ ∨ ∃ a' b', a' ≠ a ∧ u' ∈ V a' b') := by
      rcases hu with hu | ⟨a', b', ha', hu⟩
      · obtain ⟨u', h1', rfl⟩ := mem_map.mp hu
        exact ⟨u', rfl, Or.inl h1'⟩
      · obtain ⟨u', h1', rfl⟩ := mem_map.mp hu
        exact ⟨u', rfl, Or.inr ⟨a', b', ha', h1'⟩⟩
    obtain ⟨rfl, hu''⟩ := hu'
    refine (hdeg u' a b hu'').trans (le_of_eq ?_)
    beta_reduce
    rw [Finset.filter_congr_decidable (Finset.map f (V a b))]
    rw [filter_map, card_map]
    exact congrArg _ (congrArg card (filter_congr fun x _ => SimpleGraph.map_adj_apply.symm))
  · intro U X hU hX hXd
    rw [Finset.filter_congr_decidable (U ×ˢ X)]
    have hU' : K₀ / p ≤ #U := by
      have : K₀ * lam / (p * lam) = K₀ / p := mul_div_mul_right _ _ hlam0.ne'
      rw [this] at hU; exact hU
    set U₀ : Finset (Fin N') := univ.filter fun w => f w ∈ U with hU₀
    set X₀ : Finset (Fin N') := univ.filter fun w => f w ∈ X with hX₀
    have hU₀c : #U₀ ≤ #U := by
      refine (card_map f).symm.trans_le (card_le_card fun x hx => ?_)
      exact by
        obtain ⟨w, hw, rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hw).2
    have hX₀c : #X₀ ≤ #X := by
      refine (card_map f).symm.trans_le (card_le_card fun x hx => ?_)
      exact by
        obtain ⟨w, hw, rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hw).2
    have hX₀d : Disjoint X₀ V₂₁ := by
      refine Finset.disjoint_left.mpr fun w hw hwV => ?_
      exact Finset.disjoint_left.mp hXd (mem_filter.mp hw).2 (mem_map_of_mem f hwV)
    have hX₀R : (X₀.card : ℝ) ≤ c' * N' := by
      have : (X₀.card : ℝ) ≤ X.card := by exact_mod_cast hX₀c
      linarith
    -- reduce to `Fin N'`
    have hsub : (U ×ˢ X).filter (fun e => (F₀.map f).Adj e.1 e.2) ⊆
        ((U₀ ×ˢ X₀).filter (fun e => F₀.Adj e.1 e.2)).image (fun e => (f e.1, f e.2)) := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_filter.mp he
      obtain ⟨hu, hx⟩ := mem_product.mp he1
      obtain ⟨u', x', h', hu', hx'⟩ := (SimpleGraph.map_adj f _ _ _).mp he2
      refine mem_image.mpr ⟨(u', x'), mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, h'⟩, ?_⟩
      · rw [hu']; exact hu
      · rw [hx']; exact hx
      · rw [hu', hx']
    have hcnt : (((U ×ˢ X).filter (fun e => (F₀.map f).Adj e.1 e.2)).card : ℝ) ≤
        ((U₀ ×ˢ X₀).filter (fun e => F₀.Adj e.1 e.2)).card := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    have htarget : 4 * (U.card : ℝ) * (c' * N') * p = 4 * U.card * (c * N) * (p * lam) := by
      linear_combination (-4 * (U.card : ℝ) * p) * e
    rw [← htarget]
    refine hcnt.trans ?_
    by_cases hbig : K₀ / p ≤ #U₀
    · refine (hUX U₀ X₀ hbig hX₀R hX₀d).trans ?_
      have : (U₀.card : ℝ) ≤ U.card := by exact_mod_cast hU₀c
      have : 0 ≤ c' * N' * p := by positivity
      nlinarith
    · push_neg at hbig
      set k : ℕ := ⌈K₀ / p⌉₊ with hk
      have hk1 : #U₀ ≤ k := by
        have : (#U₀ : ℝ) ≤ k := hbig.le.trans (Nat.le_ceil _)
        exact_mod_cast this
      have hk2 : k ≤ #(univ : Finset (Fin N')) := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.ceil_le.mpr hKp
      have hkU : k ≤ #U := Nat.ceil_le.mpr hU'
      obtain ⟨U₁, hU₀₁, -, hU₁c⟩ := Finset.exists_subsuperset_card_eq (subset_univ U₀) hk1 hk2
      have hU₁ : K₀ / p ≤ #U₁ := by rw [hU₁c]; exact Nat.le_ceil _
      have hmono : ((U₀ ×ˢ X₀).filter (fun e => F₀.Adj e.1 e.2)).card ≤
          ((U₁ ×ˢ X₀).filter (fun e => F₀.Adj e.1 e.2)).card :=
        card_le_card (filter_subset_filter _ (product_subset_product hU₀₁ subset_rfl))
      have hmonoR : (((U₀ ×ˢ X₀).filter (fun e => F₀.Adj e.1 e.2)).card : ℝ) ≤
          ((U₁ ×ˢ X₀).filter (fun e => F₀.Adj e.1 e.2)).card := by exact_mod_cast hmono
      refine hmonoR.trans ((hUX U₁ X₀ hU₁ hX₀R hX₀d).trans ?_)
      have : (U₁.card : ℝ) ≤ U.card := by rw [hU₁c]; exact_mod_cast hkU
      have : 0 ≤ c' * N' * p := by positivity
      nlinarith
  · intro L _ hL hLc col bit u S hcol hmult hu hS
    have hex : ∀ r, ∃ w, f w = u r := by
      intro r
      rcases hu r with h' | ⟨a', b', -, -, -, h'⟩
      · obtain ⟨w, -, hw⟩ := mem_map.mp h'
        exact ⟨w, hw⟩
      · obtain ⟨w, -, hw⟩ := mem_map.mp h'
        exact ⟨w, hw⟩
    choose u' hu' using hex
    set S' : Fin L → Finset (Fin N') := fun r => univ.filter fun w => f w ∈ S r with hS'
    obtain ⟨g, hg1, hg2⟩ := hcyc L hL (hLc.trans hcc) col bit u' S' hcol
      (fun x => by
        refine (card_le_card fun r hr => ?_).trans (hmult (f x))
        have h' := (mem_filter.mp hr).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [← hu' r, h'])
      (fun r => by
        rcases hu r with h' | ⟨a', b', h2, h3, h4, h'⟩
        · rw [← hu' r] at h'
          exact Or.inl ((mem_map' f).mp h')
        · rw [← hu' r] at h'
          exact Or.inr ⟨a', b', h2, h3, h4, (mem_map' f).mp h'⟩)
      (fun r => by
        obtain ⟨hS1, hS2⟩ := hS r
        refine ⟨fun w hw => ?_, ?_⟩
        · have hw' := hS1 (mem_filter.mp hw).2
          rw [Finset.filter_congr_decidable] at hw'
          obtain ⟨hw1, hw2⟩ := mem_filter.mp hw'
          rw [← hu' r] at hw2
          exact mem_filter.mpr ⟨(mem_map' f).mp hw1, SimpleGraph.map_adj_apply.mp hw2⟩
        · refine hS2.trans ?_
          have : #(S r) ≤ #(S' r) := by
            refine (card_le_card fun x hx => ?_).trans (card_map f).le
            have hx' := hS1 hx
            rw [Finset.filter_congr_decidable] at hx'
            obtain ⟨w, -, rfl⟩ := mem_map.mp (mem_filter.mp hx').1
            exact mem_map_of_mem f (mem_filter.mpr ⟨mem_univ _, hx⟩)
          exact_mod_cast this)
    refine ⟨g.trans f, fun r => (mem_filter.mp (hg1 r)).2, fun r => ?_⟩
    show (F₀.map f).Adj (f (g r)) (f (g (r + 1)))
    exact SimpleGraph.map_adj_apply.mpr (hg2 r)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2.H2 := by
  intro h1 h2 h3 h4
  let B : (N : ℕ) → ℕ → ℝ → SimpleGraph (Fin N) → SimpleGraph (Fin N) → Prop := fun N ℓ c Γ R =>
    open scoped Classical in
    ∃ (F₀ : SimpleGraph (Fin N)) (V : Fin 10 → Fin 2 → Finset (Fin N)) (V₂₁ : Finset (Fin N))
      (nt : ℕ) (p d K₀ : ℝ),
      (F₀ ≤ R ∨ F₀ ≤ Γ \ R) ∧ 0 < p ∧ 0 < d ∧ 0 < K₀ ∧
      16 * c * N * p < nt * d ∧ 3 * K₀ / p ≤ nt * d / 4 ∧ 1 ≤ nt * d / 20 ∧
      2 * c * N ≤ V₂₁.card ∧ (∀ a b, (V a b).card = nt ∧ Disjoint (V a b) V₂₁) ∧
      (∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (V a₁ b₁) (V a₂ b₂)) ∧
      (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * N →
      T.IsTree → T.maxDegree ≤ 400 * ℓ →
      ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁,
      ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F₀.Adj (ψ x).1 (ψ y).1) ∧
      (∀ u a b, (u ∈ V₂₁ ∨ ∃ a' b', a' ≠ a ∧ u ∈ V a' b') →
      nt * d / 2 ≤ ((V a b).filter (F₀.Adj u)).card) ∧
      (∀ U' X' : Finset (Fin N), K₀ / p ≤ U'.card → (X'.card : ℝ) ≤ c * N →
      Disjoint X' V₂₁ →
      ((U' ×ˢ X').filter (fun e => F₀.Adj e.1 e.2)).card ≤ 4 * U'.card * (c * N) * p) ∧
      (∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c * N →
      ∀ (col : Fin L → Fin 10) (bit : Fin L → Fin 2) (u : Fin L → Fin N)
      (S : Fin L → Finset (Fin N)),
      (∀ r, col r ≠ col (r + 1)) →
      (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
      (∀ r, u r ∈ V₂₁ ∨ ∃ a' b', a' ≠ col r ∧ a' ≠ col (r + 1) ∧ a' ≠ col (r - 1) ∧ u r ∈ V a' b') →
      (∀ r, S r ⊆ (V (col r) (bit r)).filter (F₀.Adj (u r)) ∧ nt * d / 20 ≤ (S r).card) →
      ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀.Adj (f r) (f (r + 1)))
  delta H1 H2 H3 H4 at h1 h2 h3 h4
  have key := h4 B h1 (h2 B h1 h3)
  unfold OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2.H2
  intro δ hδ hδ1 ℓ hℓ hδℓ
  obtain ⟨c', hc', q, hq2, N₀, hcore⟩ := key ℓ hℓ δ hδ hδ1 hδℓ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨c' / q, q * (N₀ + 1), by positivity, fun N hN => ?_⟩
  have hN0 : N ≠ 0 := by
    have : 2 ≤ q * (N₀ + 1) := by nlinarith
    omega
  have hle : q ^ Nat.log q N ≤ N := Nat.pow_log_le_self q hN0
  have hlt : N < q * q ^ Nat.log q N := by
    have h := Nat.lt_pow_succ_log_self (by omega : 1 < q) N
    rw [Nat.succ_eq_add_one, pow_succ'] at h
    exact h
  have hd : N₀ ≤ q ^ Nat.log q N := by
    have h1 : q * (N₀ + 1) < q * q ^ Nat.log q N := lt_of_le_of_lt hN hlt
    have h2 : N₀ + 1 < q ^ Nat.log q N := by
      by_contra h
      push_neg at h
      have := Nat.mul_le_mul_left q h
      omega
    omega
  obtain ⟨Γ', hΓ'c, hΓ'⟩ := hcore (Nat.log q N) hd
  set f : Fin (q ^ Nat.log q N) ↪ Fin N := Fin.castLEEmb hle with hf
  refine ⟨Γ'.map f, ?_, fun R hR => ?_⟩
  · have hm : (Γ'.map f).edgeSet.ncard = Γ'.edgeSet.ncard := by
      rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]
    rw [hm]
    refine hΓ'c.trans ?_
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)
  · have hRc : R.comap f ≤ Γ' := fun u v h => SimpleGraph.map_adj_apply.mp (hR h)
    have hcc : c' / q * N ≤ c' * ((q ^ Nat.log q N : ℕ) : ℝ) := by
      have h1 : (N : ℝ) ≤ q * ((q ^ Nat.log q N : ℕ) : ℝ) := by
        have : N ≤ q * q ^ Nat.log q N := hlt.le
        exact_mod_cast this
      calc c' / q * N ≤ c' / q * (q * ((q ^ Nat.log q N : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c' * ((q ^ Nat.log q N : ℕ) : ℝ) := by field_simp
    exact bodyT f ℓ (by positivity) (by omega) hcc Γ' R B (fun _ _ _ _ _ => Iff.rfl) (hΓ' (R.comap f) hRc)

end OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2
