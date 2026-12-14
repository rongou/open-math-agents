import OMAStatements.S_oeis_a389646

/-! Sparse cuts can be split recursively. Apply two optimal cuts on the induced parts,
then flip one part to charge at most half the crossing edges.
The remaining induced graphs have every proper cut denser than 4/25.
The two subgoals distinguish 3-colourable cores and cores of higher chromatic number. -/
namespace OMA.R_oeis_a389646_R1
open Finset
section
variable {V : Type*} [DecidableEq V]
theorem glue (E : Finset (V × V)) (A B : Finset V) (hab : Disjoint A B)
    (f g : V → Bool) :
    ∃ c : V → Bool, 2 * (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E (A ∪ B) c ≤
      2 * (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E A f + 2 * (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E B g + (fun (E : Finset (V × V)) (A B : Finset V) => ∑ e ∈ E, if (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A) then 1 else (0 : ℕ)) E A B := by
  let p := fun x => if x ∈ A then f x else g x
  let q := fun x => if x ∈ A then f x else !(g x)
  have he : (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E (A ∪ B) p + (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E (A ∪ B) q =
      2 * (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E A f + 2 * (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E B g + (fun (E : Finset (V × V)) (A B : Finset V) => ∑ e ∈ E, if (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A) then 1 else (0 : ℕ)) E A B := by
    simp only [two_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have h₁ : e.1 ∈ A → e.1 ∉ B := fun h => Finset.disjoint_left.mp hab h
    have h₂ : e.2 ∈ A → e.2 ∉ B := fun h => Finset.disjoint_left.mp hab h
    by_cases ha : e.1 ∈ A <;> by_cases hb : e.2 ∈ A <;>
      by_cases hc : e.1 ∈ B <;> by_cases hd : e.2 ∈ B <;>
      simp_all [p,q] <;> cases f e.1 <;> cases f e.2 <;>
      cases g e.1 <;> cases g e.2 <;> decide
  by_cases h : (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E (A ∪ B) p ≤ (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E (A ∪ B) q
  · exact ⟨p, by omega⟩
  · exact ⟨q, by omega⟩

/-- It suffices to treat the induced subgraphs for which every proper cut has
edge density strictly greater than 4/25. -/
theorem of_dense_cuts (E : Finset (V × V)) (U : Finset V)
    (core : ∀ S ⊆ U,
      (∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = S →
        4 * A.card * B.card < 25 * (fun (E : Finset (V × V)) (A B : Finset V) => ∑ e ∈ E, if (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A) then 1 else (0 : ℕ)) E A B) →
      ∃ c : V → Bool, 25 * (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E S c ≤ S.card ^ 2) :
    ∃ c : V → Bool, 25 * (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E U c ≤ U.card ^ 2 := by
  classical
  suffices hh : ∀ k (S : Finset V), S.card = k → S ⊆ U →
      ∃ c : V → Bool, 25 * (fun (E : Finset (V × V)) (U : Finset V) (c : V → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) E S c ≤ S.card ^ 2 by
    exact hh _ U rfl (by rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hk hSU
    by_cases hcore : ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
        A ∪ B = S → 4 * A.card * B.card < 25 * (fun (E : Finset (V × V)) (A B : Finset V) => ∑ e ∈ E, if (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A) then 1 else (0 : ℕ)) E A B
    · exact core S hSU hcore
    push Not at hcore
    obtain ⟨A,B,hA,hB,hd,rfl,hcut⟩ := hcore
    have hc := Finset.card_union_of_disjoint hd
    have ha := Finset.card_pos.mpr hA
    have hb := Finset.card_pos.mpr hB
    obtain ⟨f,hf⟩ := ih _ (by omega : A.card < k) A rfl (Finset.subset_union_left.trans hSU)
    obtain ⟨g,hg⟩ := ih _ (by omega : B.card < k) B rfl (Finset.subset_union_right.trans hSU)
    obtain ⟨c,hc'⟩ := glue E A B hd f g
    refine ⟨c, ?_⟩
    rw [hc]
    nlinarith only [hf,hg,hc',hcut]
end
theorem realize {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Bool)
    (h : 25 * (fun (E : Finset ((Fin n) × (Fin n))) (U : Finset (Fin n)) (c : (Fin n) → Bool) => ∑ e ∈ E, if e.1 ∈ U ∧ e.2 ∈ U ∧ c e.1 = c e.2 then 1 else (0 : ℕ)) (univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2)) univ c ≤ n^2) :
    ∃ S : Set (Sym2 (Fin n)), S ⊆ G.edgeSet ∧ 25 * S.ncard ≤ n ^ 2 ∧
      (G.deleteEdges S).Colorable 2 := by
  classical
  let M := univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ c e.1 = c e.2)
  let F := M.image (fun e => s(e.1,e.2))
  refine ⟨↑F, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (show e ∈ F from he)
    exact G.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2.2.1
  · have hm : 25*M.card ≤ n^2 := by
      simpa [M,Finset.sum_boole,Finset.filter_filter,and_assoc] using h
    rw [Set.ncard_coe_finset]
    exact (Nat.mul_le_mul_left 25 (Finset.card_image_le (s := M)
      (f := fun e => s(e.1,e.2)) )).trans hm
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if c v then (1 : Fin 2) else 0) ?_⟩
    intro v w hw he
    have hab := G.deleteEdges_adj.mp hw
    have col : c v = c w := by
      cases hv : c v <;> cases hw' : c w <;> simp_all
    apply hab.2
    rcases lt_or_gt_of_ne hab.1.ne with hl | hl
    · exact Finset.mem_image.mpr ⟨(v,w), by simpa [M] using And.intro hl ⟨hab.1,col⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(w,v), by simpa [M] using And.intro hl ⟨hab.1.symm,col.symm⟩, Sym2.eq_swap⟩

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree 3 →
    ∀ S : Finset (Fin n),
    (∀ A B : Finset (Fin n), A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = S →
      4*A.card*B.card < 25*(∑ e ∈ ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)), if (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A) then 1 else (0:ℕ))) →
    (G.induce (↑S : Set (Fin n))).Colorable 3 →
    ∃ c : Fin n → Bool, 25*(∑ e ∈ ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)), if e.1 ∈ S ∧ e.2 ∈ S ∧ c e.1 = c e.2 then 1 else (0:ℕ)) ≤ S.card^2

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree 3 →
    ∀ S : Finset (Fin n),
    (∀ A B : Finset (Fin n), A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = S →
      4*A.card*B.card < 25*(∑ e ∈ ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)), if (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A) then 1 else (0:ℕ))) →
    ¬ (G.induce (↑S : Set (Fin n))).Colorable 3 →
    ∃ c : Fin n → Bool, 25*(∑ e ∈ ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)), if e.1 ∈ S ∧ e.2 ∈ S ∧ c e.1 = c e.2 then 1 else (0:ℕ)) ≤ S.card^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389646.main := by
  classical
  intro h₁ h₂ n G ht
  let E := ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2))
  obtain ⟨c,hc⟩ := of_dense_cuts E univ (by
    intro S _ hs
    by_cases h : (G.induce (↑S : Set (Fin n))).Colorable 3
    · exact h₁ n G ht S hs h
    · exact h₂ n G ht S hs h)
  exact realize G c (by simpa using hc)

end OMA.R_oeis_a389646_R1
