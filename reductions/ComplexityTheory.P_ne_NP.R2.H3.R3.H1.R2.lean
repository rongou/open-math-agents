import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3

-- Credit: @NotoriousPyro

/-! Specialize the heart/petals split of Impagliazzo, Paturi and Zane,
   JCSS 2001, Theorem 1 and procedure Reduce, to ordered pairs.
   Instead of a recursive tree, enumerate short lists of pairs. The output
   of the search records only the union of their third-literal rows.

   On a satisfying assignment, whenever two false literals have more than
   t^2 uncovered third literals, those literals must all be true. There
   are only t^4 true literals, so at most t^2 such choices suffice. -/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2

open ComplexityTheory

private lemma shortList {k : ℕ} (B : ℕ)
    (row : Fin (2*k) → Fin (2*k) → Finset (Fin (2*k)))
    (w : ℕ → Bool) :
    let lit := fun (i : Fin (2*k)) => w (i.val/2) ^^ decide (i.val%2=1)
    let S := fun (D : List (Fin (2*k) × Fin (2*k))) =>
      D.toFinset.biUnion (fun p => row p.1 p.2)
    (∀ i j l, l ∈ row i j → lit i = true ∨ lit j = true ∨ lit l = true) →
      ∃ D, D.length*(B+1) ≤ k ∧ (∀ l ∈ S D, lit l = true) ∧
        ∀ i j, B < (row i j \ S D).card → lit i = true ∨ lit j = true := by
  intro lit S hw
  let Route := List (Fin (2*k) × Fin (2*k))
  have bound (D : Route) (h : ∀ l ∈ S D, lit l = true) : (S D).card ≤ k := by
    let f := fun l : Fin (2*k) => l.val/2
    have sub : (S D).image f ⊆ Finset.range k := by
      intro i hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (by unfold f; omega)
    have inj : Set.InjOn f ↑(S D) := by
      intro a ha b hb he
      have hua := h a ha
      have hub := h b hb
      unfold f at he
      unfold lit at hua hub
      rw [he] at hua
      cases hbit : w (b.val/2) <;> simp [hbit] at hua hub <;> omega
    have le := Finset.card_le_card sub
    rwa [Finset.card_image_of_injOn inj,Finset.card_range] at le
  suffices ∀ (fuel : ℕ) (D : Route), (∀ l ∈ S D, lit l = true) →
      D.length*(B+1) ≤ (S D).card → k < (S D).card + fuel →
        ∃ E : Route, E.length*(B+1) ≤ k ∧ (∀ l ∈ S E, lit l = true) ∧
          ∀ i j, B < (row i j \ S E).card → lit i = true ∨ lit j = true from
    this (k+1) [] (by simp [S]) (by simp) (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro D hu _ hf
    have := bound D hu
    omega
  | succ fuel ih =>
    intro D hu hs hf
    by_cases h : ∀ i j, B < (row i j \ S D).card → lit i = true ∨ lit j = true
    · exact ⟨D,hs.trans (bound D hu),hu,h⟩
    push Not at h
    obtain ⟨i,j,hhigh,hi,hj⟩ := h
    have union : S ((i,j)::D) = row i j ∪ S D := by simp [S]
    have count : (S ((i,j)::D)).card = (row i j \ S D).card + (S D).card := by
      rw [union,← Finset.sdiff_union_self_eq_union,Finset.card_union_of_disjoint
        Finset.sdiff_disjoint]
    apply ih ((i,j)::D)
    · rw [union]
      intro l hl
      rcases Finset.mem_union.mp hl with r|s
      · simpa [hi,hj] using hw i j l r
      · exact hu l s
    · rw [List.length_cons,Nat.succ_mul,count]
      omega
    · omega

/-- Use t^2 slots, each either blank or an ordered pair. -/
private lemma slots (t : ℕ) (ht : 0 < t) :
    ((2*t^4)^2+1)^(t^2) ≤ (2^(4*t^3+12))^2 := by
  have two : 2*t ≤ 2^t := by
    induction t with
    | zero => omega
    | succ a ih =>
      rw [pow_succ]
      by_cases ha : a = 0
      · subst a
        decide
      · have := ih (by omega)
        omega
  have h : 1 ≤ t^8 := Nat.succ_le_of_lt (by positivity)
  calc
    _ ≤ ((2*t)^8)^(t^2) := by
      apply Nat.pow_le_pow_left
      nlinarith
    _ ≤ ((2^t)^8)^(t^2) := Nat.pow_le_pow_left (Nat.pow_le_pow_left two _) _
    _ = 2^(8*t^3) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Hardness of partial witness recovery, only on satisfiable instances.
Select at most t^2 rows whose union extends to a satisfying assignment. For each
pair false there, at most t^2 third literals may remain unselected. -/
def H1 : Prop :=
  ¬ ∃ pick : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime pick ∧
    ∀ t : ℕ, 0 < t → ∀ M : List Bool, M.length = (2*t^4)^3 →
      let n := 2*t^4
      let row := fun (i j : Fin n) => Finset.univ.filter (fun l : Fin n =>
        (M[(i.val*n+j.val)*n+l.val]?).getD false = true)
      let lit := fun (w : ℕ → Bool) (i : Fin n) => w (i.val/2) ^^ decide (i.val%2=1)
      let solves := fun (w : ℕ → Bool) => ∀ i j l : Fin n, l ∈ row i j →
        lit w i = true ∨ lit w j = true ∨ lit w l = true
      let z := pick ((List.replicate t false,List.replicate (2^(4*t^3+12)) false),M)
      let S := Finset.univ.filter (fun l : Fin n => (z[l.val]?).getD false = true)
      (∃ w, solves w) → ∃ D : List (Fin n × Fin n), D.length ≤ t^2 ∧
        S = D.toFinset.biUnion (fun p => row p.1 p.2) ∧
        ∃ w, solves w ∧ (∀ l ∈ S, lit w l = true) ∧
          ∀ i j : Fin n, lit w i = false → lit w j = false → (row i j \ S).card ≤ t^2

/-- Bounded search with any polynomial-time predicate. A list selects a
union S of rows. Emit S as units, replace long residual rows by binary
clauses, and otherwise keep the residual row. If any list succeeds, output
the characteristic vector of the union for some successful list. -/
def H2 : Prop :=
  ∀ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test →
    ∃ pick : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime pick ∧
      ∀ t : ℕ, 0 < t → ∀ Z M : List Bool, M.length = (2*t^4)^3 →
        ((2*t^4)^2+1)^(t^2) ≤ Z.length^2 →
        let n := 2*t^4
        let P := (List.replicate t false,Z)
        let row := fun (N : List Bool) (i j : Fin n) => Finset.univ.filter (fun l : Fin n =>
          (N[(i.val*n+j.val)*n+l.val]?).getD false = true)
        let Route := List (Fin n × Fin n)
        let S := fun (D : Route) => D.toFinset.biUnion (fun p => row M p.1 p.2)
        ∃ gen : Route → List Bool,
          (∀ D, (gen D).length = n^3 ∧ ∀ i j : Fin n,
            row (gen D) i j = if (i = j ∧ i ∈ S D) ∨ t^2 < (row M i j \ S D).card
              then {j} else row M i j \ S D) ∧
          ((∃ D : Route, D.length ≤ t^2 ∧ test (P,gen D) = true) →
            ∃ D : Route, D.length ≤ t^2 ∧ test (P,gen D) = true ∧
              Finset.univ.filter (fun l : Fin n =>
                ((pick (P,M))[l.val]?).getD false = true) = S D)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3.H1 := by
  intro hard compile
  rintro ⟨test,poly,correct⟩
  obtain ⟨pick,time,search⟩ := compile test poly
  apply hard
  refine ⟨pick,time,?_⟩
  intro t ht M fits n row lit solves z S hsat
  let Z := List.replicate (2^(4*t^3+12)) false
  let P := (List.replicate t false,Z)
  let Route := List (Fin n × Fin n)
  let U := fun (D : Route) => D.toFinset.biUnion (fun p => row p.1 p.2)
  let rows := fun (N : List Bool) (i j : Fin n) => Finset.univ.filter (fun l : Fin n =>
    (N[(i.val*n+j.val)*n+l.val]?).getD false = true)
  obtain ⟨gen,shape,find⟩ := search t ht Z M fits (by simpa [Z] using slots t ht)
  have eqrow (D : Route) (i j : Fin n) :
      rows (gen D) i j = if (i = j ∧ i ∈ U D) ∨ t^2 < (row i j \ U D).card
        then {j} else row i j \ U D := (shape D).2 i j
  have works (D : Route) : test (P,gen D) = true ↔
      ∃ v : ℕ → Bool, ∀ i j l : Fin n, l ∈ rows (gen D) i j →
        lit v i = true ∨ lit v j = true ∨ lit v l = true := by
    refine (correct t ht (gen D) (shape D).1).trans ?_
    simp only [n,rows,lit,Finset.mem_filter,Finset.mem_univ,true_and,Bool.or_eq_true,or_assoc]
  have hit : ∃ D : Route, D.length ≤ t^2 ∧ test (P,gen D) = true := by
    obtain ⟨w,hw⟩ := hsat
    obtain ⟨D,hD,hu,hb⟩ := shortList (k := t^4) (t^2) row w hw
    have small : D.length ≤ t^2 := by
      by_contra! h
      nlinarith
    refine ⟨D,small,(works D).2 ⟨w,?_⟩⟩
    intro i j l hl
    rw [eqrow D i j] at hl
    by_cases h : (i = j ∧ i ∈ U D) ∨ t^2 < (row i j \ U D).card
    · rw [if_pos h] at hl
      rcases h with ⟨_,hi⟩|big
      · exact Or.inl (hu i hi)
      · exact (hb i j big).imp_right Or.inl
    · rw [if_neg h] at hl
      exact hw i j l (Finset.mem_sdiff.mp hl).1
  obtain ⟨D,small,ok,same⟩ := find hit
  obtain ⟨w,hw⟩ := (works D).1 ok
  refine ⟨D,small,same,w,?_⟩
  change S = U D at same
  rw [same]
  have pair (i j : Fin n) (h : (i = j ∧ i ∈ U D) ∨ t^2 < (row i j \ U D).card) :
      lit w i = true ∨ lit w j = true := by
    have hj : j ∈ rows (gen D) i j := by
      rw [eqrow D i j,if_pos h]
      exact Finset.mem_singleton_self _
    simpa only [or_self] using hw i j j hj
  have units : ∀ l ∈ U D, lit w l = true := by
    intro l hl
    exact or_self_iff.mp (pair l l (Or.inl ⟨rfl,hl⟩))
  refine ⟨?_,units,?_⟩
  · intro i j l hl
    by_cases h : (i = j ∧ i ∈ U D) ∨ t^2 < (row i j \ U D).card
    · exact (pair i j h).imp_right Or.inl
    by_cases hmem : l ∈ U D
    · exact Or.inr (Or.inr (units l hmem))
    apply hw i j l
    rw [eqrow D i j,if_neg h]
    exact Finset.mem_sdiff.mpr ⟨hl,hmem⟩
  · intro i j hi hj
    by_contra! big
    have := pair i j (Or.inr big)
    simp [hi,hj] at this

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2

