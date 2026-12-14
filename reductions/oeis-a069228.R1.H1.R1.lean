import OMAReductions.R_oeis_a069228_R1

/-! Classify the possible first entries into the 36-cycle through (44,117).
An off-cycle predecessor must itself admit four successive predecessor steps,
except at the beginning of the sequence, which is checked directly. -/
namespace OMA.R_oeis_a069228_R1_H1_R1
open OMA.S_oeis_a069228
open OMA.R_oeis_a069228_R1 (pair_bounds predecessor_bound)

private abbrev Pair := ℕ × ℕ
private def state (n : ℕ) : Pair := (a (n+2), a (n+3))
private def step (t : Pair) : Pair := (t.2,(t.2+t.1)/(t.2+t.1).gcd 4)
private theorem advance (n : ℕ) : step (state n) = state (n+1) := rfl

private def cycle : List Pair :=
  [(44,117),(117,161),(161,139),(139,75),(75,107),(107,91),(91,99),
   (99,95),(95,97),(97,48),(48,145),(145,193),(193,169),(169,181),
   (181,175),(175,89),(89,66),(66,155),(155,221),(221,94),(94,315),
   (315,409),(409,181),(181,295),(295,119),(119,207),(207,163),
   (163,185),(185,87),(87,68),(68,155),(155,223),(223,189),(189,103),
   (103,73),(73,44)]

private def oddEntries : List Pair :=
  [(205,117),(241,145),(257,107),(287,155),(291,155),
   (395,161),(445,207),(483,193),(503,315),(533,223)]

/-- The only possible entrance with an even first coordinate. -/
def H1 : Prop := ∀ n : ℕ, (a (n+2),a (n+3)) ≠ (32,75)

/-- The ten possible entrances with odd first coordinate. -/
def H2 : Prop := ∀ n : ℕ, (a (n+2),a (n+3)) ∉ oddEntries

private def parents (s : Pair) : List Pair :=
  (([1,2,4] : List ℕ).map fun d => (d*s.2-s.1,s.1)).filter fun t =>
    decide (2 ≤ t.1 ∧ 2 ≤ t.2 ∧ t.1 ≤ 4*t.2 ∧ t.1.Coprime t.2 ∧ step t = s)

private lemma parent_complete (n : ℕ) : state n ∈ parents (state (n+1)) := by
  let d := ((state n).2+(state n).1).gcd 4
  have hd : d ∣ 4 := Nat.gcd_dvd_right _ _
  have bound : d ≤ 4 := Nat.le_of_dvd (by decide) hd
  have choice : d ∈ ([1,2,4] : List ℕ) := by
    interval_cases d <;> first | decide | norm_num at hd
  have prod : d * (state (n+1)).2 = (state n).2 + (state n).1 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have fst : (state (n+1)).1 = (state n).2 := rfl
  obtain ⟨px,py,cop⟩ := pair_bounds n
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨d,choice,Prod.ext ?_ fst⟩,
    decide_eq_true ⟨px,py,predecessor_bound n,cop,advance n⟩⟩
  change d * (state (n+1)).2 - (state (n+1)).1 = (state n).1
  omega

private def viable : ℕ → Pair → Bool
  | 0,_ => true
  | k+1,t => (parents t).any (viable k)

private theorem viable_actual (k n : ℕ) (h : k ≤ n) : viable k (state n) = true := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => exact List.any_eq_true.mpr ⟨state n,parent_complete n,ih n (by omega)⟩

private def candidates := cycle.flatMap parents

/-- Exhaustive backward certificate for every possible off-cycle entrance. -/
private theorem frontier : candidates.all (fun t => decide (t ∈ cycle ∨
    viable 4 t ≠ true ∨ t=(32,75) ∨ t ∈ oddEntries)) = true := by decide +kernel

private theorem early : ∀ i : Fin 5, state i.val ∉ cycle := by decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a069228_R1.H1 := by
  intro evenGate oddGates
  have outside : ∀ n : ℕ, state n ∉ cycle := by
    intro n
    induction n with
    | zero => exact early 0
    | succ n ih =>
      by_cases short : n < 4
      · exact early ⟨n+1,by omega⟩
      intro entry
      have cand : state n ∈ candidates := List.mem_flatMap.mpr ⟨state (n+1),entry,parent_complete n⟩
      rcases of_decide_eq_true (List.all_eq_true.mp frontier _ cand) with
        already | impossible | even | odd
      · exact ih already
      · exact impossible (viable_actual 4 n (by omega))
      · exact evenGate n even
      · exact oddGates n odd
  intro n eq
  apply outside n
  change state n = (44,117) at eq
  rw [eq]
  decide

private def reaches : ℕ → Pair → Bool
  | 0,t => decide (t=(44,117))
  | k+1,t => decide (t=(44,117)) || reaches k (step t)

private theorem reaches_sound (k n : ℕ) (h : reaches k (state n)=true) :
    ∃ j, state (n+j)=(44,117) := by
  induction k generalizing n with
  | zero => exact ⟨0,of_decide_eq_true h⟩
  | succ k ih =>
    obtain now | later := Bool.or_eq_true_iff.mp h
    · exact ⟨0,of_decide_eq_true now⟩
    · obtain ⟨j,hj⟩ := ih (n+1) (by simpa only [advance] using later)
      exact ⟨j+1,by rw [show n+(j+1) = n+1+j by omega]; exact hj⟩

/-- Each of the eleven retained entrances leads to the target, so the two
new obligations are necessary as well as sufficient. -/
theorem exact_reduction : OMA.R_oeis_a069228_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro avoid
    have cert : ((32,75)::oddEntries).all (reaches 36) = true := by decide +kernel
    have deny (n : ℕ) (mem : state n ∈ (32,75)::oddEntries) : False := by
      obtain ⟨j,hj⟩ := reaches_sound 36 n (List.all_eq_true.mp cert _ mem)
      exact avoid (n+j) hj
    exact ⟨fun n eq => deny n (List.mem_cons.mpr (Or.inl eq)),
      fun n h => deny n (List.mem_cons_of_mem _ h)⟩
  · rintro ⟨he,ho⟩
    exact main he ho

end OMA.R_oeis_a069228_R1_H1_R1
