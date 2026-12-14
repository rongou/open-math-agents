import OMAStatements.S_mo_335819

open OMA.S_mo_335819

private def index {n} : Query n → Fin n
  | .component i | .entry i _ | .rowSupport i => i

private noncomputable def quiet {n} : (q : Query n) → Answer q
  | .component _ | .entry _ _ => (0 : ℝ)
  | .rowSupport _ => (∅ : Finset (Fin n))

/-- Follow zero replies. Only the rows read along this branch have to remain zero. -/
private theorem zero_branch {n k} (p : Program n k) :
    ∃ (s : Finset (Fin n)) (z : ℝ), s.card ≤ k ∧
      ∀ (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ),
        (∀ i ∈ s, u i = 0 ∧ ∀ j, M i j = 0) → p.run M u = z := by
  classical
  induction p with
  | stop z => exact ⟨∅,z,by simp,by intros; rfl⟩
  | ask q next ih =>
    obtain ⟨s,z,sz,h⟩ := ih (quiet q)
    refine ⟨insert (index q) s,z,(Finset.card_insert_le ..).trans (Nat.succ_le_succ sz),?_⟩
    intro M u data
    have hit := data (index q) (Finset.mem_insert_self ..)
    have ans : reply M u q = quiet q := by
      cases q with
      | component i => exact hit.1
      | entry i j => exact hit.2 j
      | rowSupport i =>
        change Finset.univ.filter (fun j => M i j ≠ 0) = ∅
        exact Finset.filter_eq_empty_iff.mpr (fun j _ => not_not_intro (hit.2 j))
    rw [Program.run,ans]
    exact h M u (fun i hi => data i (Finset.mem_insert_of_mem hi))

/-- The one-eigenspace of a diagonal coordinate projection is its range. -/
private theorem projection_dimension {n} (s : Finset (Fin n)) :
    let M := Matrix.diagonal (fun i => if i ∈ s then (1:ℝ) else 0)
    Module.finrank ℝ (Module.End.eigenspace M.toLin' 1) = s.card := by
  classical
  let d (i : Fin n) : ℝ := if i ∈ s then 1 else 0
  let M := Matrix.diagonal d
  change Module.finrank ℝ (Module.End.eigenspace M.toLin' 1) = s.card
  have e : Module.End.eigenspace M.toLin' 1 = LinearMap.range M.toLin' := by
    ext v
    rw [Module.End.mem_eigenspace_iff,one_smul]
    constructor
    · intro h; exact ⟨v,h⟩
    · rintro ⟨u,rfl⟩
      ext i
      change (M.mulVec (M.mulVec u)) i = (M.mulVec u) i
      simp only [M,Matrix.mulVec_diagonal]
      by_cases hs : i ∈ s <;> simp [d,hs]
  rw [e,Matrix.toLin'_apply']
  change M.rank = s.card
  rw [Matrix.rank_diagonal]
  simp [d]

theorem OMA.solution : type_of% @OMA.S_mo_335819.main := by
  classical
  intro n m hm hn p
  obtain ⟨s,z,sz,branch⟩ := zero_branch p
  have enough : m ≤ sᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨t,ts,tm⟩ := Finset.exists_subset_card_eq enough
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
  let d (i : Fin n) : ℝ := if i∈t then 1 else 0
  let M := Matrix.diagonal d
  let sign : ℝ := if z=1 then -1 else 1
  let u (i : Fin n) : ℝ := if i=a then sign else 0
  have ua : u a=sign := by simp [u]
  have run : p.run M u = z := by
    apply branch
    intro i hi
    have out : i∉t := fun h => (Finset.mem_compl.mp (ts h)) hi
    have ne : i≠a := fun e => out (e ▸ ha)
    refine ⟨by simp [u,ne],?_⟩
    intro j
    by_cases e : i=j
    · subst j; simp [M,d,out]
    · simp [M,Matrix.diagonal_apply_ne _ e]
  refine ⟨M,u,?_,?_,?_,?_,projection_dimension t |>.trans tm,?_⟩
  · exact Matrix.isSymm_diagonal _
  · intro i
    have h : (Finset.univ.filter (fun j => M i j≠0)) ⊆ {i} := by
      intro j hj
      by_contra hn
      have ne : i≠j := fun eq => hn (by simp [eq])
      exact (Finset.mem_filter.mp hj).2 (Matrix.diagonal_apply_ne _ ne)
    simpa using Finset.card_le_card h
  · intro eq
    have zero : sign=0 := ua ▸ congrFun eq a
    by_cases h : z=1 <;> simp [sign,h] at zero
  · ext i
    rw [Matrix.mulVec_diagonal]
    by_cases e : i=a
    · subst i; simp [d,ha]
    · simp [u,e]
  · rw [run]
    by_cases hz : z=1
    · intro hg
      obtain ⟨i,hi⟩:=hg.1
      by_cases e : i=a <;> norm_num [u,sign,hz,e] at hi
    · intro hg
      have greatest : IsGreatest (Set.range u) 1 := by
        refine ⟨⟨a,by simp [u,sign,hz]⟩,?_⟩
        rintro y ⟨i,rfl⟩
        by_cases e : i=a <;> simp [u,sign,hz,e]
      exact hz (hg.unique greatest)
