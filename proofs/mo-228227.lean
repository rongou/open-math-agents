import OMAStatements.S_mo_228227
import Mathlib

/-! Credit: @gearashi. The interleaving coloring of @justusklocke-cloud admits
a description with just three order statistics. A directed two-edge path puts
the middle label of the intermediate set strictly between the outer labels
that a closing edge would have to reverse. -/

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_228227.main := by
  classical
  intro k hk n
  let first : Fin k := ⟨0,by omega⟩
  let mid : Fin k := ⟨1,by omega⟩
  let last : Fin k := ⟨k-1,by omega⟩
  let atRank (A : Finset (Fin n)) (i : Fin k) : ℕ :=
    if h : A.card = k then (A.orderEmbOfFin h i).val else 0
  let hit (A B : Finset (Fin n)) := atRank A mid < atRank B first ∧
    atRank B first < atRank A last ∧ atRank A last < atRank B mid
  refine ⟨n,le_rfl,fun A B => hit A B ∨ hit B A,fun _ _ => or_comm,?_,?_⟩
  · intro S size
    let f := S.orderEmbOfFin size
    let l (i : Fin k) : Fin (3*k) := ⟨if i.val+1=k then k else i.val,by split <;> have := i.isLt <;> omega⟩
    let r (i : Fin k) : Fin (3*k) := ⟨if i.val=0 then k-1 else k+i.val,by split <;> have := i.isLt <;> omega⟩
    have ml : StrictMono l := by
      intro i j ij
      change i.val < j.val at ij
      change (if i.val+1=k then k else i.val) < (if j.val+1=k then k else j.val)
      have := j.isLt
      split_ifs <;> omega
    have mr : StrictMono r := by
      intro i j ij
      change i.val < j.val at ij
      change (if i.val=0 then k-1 else k+i.val) < (if j.val=0 then k-1 else k+j.val)
      split_ifs <;> omega
    let build (t : Fin k → Fin (3*k)) := univ.image (fun i => f (t i))
    have sub (t) : build t ⊆ S := by
      intro a h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact S.orderEmbOfFin_mem size _
    have count (t) (ht : StrictMono t) : (build t).card = k := by
      simpa [build,Function.comp_def] using card_image_of_injective univ (f.injective.comp ht.injective)
    have label (t) (ht : StrictMono t) (i) : atRank (build t) i = (f (t i)).val := by
      have eq := orderEmbOfFin_unique (count t ht)
        (fun j => mem_image_of_mem (fun u => f (t u)) (mem_univ j)) (f.strictMono.comp ht)
      rw [show atRank (build t) i = ((build t).orderEmbOfFin (count t ht) i).val by simp [atRank,count t ht]]
      exact (congrArg Fin.val (congrFun eq i)).symm
    refine ⟨build l,build r,sub _,sub _,count _ ml,count _ mr,?_,Or.inl ?_⟩
    · apply disjoint_left.mpr
      rintro a ha hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,eq⟩ := mem_image.mp hb
      have h := congrArg Fin.val (f.injective eq)
      dsimp [l,r] at h
      have := i.isLt
      split_ifs at h <;> omega
    · simp only [hit,label l ml,label r mr]
      change f (l mid) < f (r first) ∧ f (r first) < f (l last) ∧ f (l last) < f (r mid)
      simp only [OrderEmbedding.lt_iff_lt]
      change (l mid).val < (r first).val ∧ (r first).val < (l last).val ∧ (l last).val < (r mid).val
      dsimp [l,r,mid,first,last]
      split_ifs <;> omega
  · rintro A B C _ _ _ _ _ _ ⟨ab,bc,ac⟩
    dsimp only [hit] at ab bc ac
    rcases ab with h | h <;> rcases bc with j | j <;> rcases ac with s | s <;> omega
