import OMAStatements.S_mo_157312

namespace OMA.X_mo_157312

open OMA.S_mo_157312

variable (R : Cell → Cell → Prop) [DecidableRel R]

lemma q0 {S T : Finset Cell} : T ∈ options R S ↔
    T ⊆ S ∧ ∀ a ∈ T, ∀ b ∈ S, R a b → b ∈ T := by
  simp only [options,Finset.mem_sort,Finset.mem_filter,Finset.mem_powerset]

def q1 : ℕ → Finset Cell → List Filling
  | 0, _ => [fun _ => 0]
  | k+1, S => (options R S).flatMap (fun T => (q1 k T).map (raiseOn T))

lemma q2 (k : ℕ) (S : Finset Cell) : (q1 R k S).length = ways R k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => simp [q1,ways,List.length_flatMap,Function.comp_def,ih]

lemma q3 {α β : Type*} (F : α → List β) (s : List α) (i : ℕ) :
    (s.flatMap F)[i]? = (block (fun a => (F a).length) s i).bind (fun (a,j) => (F a)[j]?) := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih =>
    by_cases h : i < (F a).length
    · simp [block,h,List.getElem?_append_left h]
    · simp [block,h,List.getElem?_append_right (Nat.le_of_not_gt h),ih]

lemma q4 (k : ℕ) (S : Finset Cell) (i : ℕ) :
    draw R k S i = (q1 R k S)[i]? := by
  induction k generalizing S i with
  | zero => cases i <;> rfl
  | succ k ih =>
    rw [q1,q3]
    simp only [List.length_map,q2,List.getElem?_map,draw,ih]

lemma q5 {S : Finset Cell} {f : Filling} : valid R S 0 f ↔ f = (fun _ => 0) := by
  constructor
  · rintro ⟨hs,hb,_⟩
    funext a
    by_cases ha : a ∈ S
    · exact Nat.le_zero.mp (hb a ha)
    · exact hs a ha
  · rintro rfl
    exact ⟨fun _ _ => rfl,fun _ _ => le_rfl,fun _ _ _ _ _ => le_rfl⟩

lemma q6 {S T : Finset Cell} {k : ℕ} {f : Filling}
    (hT : T ∈ options R S) (hf : valid R T k f) : valid R S (k+1) (raiseOn T f) := by
  obtain ⟨hTS,hu⟩ := (q0 R).mp hT
  obtain ⟨hz,hb,hm⟩ := hf
  refine ⟨?_,?_,?_⟩
  · intro a ha
    have hn : a ∉ T := fun h => ha (hTS h)
    simp [raiseOn,hn,hz a hn]
  · intro a _
    by_cases h : a ∈ T
    · simpa [raiseOn,h] using Nat.add_le_add_right (hb a h) 1
    · simp [raiseOn,h,hz a h]
  · intro a _ b hbS hab
    by_cases ha : a ∈ T
    · have hbT := hu a ha b hbS hab
      simpa [raiseOn,ha,hbT] using Nat.add_le_add_right (hm a ha b hbT hab) 1
    · simp [raiseOn,ha,hz a ha]

lemma q7 {S : Finset Cell} {k : ℕ} {f : Filling} (hf : valid R S (k+1) f) :
    ∃ T ∈ options R S, ∃ g, valid R T k g ∧ raiseOn T g = f := by
  obtain ⟨hz,hb,hm⟩ := hf
  let T := S.filter (fun a => 0 < f a)
  have ht {a} : a ∈ T ↔ a ∈ S ∧ 0 < f a := Finset.mem_filter
  have hop : T ∈ options R S := (q0 R).mpr
    ⟨fun _ h => (ht.mp h).1,fun a ha b hbs hab =>
      ht.mpr ⟨hbs,lt_of_lt_of_le (ht.mp ha).2 (hm a (ht.mp ha).1 b hbs hab)⟩⟩
  have hz' {a} (ha : a ∉ T) : f a = 0 := by
    by_cases h : a ∈ S
    · exact Nat.eq_zero_of_not_pos (fun hp => ha (ht.mpr ⟨h,hp⟩))
    · exact hz a h
  refine ⟨T,hop,fun a => f a - 1,⟨?_,?_,?_⟩,?_⟩
  · intro a ha
    simp [hz' ha]
  · intro a ha
    have := hb a (ht.mp ha).1
    change f a - 1 ≤ k
    omega
  · intro a ha b hb hab
    exact Nat.sub_le_sub_right (hm a (ht.mp ha).1 b (ht.mp hb).1 hab) _
  · funext a
    by_cases ha : a ∈ T
    · simp only [raiseOn,if_pos ha]
      have := (ht.mp ha).2
      omega
    · simp [raiseOn,ha,hz' ha]

lemma q8 (k : ℕ) (S : Finset Cell) (f : Filling) :
    f ∈ q1 R k S ↔ valid R S k f := by
  induction k generalizing S f with
  | zero => simp [q1,q5]
  | succ k ih =>
    simp only [q1,List.mem_flatMap,List.mem_map,ih]
    constructor
    · rintro ⟨T,hT,g,hg,rfl⟩
      exact q6 R hT hg
    · exact q7 R

lemma q9 {S : Finset Cell} {k : ℕ} {f : Filling} (hf : valid R S k f) (a : Cell) :
    0 < raiseOn S f a ↔ a ∈ S := by
  by_cases ha : a ∈ S
  · simp [raiseOn,ha]
  · simp [raiseOn,ha,hf.1 a ha]

lemma q10 (k : ℕ) (S : Finset Cell) : (q1 R k S).Nodup := by
  induction k generalizing S with
  | zero => simp [q1]
  | succ k ih =>
    rw [q1,List.nodup_flatMap]
    constructor
    · intro T _
      apply (ih T).map
      intro f g he
      funext a
      exact Nat.add_right_cancel (congrFun he a)
    · have hd : (options R S).Nodup := Finset.sort_nodup ..
      apply hd.imp
      intro T U hne f hf hg
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hg
      apply hne
      ext x
      rw [← q9 R ((q8 R _ _ _).mp ha) x,
        ← q9 R ((q8 R _ _ _).mp hb) x,he]

end OMA.X_mo_157312

open OMA.X_mo_157312 OMA.S_mo_157312

theorem OMA.solution : type_of% @OMA.S_mo_157312.main := by
  intro D k R _
  let S := D.cells
  let l := q1 R k S
  have hl : l.length = ways R k S := q2 R k S
  have hz : (fun _ : Cell => (0:ℕ)) ∈ l := (q8 R k S _).mpr
    ⟨fun _ _ => rfl,fun _ _ => Nat.zero_le _,fun _ _ _ _ _ => le_rfl⟩
  have hpos := List.length_pos_of_mem hz
  refine ⟨hl ▸ hpos,?_,?_⟩
  · intro i
    have hi : i.val < l.length := hl.symm ▸ i.isLt
    refine ⟨l[i.val],?_,(q8 R _ _ _).mp (List.getElem_mem hi)⟩
    exact (q4 R k S _).trans (List.getElem?_eq_getElem hi)
  · intro f
    constructor
    · intro hf
      obtain ⟨i,hi,hif⟩ := List.mem_iff_getElem.mp ((q8 R k S f).mpr hf)
      refine ⟨⟨i,hl ▸ hi⟩,(q4 R k S i).trans ((List.getElem?_eq_getElem hi).trans (congrArg some hif)),?_⟩
      intro j hj
      have hj' : j.val < l.length := hl.symm ▸ j.isLt
      have hval : l[j.val] = f := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans
        ((q4 R k S j.val).symm.trans hj))
      exact Fin.ext ((q10 R k S).getElem_inj_iff.mp (hval.trans hif.symm))
    · rintro ⟨i,hi,_⟩
      apply (q8 R k S f).mp
      exact List.mem_iff_getElem?.mpr ⟨i.val,(q4 R k S _).symm.trans hi⟩
