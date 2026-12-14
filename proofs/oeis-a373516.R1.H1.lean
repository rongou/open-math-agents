import OMAReductions.R_oeis_a373516_R1

namespace OMA.P_oeis_a373516_R1_H1

open OMA.S_oeis_a373516

private def isCons : Contents → Bool
  | .empty => false
  | .cons _ _ => true

private def genFuel : ℕ → ℕ → List Contents
  | 0, _ => []
  | _ + 1, 0 => [.empty]
  | _ + 1, 1 => []
  | _ + 1, 2 => [.cons .empty .empty]
  | fuel + 1, L + 3 =>
    (genFuel fuel (L + 1)).map (fun e => .cons e .empty) ++
    (List.range (L + 1)).flatMap (fun le =>
      (genFuel fuel le).flatMap (fun e =>
        ((genFuel fuel (L - le)).filter isCons).map (fun r => .cons e r)))

private def gen (L : ℕ) : List Contents := genFuel (L + 1) L

private lemma mem_genFuel : ∀ fuel L c, L < fuel → contentsLength c = L → c ∈ genFuel fuel L := by
  intro fuel
  induction fuel with
  | zero => intro L c hlt; omega
  | succ fuel ih =>
    intro L c hlt hc
    cases c with
    | empty =>
      simp only [contentsLength] at hc
      subst hc
      simp [genFuel]
    | cons e r =>
      cases r with
      | empty =>
        simp only [contentsLength] at hc
        rcases L with _ | _ | L'
        · omega
        · omega
        · rcases L' with _ | L''
          · have he0 : contentsLength e = 0 := by omega
            cases e with
            | empty => simp [genFuel]
            | cons _ _ => simp [contentsLength] at he0
          · unfold genFuel
            rw [List.mem_append]
            left
            rw [List.mem_map]
            exact ⟨e, ih (L'' + 1) e (by omega) (by omega), rfl⟩
      | cons e' r' =>
        simp only [contentsLength] at hc
        rcases L with _ | _ | _ | L''
        · omega
        · omega
        · omega
        · unfold genFuel
          rw [List.mem_append]
          right
          rw [List.mem_flatMap]
          refine ⟨contentsLength e, List.mem_range.mpr (by omega), ?_⟩
          rw [List.mem_flatMap]
          refine ⟨e, ih (contentsLength e) e (by omega) rfl, ?_⟩
          rw [List.mem_map]
          refine ⟨.cons e' r', ?_, rfl⟩
          rw [List.mem_filter]
          exact ⟨ih (L'' - contentsLength e) (.cons e' r') (by omega) (by simp only [contentsLength]; omega), rfl⟩

private lemma mem_gen (L : ℕ) (c : Contents) (hc : contentsLength c = L) : c ∈ gen L :=
  mem_genFuel (L + 1) L c (by omega) hc

private def z0 : ZFSet.{0} := ∅
private def z1 : ZFSet.{0} := insert z0 ∅
private def z2 : ZFSet.{0} := insert z1 ∅
private def z3 : ZFSet.{0} := insert z0 z2
private def z4 : ZFSet.{0} := insert z2 ∅
private def z5 : ZFSet.{0} := insert z0 z4
private def z8 : ZFSet.{0} := insert z3 ∅
private def zDeep : ZFSet.{0} := insert (insert (insert (insert z1 ∅) ∅) ∅) ∅

private lemma z0_ne_z1 : z0 ≠ z1 := by
  intro h
  have hm : z0 ∈ z1 := by simp [z1]
  rw [← h] at hm
  exact ZFSet.notMem_empty z0 hm

private lemma z0_ne_z2 : z0 ≠ z2 := by
  intro h
  have hm : z1 ∈ z2 := by simp [z2]
  rw [← h] at hm
  exact ZFSet.notMem_empty z1 hm

private lemma z0_ne_z3 : z0 ≠ z3 := by
  intro h
  have hm : z0 ∈ z3 := by simp [z3]
  rw [← h] at hm
  exact ZFSet.notMem_empty z0 hm

private lemma z1_ne_z2 : z1 ≠ z2 := by
  intro h
  have hm : z0 ∈ z1 := by simp [z1]
  rw [h] at hm
  simp only [z2, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false] at hm
  exact z0_ne_z1 hm

private lemma z1_ne_z3 : z1 ≠ z3 := by
  intro h
  have hm : z1 ∈ z3 := by simp [z3, z2]
  rw [← h] at hm
  simp only [z1, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false] at hm
  exact z0_ne_z1 hm.symm

private lemma z2_ne_z3 : z2 ≠ z3 := by
  intro h
  have hm : z0 ∈ z3 := by simp [z3]
  rw [← h] at hm
  simp only [z2, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false] at hm
  exact z0_ne_z1 hm

private lemma insert_empty_inj {x y : ZFSet.{0}} (h : insert x (∅ : ZFSet.{0}) = insert y ∅) : x = y := by
  have hx : x ∈ insert y (∅ : ZFSet.{0}) := by rw [← h]; simp
  simpa using hx

private lemma z2_ne_z4 : z2 ≠ z4 := fun h => z1_ne_z2 (insert_empty_inj h)
private lemma z2_ne_z8 : z2 ≠ z8 := fun h => z1_ne_z3 (insert_empty_inj h)
private lemma z4_ne_z8 : z4 ≠ z8 := fun h => z2_ne_z3 (insert_empty_inj h)

private lemma z5_ne_z2 : z5 ≠ z2 := by
  intro h
  have hm : z0 ∈ z5 := by simp [z5]
  rw [h] at hm
  simp only [z2, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false] at hm
  exact z0_ne_z1 hm

private lemma z5_ne_z4 : z5 ≠ z4 := by
  intro h
  have hm : z0 ∈ z5 := by simp [z5]
  rw [h] at hm
  simp only [z4, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false] at hm
  exact z0_ne_z2 hm

private lemma z5_ne_z8 : z5 ≠ z8 := by
  intro h
  have hm : z0 ∈ z5 := by simp [z5]
  rw [h] at hm
  simp only [z8, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false] at hm
  exact z0_ne_z3 hm

private lemma gen_ten_eq :
    gen 10 = [
      .cons (.cons (.cons (.cons (.cons .empty .empty) .empty) .empty) .empty) .empty,
      .cons (.cons .empty (.cons .empty (.cons .empty .empty))) .empty,
      .cons .empty (.cons (.cons .empty (.cons .empty .empty)) .empty),
      .cons .empty (.cons .empty (.cons (.cons .empty .empty) .empty)),
      .cons .empty (.cons (.cons .empty .empty) (.cons .empty .empty)),
      .cons (.cons .empty .empty) (.cons .empty (.cons .empty .empty)),
      .cons (.cons .empty (.cons .empty .empty)) (.cons .empty .empty)
    ] := rfl

private lemma value_mem_three_of_len_ten (c : Contents) (hc : contentsLength c = 10) :
    value c ∈ ({zDeep, z2, z3} : Set ZFSet.{0}) := by
  have hmem : c ∈ gen 10 := mem_gen 10 c hc
  rw [gen_ten_eq] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left
    ext x; simp [value, zDeep, z1, z0]
  · right; left
    ext x
    simp only [value, z2, z1, z0, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
    constructor <;> intro hx
    · rw [hx]; ext y; simp
    · rw [hx]; ext y; simp
  · right; right
    ext x
    simp only [value, z3, z2, z1, z0, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
    constructor <;> rintro (rfl | rfl)
    · left; rfl
    · right; ext y; simp
    · left; rfl
    · right; ext y; simp
  · right; right
    ext x
    simp only [value, z3, z2, z1, z0, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
    tauto
  · right; right
    ext x
    simp only [value, z3, z2, z1, z0, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
    tauto
  · right; right
    ext x
    simp only [value, z3, z2, z1, z0, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
    tauto
  · right; right
    ext x
    simp only [value, z3, z2, z1, z0, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
    constructor <;> rintro (rfl | rfl)
    · right; ext y; simp
    · left; rfl
    · right; rfl
    · left; ext y; simp

private lemma a_twelve_le_three : a 12 ≤ 3 := by
  unfold a
  have hsub :
      {s : ZFSet.{0} | ∃ c : Contents, contentsLength c + 2 = 12 ∧ value c = s} ⊆
        ({zDeep, z2, z3} : Set ZFSet.{0}) := by
    rintro s ⟨c, hc, rfl⟩
    exact value_mem_three_of_len_ten c (by omega)
  have hfin : ({zDeep, z2, z3} : Set ZFSet.{0}).Finite := by simp
  have hle := Set.ncard_le_ncard hsub hfin
  have h1 : ({z3} : Set ZFSet.{0}).ncard ≤ 1 := by simp
  have h2 : (insert z2 ({z3} : Set ZFSet.{0})).ncard ≤ 2 :=
    (Set.ncard_insert_le z2 {z3}).trans (by omega)
  have h3 : (insert zDeep (insert z2 ({z3} : Set ZFSet.{0}))).ncard ≤ 3 :=
    (Set.ncard_insert_le zDeep _).trans (by omega)
  exact hle.trans h3

private lemma four_le_a_eleven : 4 ≤ a 11 := by
  unfold a
  let S11 : Set ZFSet.{0} := {s : ZFSet.{0} | ∃ c : Contents, contentsLength c + 2 = 11 ∧ value c = s}
  have hfin : S11.Finite := by
    have hsub : S11 ⊆ value '' {c : Contents | c ∈ gen 9} := by
      rintro s ⟨c, hc, rfl⟩
      exact ⟨c, mem_gen 9 c (by omega), rfl⟩
    exact ((List.finite_toSet (gen 9)).image value).subset hsub
  have hw2 : z2 ∈ S11 := by
    refine ⟨.cons (.cons .empty .empty) (.cons (.cons .empty .empty) .empty), rfl, ?_⟩
    ext x; simp only [value, z2, z1, z0, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]; tauto
  have hw4 : z4 ∈ S11 := by
    refine ⟨.cons (.cons (.cons .empty (.cons .empty .empty)) .empty) .empty, rfl, ?_⟩
    ext x
    simp only [value, z4, z2, z1, z0, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
    constructor <;> intro hx <;> rw [hx] <;> ext y <;> simp
  have hw5 : z5 ∈ S11 := by
    refine ⟨.cons .empty (.cons (.cons (.cons .empty .empty) .empty) .empty), rfl, ?_⟩
    ext x; simp [value, z5, z4, z2, z1, z0]
  have hw8 : z8 ∈ S11 := by
    refine ⟨.cons (.cons .empty (.cons (.cons .empty .empty) .empty)) .empty, rfl, ?_⟩
    ext x; simp [value, z8, z3, z2, z1, z0]
  have hsub4 : ({z5, z2, z4, z8} : Set ZFSet.{0}) ⊆ S11 := by
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hw5
    · exact hw2
    · exact hw4
    · exact hw8
  have hcard4 : ({z5, z2, z4, z8} : Set ZFSet.{0}).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_singleton]
    · simp [z4_ne_z8]
    · simp [z2_ne_z4, z2_ne_z8]
    · simp [z5_ne_z2, z5_ne_z4, z5_ne_z8]
  exact hcard4 ▸ Set.ncard_le_ncard hsub4 hfin

theorem main_proof : OMA.R_oeis_a373516_R1.H1 := by
  unfold OMA.R_oeis_a373516_R1.H1
  have h12 := a_twelve_le_three
  have h11 := four_le_a_eleven
  omega

end OMA.P_oeis_a373516_R1_H1

theorem OMA.solution : OMA.R_oeis_a373516_R1.H1 :=
  OMA.P_oeis_a373516_R1_H1.main_proof
