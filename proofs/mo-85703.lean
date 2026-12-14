import OMAStatements.S_mo_85703

open OMA.S_mo_85703

private theorem recover_on_list {N : ℕ} (l : List (Edge N))
    (G H : Colouring N)
    (h : ∀ i, redCountAfter G l i = redCountAfter H l i) :
    ∀ a ∈ l, a ∈ G ↔ a ∈ H := by
  classical
  induction l generalizing G H with
  | nil => simp
  | cons x xs ih =>
    have h0 : G.card = H.card := by
      simpa [redCountAfter] using h 0
    have hs (R : Colouring N) (i : ℕ) :
        redCountAfter R (x :: xs) (i + 1) =
          redCountAfter (R.erase x) xs i := by
      simp [redCountAfter, List.take_succ_cons, Finset.sdiff_insert,
        Finset.erase_sdiff_comm]
    have h1 : (G.erase x).card = (H.erase x).card := by
      have hz := h (0 + 1)
      rw [hs, hs] at hz
      simpa [redCountAfter] using hz
    have hx : x ∈ G ↔ x ∈ H := by
      by_cases hg : x ∈ G <;> by_cases hh : x ∈ H
      · simp [hg, hh]
      · have he := Finset.card_erase_add_one hg
        rw [Finset.erase_eq_of_notMem hh] at h1
        omega
      · have he := Finset.card_erase_add_one hh
        rw [Finset.erase_eq_of_notMem hg] at h1
        omega
      · simp [hg, hh]
    have ht : ∀ i, redCountAfter (G.erase x) xs i =
        redCountAfter (H.erase x) xs i := by
      intro i
      simpa only [hs] using h (i + 1)
    intro a ha
    by_cases e : a = x
    · simpa [e] using hx
    · have ha' : a ∈ xs := by
        simpa [e] using ha
      simpa [Finset.mem_erase, e] using ih (G.erase x) (H.erase x) ht a ha'

theorem OMA.solution : type_of% @OMA.S_mo_85703.main := by
  classical
  intro N m k S Gce hg hc
  let l := (Finset.univ : Finset (Edge N)).toList
  refine ⟨l, Finset.nodup_toList _, Finset.toList_toFinset _, ?_⟩
  intro G hG h
  ext a
  apply recover_on_list l G Gce h
  simp [l]
