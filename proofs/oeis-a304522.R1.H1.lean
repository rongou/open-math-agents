import OMAReductions.R_oeis_a304522_R1

-- Credit: @longvvy

open OMA.S_oeis_a304522 OMA.R_oeis_a304522_R1

private def fibPairs : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (3, 2), (4, 3), (5, 5), (6, 8), (7, 13), (8, 21),
   (9, 34), (10, 55), (11, 89), (12, 144), (13, 233), (14, 377), (15, 610), (16, 987)]

private lemma fibPairs_spec : ∀ p ∈ fibPairs, Nat.fib p.1 = p.2 := by decide

private lemma fibPairs_inj : ∀ i < 16, ∀ j < 16,
    (fibPairs.getD i (0, 0)).2 = (fibPairs.getD j (0, 0)).2 → i = j := by decide

private def isSFOdd (m : ℕ) : Bool :=
  0 < m && m % 2 == 1 &&
  m % 9 != 0 && m % 25 != 0 && m % 49 != 0 && m % 121 != 0 && m % 169 != 0 &&
  m % 289 != 0 && m % 361 != 0 && m % 529 != 0 && m % 841 != 0 && m % 961 != 0

private lemma squarefree_of_isSFOdd {m : ℕ} (hm : m ≤ 1000) (h : isSFOdd m = true) :
    Odd m ∧ Squarefree m := by
  simp only [isSFOdd, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm0, hm2⟩, h9⟩, h25⟩, h49⟩, h121⟩, h169⟩, h289⟩, h361⟩, h529⟩, h841⟩, h961⟩
  refine ⟨Nat.odd_iff.mpr hm2, ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨k, hk⟩
  have hk0 : 0 < k := by
    by_contra! hkz
    simp [show k = 0 by omega] at hk
    omega
  have hp32 : p < 32 := by nlinarith
  have hmem : p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
    have hchk : ∀ q < 32, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
      decide
    exact hchk p hp32 hp
  have hdvd : p * p ∣ m := ⟨k, hk⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact h9 (Nat.mod_eq_zero_of_dvd hdvd)
  · exact h25 (Nat.mod_eq_zero_of_dvd hdvd)
  · exact h49 (Nat.mod_eq_zero_of_dvd hdvd)
  · exact h121 (Nat.mod_eq_zero_of_dvd hdvd)
  · exact h169 (Nat.mod_eq_zero_of_dvd hdvd)
  · exact h289 (Nat.mod_eq_zero_of_dvd hdvd)
  · exact h361 (Nat.mod_eq_zero_of_dvd hdvd)
  · exact h529 (Nat.mod_eq_zero_of_dvd hdvd)
  · exact h841 (Nat.mod_eq_zero_of_dvd hdvd)
  · exact h961 (Nat.mod_eq_zero_of_dvd hdvd)

private def witnessChunks : List (List ℕ) := [
  [0, 17, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 85, 70, 5, 22, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 37, 54],
  [5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 5, 20, 2, 19, 37, 52, 0, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52],
  [5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 37, 54, 5, 20, 40,
   54, 5, 20, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20],
  [2, 19, 37, 52, 11, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 88, 70, 5, 22, 37,
   54, 8, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19],
  [2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 88, 70, 5, 22, 2, 19],
  [2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 5, 20, 37, 54, 5, 20, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 40, 52, 5, 20],
  [2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 37,
   52, 5, 20, 2, 19, 2, 19, 40, 52, 5, 20, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19],
  [40, 52, 5, 20, 2, 19, 2, 19, 2, 19, 37, 52, 88, 73, 5, 22, 2, 19, 40, 52, 8, 20, 2, 19, 37,
   52, 11, 20, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19],
  [2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 88,
   70, 5, 22, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19],
  [2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 88, 70, 5, 22, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19],
  [2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 37, 52, 8, 20, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 5, 20, 37, 54, 88, 70, 8, 22, 2, 19, 2, 19, 40, 52, 5, 20, 2, 19, 2, 19, 2, 19, 37, 52],
  [5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 40,
   52, 5, 20, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19],
  [2, 19, 37, 52, 88, 70, 5, 22, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 37,
   54, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 94, 70, 5, 22, 2, 19, 2, 19, 2, 19, 2, 19],
  [2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19],
  [2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 5, 20, 37, 54, 5, 20, 2, 19, 37, 52, 8, 20, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20],
  [2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 37,
   52, 5, 20, 2, 19, 2, 19, 40, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19],
  [37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 37,
   52, 8, 20, 2, 19, 2, 19, 40, 52, 5, 20, 37, 55, 5, 20, 40, 54, 5, 20, 40, 57, 88, 70, 8, 23],
  [2, 19, 2, 19, 40, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 37, 52, 190,
   70, 5, 22, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19],
  [2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 88, 70, 5, 22, 37, 54, 8, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 5, 20, 2, 19],
  [2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52, 88, 70, 5, 22, 2, 19, 2, 19, 2, 19, 2, 19, 37,
   52, 5, 20, 2, 19, 37, 52, 8, 20, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 2, 19, 37, 52]
]

private def checkEntry (n code : ℕ) : Bool :=
  let k1 := code / 16
  let k2 := code % 16
  let f1 := (fibPairs.getD k1 (0, 0)).2
  let f2 := (fibPairs.getD k2 (0, 0)).2
  k1 < 16 && k2 < 16 &&
  f1 < n && f2 < n &&
  isSFOdd (n - f1) && isSFOdd (n - f2) &&
  (n == 1 || n == 2 || n == 27 || n == 83 || k1 != k2)

private def checkList : ℕ → List ℕ → Bool
  | _, [] => true
  | n, c :: cs => checkEntry n c && checkList (n + 1) cs

private def checkChunks : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | m, ch :: chs => ch.length == 50 && checkList m ch && checkChunks (m + 50) chs

private lemma witnessChunks_len : witnessChunks.length = 20 := by decide

private lemma checkChunks_ok : checkChunks 1 witnessChunks = true := by decide

private lemma checkList_sound {m : ℕ} {L : List ℕ} (h : checkList m L = true)
    {n : ℕ} (hm : m ≤ n) (hn : n < m + L.length) :
    checkEntry n (L.getD (n - m) 0) = true := by
  induction L generalizing m with
  | nil => simp at hn; omega
  | cons c cs ih =>
    simp only [checkList, Bool.and_eq_true] at h
    by_cases hnm : n = m
    · subst hnm
      simpa using h.1
    · have hrec := ih h.2 (by omega) (by simp at hn; omega)
      have hsub : n - m = (n - (m + 1)) + 1 := by omega
      rw [hsub]
      simpa using hrec

private lemma checkChunks_sound {m : ℕ} {C : List (List ℕ)} (h : checkChunks m C = true)
    {n : ℕ} (hm : m ≤ n) (hn : n < m + 50 * C.length) :
    ∃ code, checkEntry n code = true := by
  induction C generalizing m with
  | nil => simp at hn; omega
  | cons ch chs ih =>
    simp only [checkChunks, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hlen, hch⟩, hchs⟩
    by_cases hlt : n < m + 50
    · exact ⟨ch.getD (n - m) 0, checkList_sound hch hm (by omega)⟩
    · exact ih hchs (by omega) (by simp at hn; omega)

private lemma mem_reps_of_check {n k : ℕ} (hn : n ≤ 1000) (hk : k < 16)
    (hflt : (fibPairs.getD k (0, 0)).2 < n)
    (hsf : isSFOdd (n - (fibPairs.getD k (0, 0)).2) = true) :
    (fibPairs.getD k (0, 0)).2 ∈ reps n := by
  have hmem : fibPairs.getD k (0, 0) ∈ fibPairs := by
    rw [List.getD_eq_getElem _ _ (by simpa [fibPairs] using hk)]
    exact List.getElem_mem _
  have hfib := fibPairs_spec _ hmem
  obtain ⟨hodd, hsf'⟩ := squarefree_of_isSFOdd (by omega : n - (fibPairs.getD k (0, 0)).2 ≤ 1000) hsf
  exact ⟨⟨(fibPairs.getD k (0, 0)).1, hfib⟩, hflt, hodd, hsf'⟩

private lemma reps_finite (n : ℕ) : (reps n).Finite := by
  refine (Finset.range n).finite_toSet.subset ?_
  intro f hf
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr hf.2.1)

theorem OMA.solution : OMA.R_oeis_a304522_R1.H1 := by
  intro n hn0 hn1000
  obtain ⟨code, hce⟩ := checkChunks_sound checkChunks_ok hn0 (by rw [witnessChunks_len]; omega)
  simp only [checkEntry, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq, decide_eq_true_eq] at hce
  rcases hce with ⟨⟨⟨⟨⟨⟨hk1, hk2⟩, hf1⟩, hf2⟩, hsf1⟩, hsf2⟩, hne⟩
  have hm1 := mem_reps_of_check hn1000 hk1 hf1 hsf1
  have hm2 := mem_reps_of_check hn1000 hk2 hf2 hsf2
  have hpos : 0 < a n := by
    unfold a
    exact (Set.ncard_pos (reps_finite n)).mpr ⟨_, hm1⟩
  refine ⟨hpos, ?_⟩
  intro ha1
  rcases hne with hlist | hkne
  · omega
  · exfalso
    have hfne : (fibPairs.getD (code / 16) (0, 0)).2 ≠ (fibPairs.getD (code % 16) (0, 0)).2 :=
      fun heq => hkne (fibPairs_inj _ hk1 _ hk2 heq)
    have hgt : 1 < (reps n).ncard :=
      (Set.one_lt_ncard_iff (reps_finite n)).mpr ⟨_, _, hm1, hm2, hfne⟩
    change (reps n).ncard = 1 at ha1
    omega
