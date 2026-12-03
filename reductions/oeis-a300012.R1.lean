import OMAStatements.S_oeis_a300012

/-!
A300012 reduces to finite prefix extension and comparison. The first
hypothesis extends each bounded prime path to a bounded full tour. The
second compares finite inverse prefixes of unrestricted and bounded paths.
Successive inverse minima in the bounded class are attained simultaneously
because each forward coordinate has a finite range.
-/

namespace OMA.R_oeis_a300012_R1

open OMA.S_oeis_a300012

private noncomputable def layers (S : Set (Equiv.Perm ℕ)) : ℕ → Set (Equiv.Perm ℕ)
  | 0 => S
  | n + 1 =>
    let T := layers S n
    {t ∈ T | t.symm n = sInf ((fun x : Equiv.Perm ℕ => x.symm n) '' T)}

private noncomputable def lowest (S : Set (Equiv.Perm ℕ)) (n : ℕ) : ℕ :=
  sInf ((fun x : Equiv.Perm ℕ => x.symm n) '' layers S n)

private theorem layers_exists {S : Set (Equiv.Perm ℕ)} (hS : S.Nonempty) (n : ℕ) :
    (layers S n).Nonempty := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    have h := Nat.sInf_mem (ih.image fun x : Equiv.Perm ℕ => x.symm n)
    obtain ⟨x, hx, hmin⟩ := h
    exact ⟨x, hx, hmin⟩

private theorem layer_eq {S : Set (Equiv.Perm ℕ)} {t : Equiv.Perm ℕ} {n : ℕ} :
    t ∈ layers S n ↔ t ∈ S ∧ ∀ i < n, t.symm i = lowest S i := by
  induction n with
  | zero => simp [layers]
  | succ n ih =>
    change (t ∈ layers S n ∧ t.symm n = lowest S n) ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨h, hsmall⟩, hlast⟩
      refine ⟨h, fun i hi => ?_⟩
      by_cases e : i = n
      · simpa [e] using hlast
      · exact hsmall _ (by omega)
    · rintro ⟨h, hh⟩
      exact ⟨⟨h, fun i hi => hh i (by omega)⟩, hh n (by omega)⟩

private theorem compact_lex_min {S : Set (Equiv.Perm ℕ)} (hS : S.Nonempty)
    (hbounded : ∀ i, ∃ M, ∀ t ∈ S, t i ≤ M)
    (hclosed : ∀ t : Equiv.Perm ℕ,
      (∀ n, ∃ s ∈ S, ∀ i < n, t i = s i) → t ∈ S) :
    ∃ t ∈ S, ∀ s ∈ S, ∀ k, (∀ j < k, t.symm j = s.symm j) → t.symm k ≤ s.symm k := by
  classical
  have hinj : Function.Injective (lowest S) := by
    intro i j he
    obtain ⟨s, hs⟩ := layers_exists hS (max i j + 1)
    obtain ⟨_, hs⟩ := layer_eq.mp hs
    exact s.symm.injective ((hs i (by omega)).trans (he.trans (hs j (by omega)).symm))
  have hsurj : Function.Surjective (lowest S) := by
    intro i
    obtain ⟨M, hM⟩ := hbounded i
    obtain ⟨s, hs⟩ := layers_exists hS (M + 1)
    obtain ⟨hmem, he⟩ := layer_eq.mp hs
    exact ⟨s i, (he (s i) (by have := hM s hmem; omega)).symm.trans (s.symm_apply_apply i)⟩
  let t := (Equiv.ofBijective (lowest S) ⟨hinj, hsurj⟩).symm
  have ht : t ∈ S := by
    apply hclosed
    intro n
    let M := (Finset.range n).sup t
    obtain ⟨s, hs⟩ := layers_exists hS (M + 1)
    obtain ⟨hmem, he⟩ := layer_eq.mp hs
    refine ⟨s, hmem, fun i hi => s.injective ?_⟩
    have hib : t i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
    have e := he (t i) (by omega)
    change s.symm (t i) = t.symm (t i) at e
    have ee := congrArg s e
    simpa using ee
  refine ⟨t, ht, ?_⟩
  intro s hs k hh
  have hks : s ∈ layers S k := layer_eq.mpr ⟨hs, fun j hj => (hh j hj).symm⟩
  exact Nat.sInf_le ⟨s, hks, rfl⟩


private theorem finite_bound (i : ℕ) :
    ∃ M, ∀ t : Equiv.Perm ℕ, t 0 = 0 → IsPrimeTour t →
      SatisfiesPrimeBound t → t i + 1 ≤ M := by
  induction i with
  | zero => exact ⟨1, fun t ht _ _ => by simp [ht]⟩
  | succ i ih =>
    obtain ⟨M, hM⟩ := ih
    let P := Nat.nth Nat.Prime (i + 1)
    refine ⟨M * max P 1, fun t h0 hTour hBound => ?_⟩
    have hb := hM t h0 hTour hBound
    rcases hTour i with ⟨p, hp, he | he⟩
    · have hdiv : p ∣ t (i + 1) + 1 := ⟨t i + 1, by simpa [mul_comm] using he⟩
      have hle := hBound (i + 1) p hp hdiv
      change t (i + 1) + 1 ≤ M * max P 1
      rw [he]
      exact Nat.mul_le_mul hb (hle.trans (le_max_left _ _))
    · have hx : t (i + 1) + 1 ≤ t i + 1 := by nlinarith [hp.two_le]
      exact (hx.trans hb).trans (by simpa using Nat.mul_le_mul_left M (le_max_right P 1))

def H1 : Prop :=
  ∀ L : List ℕ, L.head? = some 0 → L.Nodup →
    L.IsChain (fun u v => ∃ p : ℕ, p.Prime ∧
      (v + 1 = (u + 1) * p ∨ u + 1 = (v + 1) * p)) →
    (∀ i (hi : i < L.length) p, p.Prime → p ∣ L[i] + 1 → p ≤ Nat.nth Nat.Prime i) →
    ∃ t : Equiv.Perm ℕ, IsPrimeTour t ∧ SatisfiesPrimeBound t ∧
      ∀ i (hi : i < L.length), t i = L[i]

def H2 : Prop :=
  ∀ (L : List ℕ) (k : ℕ), L.head? = some 0 → L.Nodup →
    L.IsChain (fun u v => ∃ p : ℕ, p.Prime ∧
      (v + 1 = (u + 1) * p ∨ u + 1 = (v + 1) * p)) →
    (∀ j ≤ k, j ∈ L) →
    ∃ B : List ℕ, B.head? = some 0 ∧ B.Nodup ∧
      B.IsChain (fun u v => ∃ p : ℕ, p.Prime ∧
        (v + 1 = (u + 1) * p ∨ u + 1 = (v + 1) * p)) ∧
      (∀ i (hi : i < B.length) p, p.Prime → p ∣ B[i] + 1 → p ≤ Nat.nth Nat.Prime i) ∧
      (∀ j ≤ k, j ∈ B) ∧
      ∀ j ≤ k, (∀ r < j, B.idxOf r = L.idxOf r) → B.idxOf j ≤ L.idxOf j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300012.main := by
  intro hExt hCompare
  let S : Set (Equiv.Perm ℕ) := {t | t 0 = 0 ∧ IsPrimeTour t ∧ SatisfiesPrimeBound t}
  have hs : S.Nonempty := by
    obtain ⟨t, ht, hb, he⟩ := hExt [0] (by simp) (by simp) (by simp) (by
      intro i hi p hp hd
      have hi0 : i = 0 := by have h : i < 1 := hi; omega
      subst i
      exact (hp.not_dvd_one (by simpa using hd)).elim)
    exact ⟨t, he 0 (by simp), ht, hb⟩
  have hbnd : ∀ i, ∃ M, ∀ t ∈ S, t i ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := finite_bound i
    exact ⟨M, fun t ht => (Nat.le_succ _).trans (hM t ht.1 ht.2.1 ht.2.2)⟩
  have hclose (t : Equiv.Perm ℕ) (he : ∀ n, ∃ s ∈ S, ∀ i < n, t i = s i) : t ∈ S := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨s, hs, h⟩ := he 1
      exact (h 0 (by decide)).trans hs.1
    · intro i
      obtain ⟨s, hs, h⟩ := he (i + 2)
      rw [h i (by omega), h (i+1) (by omega)]
      exact hs.2.1 i
    · intro i p hp hd
      obtain ⟨s, hs, heq⟩ := he (i + 1)
      exact hs.2.2 i p hp (by simpa [heq i (by omega)] using hd)
  obtain ⟨t, ht, hmin⟩ := compact_lex_min hs hbnd hclose
  refine ⟨t, ht.2.1, ht.2.2, ?_⟩
  intro other ho k hh
  have ht0 : t.symm 0 = 0 := by simpa using congrArg t.symm ht.1 |>.symm
  by_cases ho0 : other 0 = 0
  · let M := (Finset.range (k + 1)).sup other.symm
    let L := List.ofFn (fun i : Fin (M + 1) => other i)
    have hLhead : L.head? = some 0 := by simp [L, ho0]
    have hLnd : L.Nodup := by
      apply List.nodup_ofFn.mpr
      intro i j he
      exact Fin.ext (other.injective he)
    have hLchain : L.IsChain (fun u v => ∃ p : ℕ, p.Prime ∧
        (v + 1 = (u + 1) * p ∨ u + 1 = (v + 1) * p)) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simpa only [L, List.getElem_ofFn] using ho i
    have hLI (j : ℕ) (hj : j ≤ k) : L.idxOf j = other.symm j := by
      have hpos : other.symm j < L.length := by
        have hle : other.symm j ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
        simp [L, Nat.lt_succ_of_le hle]
      have he : L[other.symm j] = j := by simp only [L, List.getElem_ofFn, Equiv.apply_symm_apply]
      calc
        L.idxOf j = L.idxOf L[other.symm j] := congrArg (fun u => L.idxOf u) he.symm
        _ = other.symm j := hLnd.idxOf_getElem _ hpos
    have hLmem (j : ℕ) (hj : j ≤ k) : j ∈ L := by
      have hle : other.symm j ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
      exact List.mem_iff_getElem.mpr ⟨other.symm j, by simp [L, Nat.lt_succ_of_le hle], by simp only [L, List.getElem_ofFn, Equiv.apply_symm_apply]⟩
    obtain ⟨B, hBhead, hBnd, hBchain, hBbnd, hBmem, hBcmp⟩ :=
      hCompare L k hLhead hLnd hLchain hLmem
    obtain ⟨s, hsTour, hsBound, hsEq⟩ := hExt B hBhead hBnd hBchain hBbnd
    have hBlen : 0 < B.length := by cases B <;> simp_all
    have hs0 : s 0 = 0 := (hsEq 0 hBlen).trans (by simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem hBlen] using hBhead)
    have hsS : s ∈ S := ⟨hs0, hsTour, hsBound⟩
    have hBI (j : ℕ) (hj : j ≤ k) : B.idxOf j = s.symm j := by
      have hi := List.idxOf_lt_length_of_mem (hBmem j hj)
      have he : s (B.idxOf j) = j := (hsEq _ hi).trans (List.getElem_idxOf hi)
      exact s.symm_apply_eq.mpr he.symm |>.symm
    have hscmp (j : ℕ) (hj : j ≤ k) (hpre : ∀ r < j, s.symm r = other.symm r) :
        s.symm j ≤ other.symm j := by
      rw [← hBI j hj, ← hLI j hj]
      apply hBcmp j hj
      intro r hr
      rw [hBI r (by omega), hLI r (by omega)]
      exact hpre r hr
    by_cases ha : ∀ j < k, s.symm j = other.symm j
    · exact (hmin s hsS k (fun j hj => (hh j hj).trans (ha j hj).symm)).trans (hscmp k le_rfl ha)
    · push Not at ha
      let r := Nat.find ha
      have hre := Nat.find_spec ha
      have hpre (j : ℕ) (hj : j < r) : s.symm j = other.symm j := by
        by_contra hn
        exact (Nat.find_min ha hj) ⟨hj.trans hre.1, hn⟩
      have he := hmin s hsS r (fun j hj => (hh j (hj.trans hre.1)).trans (hpre j hj).symm)
      rw [hh r hre.1] at he
      exact (hre.2 (le_antisymm (hscmp r hre.1.le hpre) he)).elim
  · cases k with
    | zero => simp [ht0]
    | succ k =>
      have he := hh 0 (by omega)
      rw [ht0] at he
      exact (ho0 (by simpa using congrArg other he)).elim

end OMA.R_oeis_a300012_R1
