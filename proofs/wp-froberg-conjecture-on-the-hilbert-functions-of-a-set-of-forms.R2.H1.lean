import OMAReductions.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2

/-!
# Fröberg conjecture, reduction R2, step H1 (complete intersection case `r ≤ n`)

Credit: @bigdegenenergy
-/

open MvPolynomial Finset

namespace FrobH1Aux

open OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

def Dfin (n j : ℕ) : Finset (Fin n →₀ ℕ) := Finset.finsuppAntidiag Finset.univ j

lemma mem_Dfin {n j : ℕ} {a : Fin n →₀ ℕ} : a ∈ Dfin n j ↔ a.degree = j := by
  simp [Dfin, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

lemma card_Dfin {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (Dfin n m).card = (m + n - 1).choose (n - 1) := by
  unfold Dfin
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [Nat.add_comm n m]
  apply Nat.choose_symm_of_eq_add
  omega

noncomputable def ev {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (S : Finset (Fin r)) : Fin n →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single (Fin.castLE h i) (d i)

lemma ev_apply {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (S : Finset (Fin r)) (k : Fin n) :
    ev h d S k = ∑ i ∈ S, if Fin.castLE h i = k then d i else 0 := by
  simp [ev, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma ev_apply_cast {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (S : Finset (Fin r)) (i : Fin r) :
    ev h d S (Fin.castLE h i) = if i ∈ S then d i else 0 := by
  rw [ev_apply]
  simp [Fin.castLE_inj]

lemma degree_ev {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (S : Finset (Fin r)) :
    (ev h d S).degree = ∑ i ∈ S, d i := by
  unfold ev
  rw [map_sum]
  simp [Finsupp.degree_single]

lemma ev_le_iff {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (S : Finset (Fin r))
    (a : Fin n →₀ ℕ) :
    ev h d S ≤ a ↔ ∀ i ∈ S, d i ≤ a (Fin.castLE h i) := by
  constructor
  · intro hle i hi
    have := (Finsupp.le_def.mp hle) (Fin.castLE h i)
    rwa [ev_apply_cast, if_pos hi] at this
  · intro H
    rw [Finsupp.le_def]
    intro k
    by_cases hk : ∃ i ∈ S, Fin.castLE h i = k
    · obtain ⟨i, hi, rfl⟩ := hk
      rw [ev_apply_cast, if_pos hi]
      exact H i hi
    · have : ∀ i ∈ S, (if Fin.castLE h i = k then d i else 0) = 0 := by
        intro i hi
        rw [if_neg]
        intro e
        exact hk ⟨i, hi, e⟩
      rw [ev_apply, Finset.sum_eq_zero this]
      exact Nat.zero_le _

lemma card_ge (n j : ℕ) (e : Fin n →₀ ℕ) :
    ((Dfin n j).filter (fun a => e ≤ a)).card =
      if e.degree ≤ j then (Dfin n (j - e.degree)).card else 0 := by
  split_ifs with hej
  · apply Finset.card_nbij' (fun a => a - e) (fun b => b + e)
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Dfin] at ha ⊢
      obtain ⟨hd, he⟩ := ha
      have h1 : (a - e + e) = a := tsub_add_cancel_of_le he
      have h2 : (a - e).degree + e.degree = a.degree := by rw [← map_add, h1]
      omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Dfin] at hb ⊢
      refine ⟨?_, le_add_self⟩
      rw [map_add]
      omega
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Dfin] at ha
      exact tsub_add_cancel_of_le ha.2
    · intro b hb
      exact add_tsub_cancel_right b e
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hea
    rw [mem_Dfin] at ha
    have := Finsupp.degree_mono hea
    omega

lemma card_F {n r : ℕ} (hn : 1 ≤ n) (h : r ≤ n) (d : Fin r → ℕ) (j : ℕ)
    (S : Finset (Fin r)) :
    (((Dfin n j).filter (fun a => ∀ i ∈ S, d i ≤ a (Fin.castLE h i))).card : ℤ) =
      if ∑ i ∈ S, d i ≤ j then ((j - ∑ i ∈ S, d i + n - 1).choose (n - 1) : ℤ) else 0 := by
  have : (Dfin n j).filter (fun a => ∀ i ∈ S, d i ≤ a (Fin.castLE h i)) =
      (Dfin n j).filter (fun a => ev h d S ≤ a) := by
    apply Finset.filter_congr
    intro a _
    rw [ev_le_iff]
  rw [this, card_ge, degree_ev]
  by_cases hS : ∑ i ∈ S, d i ≤ j
  · rw [if_pos hS, if_pos hS, card_Dfin hn]
  · rw [if_neg hS, if_neg hS]
    simp

lemma inner {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (a : Fin n →₀ ℕ) :
    ∑ S : Finset (Fin r), ((-1 : ℤ) ^ S.card *
        (if (∀ i ∈ S, d i ≤ a (Fin.castLE h i)) then (1 : ℤ) else 0))
      = if (∀ i : Fin r, a (Fin.castLE h i) < d i) then 1 else 0 := by
  classical
  set B : Finset (Fin r) := Finset.univ.filter (fun i => d i ≤ a (Fin.castLE h i)) with hB
  have key : ∀ S : Finset (Fin r), ((-1 : ℤ) ^ S.card *
      (if (∀ i ∈ S, d i ≤ a (Fin.castLE h i)) then (1 : ℤ) else 0)) =
        if S ∈ B.powerset then (-1 : ℤ) ^ S.card else 0 := by
    intro S
    have hiff : (∀ i ∈ S, d i ≤ a (Fin.castLE h i)) ↔ S ∈ B.powerset := by
      simp [hB, Finset.subset_iff]
    by_cases hS : S ∈ B.powerset
    · rw [if_pos (hiff.2 hS), if_pos hS, mul_one]
    · have : ¬ (∀ i ∈ S, d i ≤ a (Fin.castLE h i)) := fun H => hS (hiff.1 H)
      rw [if_neg this, if_neg hS, mul_zero]
  simp only [key]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun S => S ∈ B.powerset) = B.powerset := by
    ext S
    simp
  rw [hf, Finset.sum_powerset_neg_one_pow_card]
  have hB0 : B = ∅ ↔ ∀ i : Fin r, a (Fin.castLE h i) < d i := by
    rw [hB, Finset.filter_eq_empty_iff]
    simp
  by_cases hh : B = ∅
  · rw [if_pos hh, if_pos (hB0.1 hh)]
  · rw [if_neg hh, if_neg (fun H => hh (hB0.2 H))]

lemma sum_card_F {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (j : ℕ) :
    ∑ S : Finset (Fin r), ((-1 : ℤ) ^ S.card *
      (((Dfin n j).filter (fun a => ∀ i ∈ S, d i ≤ a (Fin.castLE h i))).card : ℤ)) =
    (((Dfin n j).filter (fun a => ∀ i : Fin r, a (Fin.castLE h i) < d i)).card : ℤ) := by
  classical
  have c : ∀ (p : (Fin n →₀ ℕ) → Prop) [DecidablePred p],
      (((Dfin n j).filter p).card : ℤ) = ∑ a ∈ Dfin n j, if p a then (1 : ℤ) else 0 := by
    intro p _
    rw [Finset.sum_boole]
  simp only [c, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact inner h d a

lemma finrank_restrictSupport {n : ℕ} (s : Finset (Fin n →₀ ℕ)) :
    Module.finrank ℂ (MvPolynomial.restrictSupport ℂ (↑s : Set (Fin n →₀ ℕ))) = s.card := by
  calc Module.finrank ℂ (MvPolynomial.restrictSupport ℂ (↑s : Set (Fin n →₀ ℕ)))
      = Nat.card (↑s : Set (Fin n →₀ ℕ)) :=
        Module.finrank_eq_nat_card_basis
          (MvPolynomial.basisRestrictSupport ℂ (↑s : Set (Fin n →₀ ℕ)))
    _ = s.card := by simp [Nat.card_eq_fintype_card]

noncomputable def gen {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) : Fin r → MvPolynomial (Fin n) ℂ :=
  fun i => X (Fin.castLE h i) ^ d i

lemma range_gen {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) :
    Set.range (gen h d) = (fun s => monomial s (1 : ℂ)) ''
      Set.range (fun i => Finsupp.single (Fin.castLE h i) (d i)) := by
  rw [← Set.range_comp]
  apply congrArg
  funext i
  simp [gen, X_pow_eq_monomial]

lemma mem_span_gen {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (p : MvPolynomial (Fin n) ℂ) :
    p ∈ Ideal.span (Set.range (gen h d)) ↔
      ∀ a ∈ p.support, ∃ i : Fin r, d i ≤ a (Fin.castLE h i) := by
  rw [range_gen, mem_ideal_span_monomial_image]
  constructor
  · intro H a ha
    obtain ⟨s, ⟨i, rfl⟩, hs⟩ := H a ha
    exact ⟨i, Finsupp.single_le_iff.mp hs⟩
  · intro H a ha
    obtain ⟨i, hi⟩ := H a ha
    exact ⟨_, ⟨i, rfl⟩, Finsupp.single_le_iff.mpr hi⟩

lemma hom_eq {n : ℕ} (j : ℕ) :
    homogeneousSubmodule (Fin n) ℂ j = restrictSupport ℂ (↑(Dfin n j) : Set (Fin n →₀ ℕ)) := by
  rw [homogeneousSubmodule_eq_finsupp_supported]
  have : {d : Fin n →₀ ℕ | d.degree = j} = ↑(Dfin n j) := by
    ext a
    simp [mem_Dfin]
  rw [this]
  rfl

lemma inf_eq {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (j : ℕ) :
    (Ideal.span (Set.range (gen h d))).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin n) ℂ j =
      restrictSupport ℂ (↑((Dfin n j).filter
        (fun a => ∃ i : Fin r, d i ≤ a (Fin.castLE h i))) : Set (Fin n →₀ ℕ)) := by
  classical
  ext p
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem, hom_eq, mem_restrictSupport_iff,
    mem_restrictSupport_iff, mem_span_gen, Finset.coe_subset, Finset.coe_subset]
  constructor
  · rintro ⟨h1, h2⟩ a ha
    rw [Finset.mem_filter]
    exact ⟨h2 ha, h1 a ha⟩
  · intro H
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact (Finset.mem_filter.mp (H ha)).2
    · exact (Finset.mem_filter.mp (H ha)).1

lemma hilbert_eq {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (j : ℕ) :
    hilbertFn (gen h d) j =
      (((Dfin n j).filter (fun a => ∀ i : Fin r, a (Fin.castLE h i) < d i)).card : ℤ) := by
  classical
  unfold hilbertFn
  rw [inf_eq, hom_eq, finrank_restrictSupport, finrank_restrictSupport]
  have h1 := Finset.card_filter_add_card_filter_not (s := Dfin n j)
    (fun a => ∃ i : Fin r, d i ≤ a (Fin.castLE h i))
  have e : (Dfin n j).filter (fun a => ¬ ∃ i : Fin r, d i ≤ a (Fin.castLE h i)) =
      (Dfin n j).filter (fun a => ∀ i : Fin r, a (Fin.castLE h i) < d i) := by
    apply Finset.filter_congr
    intro a _
    simp
  rw [e] at h1
  omega

def Tfin {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (j : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Dfin n j).filter (fun a => ∀ i : Fin r, a (Fin.castLE h i) < d i)

lemma Tfin_succ {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) (j : ℕ)
    (hne : (Tfin h d (j + 1)).Nonempty) : (Tfin h d j).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  simp only [Tfin, Finset.mem_filter, mem_Dfin] at ha
  obtain ⟨hd, hlt⟩ := ha
  have h0 : a ≠ 0 := by
    intro h0
    rw [h0] at hd
    simp at hd
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp h0
  have hk' : 1 ≤ a k := by
    simp at hk
    omega
  have hle : Finsupp.single k 1 ≤ a := Finsupp.single_le_iff.mpr hk'
  have h1 : a - Finsupp.single k 1 + Finsupp.single k 1 = a := tsub_add_cancel_of_le hle
  have h2 : (a - Finsupp.single k 1).degree + 1 = a.degree := by
    have := congrArg Finsupp.degree h1
    rw [map_add, Finsupp.degree_single] at this
    exact this
  refine ⟨a - Finsupp.single k 1, ?_⟩
  simp only [Tfin, Finset.mem_filter, mem_Dfin]
  refine ⟨by omega, fun i => ?_⟩
  rw [Finsupp.tsub_apply]
  exact (Nat.sub_le _ _).trans_lt (hlt i)

lemma Tfin_nonempty_le {n r : ℕ} (h : r ≤ n) (d : Fin r → ℕ) {i j : ℕ} (hij : i ≤ j)
    (hne : (Tfin h d j).Nonempty) : (Tfin h d i).Nonempty := by
  induction j, hij using Nat.le_induction with
  | base => exact hne
  | succ j hij ih => exact ih (Tfin_succ h d j hne)

lemma coeffE_eq {n r : ℕ} (hn : 1 ≤ n) (h : r ≤ n) (d : Fin r → ℕ) (j : ℕ) :
    coeffE n d j = ((Tfin h d j).card : ℤ) := by
  unfold coeffE Tfin
  rw [← sum_card_F h d j]
  apply Finset.sum_congr rfl
  intro S _
  rw [card_F hn h d j S]

end FrobH1Aux

theorem OMA.solution :
    OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2.H1 := by
  intro n r d hn hd hr
  refine ⟨FrobH1Aux.gen hr d, ?_, ?_⟩
  · intro i
    exact MvPolynomial.isHomogeneous_X_pow _ _
  · intro j
    have hh : OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.hilbertFn
        (FrobH1Aux.gen hr d) j = ((FrobH1Aux.Tfin hr d j).card : ℤ) :=
      FrobH1Aux.hilbert_eq hr d j
    by_cases hall : ∀ i ≤ j, 0 < OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.coeffE n d i
    · unfold OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.expected
      rw [if_pos hall, FrobH1Aux.coeffE_eq hn hr d j, hh]
    · unfold OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.expected
      rw [if_neg hall, hh]
      push_neg at hall
      obtain ⟨i, hij, hi⟩ := hall
      rw [FrobH1Aux.coeffE_eq hn hr d i] at hi
      have hi0 : (FrobH1Aux.Tfin hr d i) = ∅ := by
        apply Finset.card_eq_zero.mp
        omega
      have hj0 : (FrobH1Aux.Tfin hr d j) = ∅ := by
        by_contra hne
        have := FrobH1Aux.Tfin_nonempty_le hr d hij (Finset.nonempty_iff_ne_empty.mpr hne)
        rw [hi0] at this
        exact Finset.not_nonempty_empty this
      rw [hj0]
      simp
