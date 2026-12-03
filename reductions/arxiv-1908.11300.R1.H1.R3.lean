import OMAReductions.R_arxiv_1908_11300_R1

/-!
# Graceful difference labelings for every union of four odd circuits

The signed difference convention and conjecture are due to Hertz and Picouleau,
arXiv:1908.11300. The supporting extension, pumping and relabeling lemmas below
are from @mht77 (Left to Solve PR 117299), building on @EmircanEsen (PR 46084).
The nine-cycle labeling is from @mht77 (PR 115712). We check one further
forbidden difference on that labeling, prove the four-cycle conclusion, and
supply the bounded witnesses. Credit for this four-cycle argument: @speech115.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R3

open OMA.S_arxiv_1908_11300

/-- At least five odd circuits, with a triangle present. -/
def H1 : Prop :=
  ∀ ks : List ℕ, 5 ≤ ks.length → 3 ∈ ks →
    (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) → OMA.S_arxiv_1908_11300.HasGDL ks

/-- At least five odd circuits, all of length at least five. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 5 ≤ ks.length → (∀ k ∈ ks, 5 ≤ k ∧ k % 2 = 1) →
    OMA.S_arxiv_1908_11300.HasGDL ks

section

private lemma card_vert (ks : List ℕ) : Fintype.card (Vert ks) = ks.sum := by
  simp only [Vert, Fintype.card_sigma, Fintype.card_fin]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ]

private lemma hasGDL_of_nat {ks : List ℕ} (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ)) :
    HasGDL ks := by
  let g : Vert ks → Fin (Fintype.card (Vert ks)) :=
    fun v => ⟨f v, by rw [card_vert]; exact hbound v⟩
  have hg : Function.Injective g := fun u v h => hinj (congrArg Fin.val h)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩
  refine ⟨Equiv.ofBijective g hbij, ?_⟩
  intro u v h
  exact hdiff h

private lemma nat_of_hasGDL {ks : List ℕ} (h : HasGDL ks) :
    ∃ f : Vert ks → ℕ, (∀ v, f v < ks.sum) ∧ Function.Injective f ∧
      Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ) := by
  rcases h with ⟨e, he⟩
  refine ⟨fun v => (e v : ℕ), ?_, ?_, ?_⟩
  · intro v; rw [← card_vert]; exact (e v).isLt
  · intro u v huv; exact e.injective (Fin.ext huv)
  · exact he

private lemma finRotate_val {n : ℕ} (j : Fin n) :
    (finRotate n j : ℕ) = if j.1 + 1 < n then j.1 + 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    cases m with
    | zero =>
      simp
    | succ m' =>
      rw [finRotate_apply, Fin.val_add_one]
      have hj : j.1 < m' + 2 := j.2
      by_cases h : j.1 + 1 < m' + 2
      · rw [if_pos h]
        have hne : j ≠ Fin.last (m' + 1) := by
          intro heq
          have : j.1 = m' + 1 := by simpa [Fin.val_last] using congrArg Fin.val heq
          omega
        rw [if_neg hne]
      · rw [if_neg h]
        have heq : j = Fin.last (m' + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        rw [if_pos heq]

private lemma finRotate_cast {m n : ℕ} (h : m = n) (j : Fin m) :
    (finRotate m j).cast h = finRotate n (j.cast h) := by
  subst h; rfl

private lemma perm_equiv {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    ∃ e : Fin ks₁.length ≃ Fin ks₂.length, ∀ i, ks₂[e i] = ks₁[i] := by
  induction hp with
  | nil =>
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      (finSuccEquiv l₁.length).trans
        ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm)
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp [e']
    · intro j
      simp only [e', Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv_symm_some, Fin.getElem_fin, Fin.val_succ,
        List.getElem_cons_succ]
      exact he j
  | swap x y l =>
    let i0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let i1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap i0 i1
    refine ⟨e, fun i => ?_⟩
    rcases i with ⟨n, hn⟩
    match n with
    | 0 =>
      have h : (e ⟨0, hn⟩).1 = 1 := congrArg Fin.val (Equiv.swap_apply_left i0 i1)
      simp only [Fin.getElem_fin, h]; rfl
    | 1 =>
      have h : (e ⟨1, hn⟩).1 = 0 := congrArg Fin.val (Equiv.swap_apply_right i0 i1)
      simp only [Fin.getElem_fin, h]; rfl
    | n + 2 =>
      have h0 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ i0 := by
        intro h; have := congrArg Fin.val h; simp [i0] at this
      have h1 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ i1 := by
        intro h; have := congrArg Fin.val h; simp [i1] at this
      have h : (e ⟨n + 2, hn⟩).1 = n + 2 := congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
      simp only [Fin.getElem_fin, h]; rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => by simp [he₂, he₁]⟩

private lemma hasGDL_perm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) (h : HasGDL ks₁) :
    HasGDL ks₂ := by
  rcases nat_of_hasGDL h with ⟨f, hbound, hinj, hdiff⟩
  rcases perm_equiv hp.symm with ⟨e, he⟩
  let V : Vert ks₂ → Vert ks₁ := fun v => ⟨e v.1, v.2.cast (he v.1).symm⟩
  have hV_inj : Function.Injective V := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hi : e i₁ = e i₂ := congrArg Sigma.fst hEq
    have hi' : i₁ = i₂ := e.injective hi
    subst hi'
    have hj : j₁.cast (he i₁).symm = j₂.cast (he i₁).symm := eq_of_heq (Sigma.mk.inj hEq).2
    have hj' : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hj)
    subst hj'; rfl
  have hV_next : ∀ v, V (next v) = next (V v) := by
    intro ⟨i, j⟩
    simp only [V, next]
    exact Sigma.ext rfl (heq_of_eq (finRotate_cast (he i).symm j))
  refine hasGDL_of_nat (fun v => f (V v)) ?_ (hinj.comp hV_inj) ?_
  · intro v
    rw [← hp.sum_eq]
    exact hbound (V v)
  · intro u v huv
    apply hV_inj
    apply hdiff
    simpa [hV_next] using huv

lemma ping_pong_A_to_B {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hA1 : f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 1)
    (hA2 : f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 1) :
    ∃ f' : Vert ((k + 2) :: rest) → ℕ,
      (∀ v, f' v < ((k + 2) :: rest).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨k + 1, by simp⟩⟩ = 0 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = ((k + 2) :: rest).sum - 2 ∧
      (∀ v (d : ℤ), (f' (next v) : ℤ) - f' v = d → d + 2 ≤ ((k :: rest).sum : ℤ) →
        2 ≤ d + ((k :: rest).sum : ℤ) → ∃ u, (f (next u) : ℤ) - f u = d) := by
  let m := (k :: rest).sum
  have hm : 2 ≤ m := by simp [m]; omega
  let f' : Vert ((k + 2) :: rest) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 =>
      if hj : j.1 < k then f ⟨⟨0, by simp⟩, ⟨j.1, hj⟩⟩ + 1
      else if j.1 = k then m + 1
      else 0
    | i' + 1 => f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1
  have hno_max : ∀ u : Vert (k :: rest), (f (next u) : ℤ) - f u ≠ (m - 1 : ℤ) := by
    intro u hEq
    have hu1 := hbound (next u)
    have hu2 := hbound u
    have hfu : f u = 0 := by omega
    have hfnu : f (next u) = m - 1 := by omega
    have hnu : next u = ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ := hinj (by rw [hfnu, hA2])
    rcases u with ⟨⟨ui, hui⟩, uj⟩
    have hui0 : ui = 0 := by
      have := congrArg (fun x => x.1.1) hnu
      simpa [next] using this
    subst hui0
    have huj : (finRotate ((k :: rest)[0]) uj).1 = 0 := congrArg (fun x => x.2.1) hnu
    rw [finRotate_val] at huj
    have huj_lt : uj.1 < k := uj.2
    have huj_last : uj.1 = k - 1 := by
      change (if uj.1 + 1 < k then uj.1 + 1 else 0) = 0 at huj
      split_ifs at huj <;> omega
    have heq_u : (⟨⟨0, hui⟩, uj⟩ : Vert (k :: rest)) = ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ :=
      Sigma.ext rfl (heq_of_eq (Fin.ext huj_last))
    rw [heq_u, hA1] at hfu
    omega
  have hf'_bound : ∀ v, f' v < ((k + 2) :: rest).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change (if hj : j.1 < k then f ⟨⟨0, by simp⟩, ⟨j.1, hj⟩⟩ + 1 else if j.1 = k then m + 1 else 0) < (k + 2) + rest.sum
      split_ifs with hj
      · have := hbound ⟨⟨0, by simp⟩, ⟨j.1, hj⟩⟩; rw [List.sum_cons] at this; omega
      · change m + 1 < (k + 2) + rest.sum; simp only [m, List.sum_cons]; omega
      · omega
    | succ i' =>
      have := hbound ⟨⟨i' + 1, by simpa using hi⟩, j⟩
      change f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 < (k + 2) + rest.sum
      rw [List.sum_cons] at this; omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change (if hj : j₁.1 < k then f ⟨⟨0, by simp⟩, ⟨j₁.1, hj⟩⟩ + 1 else if j₁.1 = k then m + 1 else 0) =
          (if hj : j₂.1 < k then f ⟨⟨0, by simp⟩, ⟨j₂.1, hj⟩⟩ + 1 else if j₂.1 = k then m + 1 else 0) at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases h1 : j₁.1 < k <;> by_cases h2 : j₂.1 < k
          · rw [dif_pos h1, dif_pos h2] at hEq
            have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1, h1⟩⟩ = f ⟨⟨0, by simp⟩, ⟨j₂.1, h2⟩⟩ by omega)
            exact congrArg (fun x => x.2.1) hv
          · rw [dif_pos h1, dif_neg h2] at hEq
            have := hbound ⟨⟨0, by simp⟩, ⟨j₁.1, h1⟩⟩; split_ifs at hEq <;> omega
          · rw [dif_neg h1, dif_pos h2] at hEq
            have := hbound ⟨⟨0, by simp⟩, ⟨j₂.1, h2⟩⟩; split_ifs at hEq <;> omega
          · rw [dif_neg h1, dif_neg h2] at hEq
            split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        change (if hj : j₁.1 < k then f ⟨⟨0, by simp⟩, ⟨j₁.1, hj⟩⟩ + 1 else if j₁.1 = k then m + 1 else 0) =
          f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hb := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases h1 : j₁.1 < k
        · rw [dif_pos h1] at hEq
          have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1, h1⟩⟩ = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg h1] at hEq
          split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 =
          (if hj : j₂.1 < k then f ⟨⟨0, by simp⟩, ⟨j₂.1, hj⟩⟩ + 1 else if j₂.1 = k then m + 1 else 0) at hEq
        have hb := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases h2 : j₂.1 < k
        · rw [dif_pos h2] at hEq
          have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ = f ⟨⟨0, by simp⟩, ⟨j₂.1, h2⟩⟩ by omega)
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg h2] at hEq
          split_ifs at hEq <;> omega
      | succ i₂' =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin (k + 2),
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if hlt : j.1 < k - 1 then
          (f (next ⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩) : ℤ) - f ⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩
        else if j.1 = k - 1 then (m - 1 : ℤ)
        else if j.1 = k then -(m + 1 : ℤ)
        else (m : ℤ) := by
    intro j
    have hj : j.1 < k + 2 := j.2
    change ((if h1 : (finRotate (k + 2) j).1 < k then f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1, h1⟩⟩ + 1
        else if (finRotate (k + 2) j).1 = k then m + 1 else 0 : ℕ) : ℤ) -
      ((if h2 : j.1 < k then f ⟨⟨0, by simp⟩, ⟨j.1, h2⟩⟩ + 1
        else if j.1 = k then m + 1 else 0 : ℕ) : ℤ) = _
    by_cases h1 : j.1 < k - 1
    · rw [dif_pos h1]
      have hrot1 : (finRotate (k + 2) j).1 = j.1 + 1 := by rw [finRotate_val]; split_ifs <;> omega
      have hrot2 : (finRotate k ⟨j.1, by omega⟩).1 = j.1 + 1 := by
        rw [finRotate_val]; simp only [Fin.val_mk]; split_ifs <;> omega
      have hj1 : (finRotate (k + 2) j).1 < k := by omega
      have hjk : j.1 < k := by omega
      rw [dif_pos hj1, dif_pos hjk]
      have hfin : (⟨(finRotate (k + 2) j).1, hj1⟩ : Fin k) = finRotate k ⟨j.1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; rw [hrot1, hrot2])
      have hEq1 : f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1, hj1⟩⟩ =
          f (next ⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩) := by
        congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
      rw [hEq1]; omega
    · rw [dif_neg h1]
      by_cases h2 : j.1 = k - 1
      · rw [if_pos h2]
        have hrot : (finRotate (k + 2) j).1 = k := by rw [finRotate_val]; split_ifs <;> omega
        have hjk : j.1 < k := by omega
        have hnlt : ¬ (finRotate (k + 2) j).1 < k := by omega
        rw [dif_neg hnlt, if_pos hrot, dif_pos hjk]
        have hfin : (⟨j.1, hjk⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext h2
        rw [hfin, hA1]; omega
      · rw [if_neg h2]
        by_cases h3 : j.1 = k
        · rw [if_pos h3]
          have hrot : (finRotate (k + 2) j).1 = k + 1 := by rw [finRotate_val]; split_ifs <;> omega
          have hnlt1 : ¬ (finRotate (k + 2) j).1 < k := by omega
          have hne1 : (finRotate (k + 2) j).1 ≠ k := by omega
          have hnlt2 : ¬ j.1 < k := by omega
          rw [dif_neg hnlt1, if_neg hne1, dif_neg hnlt2, if_pos h3]
          omega
        · rw [if_neg h3]
          have h4 : j.1 = k + 1 := by omega
          have hrot : (finRotate (k + 2) j).1 = 0 := by rw [finRotate_val]; split_ifs <;> omega
          have hlt0 : (finRotate (k + 2) j).1 < k := by omega
          have hnlt2 : ¬ j.1 < k := by omega
          rw [dif_pos hlt0, dif_neg hnlt2, if_neg h3]
          have hfin : (⟨(finRotate (k + 2) j).1, hlt0⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hrot
          rw [hfin, hA2]; omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < ((k + 2) :: rest).length)
      (j : Fin (rest[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    dsimp only at hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases a1 : j₁.1 < k - 1 <;> by_cases a2 : j₂.1 < k - 1
          · rw [dif_pos a1, dif_pos a2] at hEq
            have hv := hdiff hEq
            exact congrArg (fun x => x.2.1) hv
          · rw [dif_pos a1, dif_neg a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₁.1, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₁.1, by simp; omega⟩⟩
            split_ifs at hEq
            · exact absurd hEq (hno_max _)
            · omega
            · omega
          · rw [dif_neg a1, dif_pos a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₂.1, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₂.1, by simp; omega⟩⟩
            split_ifs at hEq
            · exact absurd hEq.symm (hno_max _)
            · omega
            · omega
          · rw [dif_neg a1, dif_neg a2] at hEq
            split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩)
        have hb2 := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases a1 : j₁.1 < k - 1
        · rw [dif_pos a1] at hEq
          have hv := hdiff hEq
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg a1] at hEq
          split_ifs at hEq
          · exact absurd hEq.symm (hno_max _)
          · omega
          · omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩)
        have hb2 := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases a2 : j₂.1 < k - 1
        · rw [dif_pos a2] at hEq
          have hv := hdiff hEq
          have h10 := congrArg (fun x => x.1.1) hv; simp at h10
        · rw [dif_neg a2] at hEq
          split_ifs at hEq
          · exact absurd hEq (hno_max _)
          · omega
          · omega
      | succ i₂' =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hv := hdiff hEq
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  · change (if hj : k + 1 < k then _ else if k + 1 = k then m + 1 else 0) = 0
    simp
  · change (if hj : 0 < k then f ⟨⟨0, by simp⟩, ⟨0, hj⟩⟩ + 1 else _) = (k + 2) + rest.sum - 2
    rw [dif_pos (by omega : 0 < k), hA2]
    simp only [List.sum_cons]; omega
  · intro ⟨⟨i, hi⟩, j⟩ d hEq hd1 hd2
    have hmz : ((k :: rest).sum : ℤ) = (m : ℤ) := rfl
    cases i with
    | zero =>
      rw [hf'_diff0 j] at hEq
      by_cases a1 : j.1 < k - 1
      · rw [dif_pos a1] at hEq
        exact ⟨⟨⟨0, by simp⟩, ⟨j.1, by simp; omega⟩⟩, hEq⟩
      · rw [dif_neg a1] at hEq
        split_ifs at hEq <;> omega
    | succ i' =>
      rw [hf'_diffS i' hi j] at hEq
      exact ⟨⟨⟨i' + 1, by simpa using hi⟩, j⟩, hEq⟩

lemma ping_pong_B_to_A {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hB1 : f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 0)
    (hB2 : f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 2) :
    ∃ f' : Vert ((k + 2) :: rest) → ℕ,
      (∀ v, f' v < ((k + 2) :: rest).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨k + 1, by simp⟩⟩ = 1 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = ((k + 2) :: rest).sum - 1 ∧
      (∀ v (d : ℤ), (f' (next v) : ℤ) - f' v = d → d + 2 ≤ ((k :: rest).sum : ℤ) →
        2 ≤ d + ((k :: rest).sum : ℤ) → ∃ u, (f (next u) : ℤ) - f u = d) := by
  let m := (k :: rest).sum
  have hm : 2 ≤ m := by simp [m]; omega
  let f' : Vert ((k + 2) :: rest) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 =>
      if j.1 = 0 then m + 1
      else if j.1 = 1 then 0
      else f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp at this ⊢; omega⟩⟩ + 1
    | i' + 1 => f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1
  have hno_max : ∀ u : Vert (k :: rest), (f (next u) : ℤ) - f u ≠ (m - 1 : ℤ) := by
    intro u hEq
    have hu1 := hbound (next u)
    have hu2 := hbound u
    have hfu : f u = 0 := by omega
    have hfnu : f (next u) = m - 1 := by omega
    have hu : u = ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ := hinj (by rw [hfu, hB1])
    have hrot : next (⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ : Vert (k :: rest)) =
        ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ := by
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      change (finRotate k ⟨k - 1, by omega⟩).1 = 0
      rw [finRotate_val]; simp only [Fin.val_mk]; split_ifs <;> omega
    rw [hu, hrot, hB2] at hfnu
    omega
  have hf'_bound : ∀ v, f' v < ((k + 2) :: rest).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change (if j.1 = 0 then m + 1 else if j.1 = 1 then 0
        else f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp at this ⊢; omega⟩⟩ + 1) < (k + 2) + rest.sum
      split_ifs
      · change m + 1 < (k + 2) + rest.sum; simp only [m, List.sum_cons]; omega
      · omega
      · have := hbound ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp at this ⊢; omega⟩⟩
        rw [List.sum_cons] at this; omega
    | succ i' =>
      have := hbound ⟨⟨i' + 1, by simpa using hi⟩, j⟩
      change f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 < (k + 2) + rest.sum
      rw [List.sum_cons] at this; omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change (if j₁.1 = 0 then m + 1 else if j₁.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by have := j₁.2; simp at this ⊢; omega⟩⟩ + 1) =
          (if j₂.1 = 0 then m + 1 else if j₂.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by have := j₂.2; simp at this ⊢; omega⟩⟩ + 1) at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases a1 : j₁.1 = 0 <;> by_cases a2 : j₂.1 = 0
          · omega
          · rw [if_pos a1, if_neg a2] at hEq
            by_cases b2 : j₂.1 = 1
            · rw [if_pos b2] at hEq; omega
            · rw [if_neg b2] at hEq; have := hbound ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩; omega
          · rw [if_neg a1, if_pos a2] at hEq
            by_cases b1 : j₁.1 = 1
            · rw [if_pos b1] at hEq; omega
            · rw [if_neg b1] at hEq; have := hbound ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩; omega
          · rw [if_neg a1, if_neg a2] at hEq
            by_cases b1 : j₁.1 = 1 <;> by_cases b2 : j₂.1 = 1
            · omega
            · rw [if_pos b1, if_neg b2] at hEq; omega
            · rw [if_neg b1, if_pos b2] at hEq; omega
            · rw [if_neg b1, if_neg b2] at hEq
              have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩ =
                  f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩ by omega)
              have := congrArg (fun x => x.2.1) hv
              simp at this; omega)
        subst hj; rfl
      | succ i₂' =>
        change (if j₁.1 = 0 then m + 1 else if j₁.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by have := j₁.2; simp at this ⊢; omega⟩⟩ + 1) =
          f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hb := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases a1 : j₁.1 = 0
        · rw [if_pos a1] at hEq; omega
        · rw [if_neg a1] at hEq
          by_cases b1 : j₁.1 = 1
          · rw [if_pos b1] at hEq; omega
          · rw [if_neg b1] at hEq
            have hv := hinj (show f ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by have := j₁.2; simp at this ⊢; omega⟩⟩ =
                f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
            have h10 := congrArg (fun x => x.1.1) hv; simp at h10
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 =
          (if j₂.1 = 0 then m + 1 else if j₂.1 = 1 then 0
          else f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by have := j₂.2; simp at this ⊢; omega⟩⟩ + 1) at hEq
        have hb := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases a2 : j₂.1 = 0
        · rw [if_pos a2] at hEq; omega
        · rw [if_neg a2] at hEq
          by_cases b2 : j₂.1 = 1
          · rw [if_pos b2] at hEq; omega
          · rw [if_neg b2] at hEq
            have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ =
                f ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by have := j₂.2; simp at this ⊢; omega⟩⟩ by omega)
            have h10 := congrArg (fun x => x.1.1) hv; simp at h10
      | succ i₂' =>
        change f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩ =
            f ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin (k + 2),
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if j.1 = 0 then -(m + 1 : ℤ)
        else if j.1 = 1 then (m - 1 : ℤ)
        else if j.1 = k + 1 then (m : ℤ)
        else (f (next ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp; omega⟩⟩) : ℤ) -
          f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp; omega⟩⟩ := by
    intro j
    have hj : j.1 < k + 2 := j.2
    change ((if (finRotate (k + 2) j).1 = 0 then m + 1 else if (finRotate (k + 2) j).1 = 1 then 0
        else f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1 - 2, by have := (finRotate (k + 2) j).2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ + 1 : ℕ) : ℤ) -
      ((if j.1 = 0 then m + 1 else if j.1 = 1 then 0
        else f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ + 1 : ℕ) : ℤ) = _
    by_cases h0 : j.1 = 0
    · rw [if_pos h0]
      have hrot : (finRotate (k + 2) j).1 = 1 := by rw [finRotate_val]; split_ifs <;> omega
      rw [if_neg (by omega : (finRotate (k + 2) j).1 ≠ 0), if_pos hrot, if_pos h0]
      omega
    · rw [if_neg h0]
      by_cases h1 : j.1 = 1
      · rw [if_pos h1]
        have hrot : (finRotate (k + 2) j).1 = 2 := by rw [finRotate_val]; split_ifs <;> omega
        rw [if_neg (by omega : (finRotate (k + 2) j).1 ≠ 0),
          if_neg (by omega : (finRotate (k + 2) j).1 ≠ 1), if_neg h0, if_pos h1]
        have hfin : (⟨(finRotate (k + 2) j).1 - 2, by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_mk]; omega)
        have hEq1 : f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1 - 2, by have := (finRotate (k + 2) j).2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ =
            f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ := by
          congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
        rw [hEq1, hB2]; omega
      · rw [if_neg h1]
        by_cases hlast : j.1 = k + 1
        · rw [if_pos hlast]
          have hrot : (finRotate (k + 2) j).1 = 0 := by rw [finRotate_val]; split_ifs <;> omega
          rw [if_pos hrot, if_neg h0, if_neg h1]
          have hfin : (⟨j.1 - 2, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_mk]; omega)
          have hEq1 : f ⟨⟨0, by simp⟩, ⟨j.1 - 2, by simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ =
              f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ := by
            congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
          rw [hEq1, hB1]; omega
        · rw [if_neg hlast]
          have hrot : (finRotate (k + 2) j).1 = j.1 + 1 := by rw [finRotate_val]; split_ifs <;> omega
          rw [if_neg (by omega : (finRotate (k + 2) j).1 ≠ 0),
            if_neg (by omega : (finRotate (k + 2) j).1 ≠ 1), if_neg h0, if_neg h1]
          have hrotk : (finRotate k ⟨j.1 - 2, by omega⟩).1 = j.1 - 1 := by
            rw [finRotate_val]; simp only [Fin.val_mk]; split_ifs <;> omega
          have hfin : (⟨(finRotate (k + 2) j).1 - 2, by omega⟩ : Fin k) =
              finRotate k ⟨j.1 - 2, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_mk]; rw [hrot, hrotk]; omega)
          have hEq1 : f ⟨⟨0, by simp⟩, ⟨(finRotate (k + 2) j).1 - 2, by have := (finRotate (k + 2) j).2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]; omega⟩⟩ =
              f (next ⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp; omega⟩⟩) := by
            congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
          rw [hEq1]; omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < ((k + 2) :: rest).length)
      (j : Fin (rest[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i' + 1, by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i' + 1, by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    dsimp only at hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
        have hj1 : j₁.1 < k + 2 := j₁.2
        have hj2 : j₂.1 < k + 2 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by
          by_cases a1 : j₁.1 = 0 <;> by_cases a2 : j₂.1 = 0
          · omega
          · rw [if_pos a1, if_neg a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩
            split_ifs at hEq <;> omega
          · rw [if_neg a1, if_pos a2] at hEq
            have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩)
            have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩
            split_ifs at hEq <;> omega
          · rw [if_neg a1, if_neg a2] at hEq
            by_cases b1 : j₁.1 = 1 <;> by_cases b2 : j₂.1 = 1
            · omega
            · rw [if_pos b1, if_neg b2] at hEq
              by_cases c2 : j₂.1 = k + 1
              · rw [if_pos c2] at hEq; omega
              · rw [if_neg c2] at hEq; exact absurd hEq.symm (hno_max _)
            · rw [if_neg b1, if_pos b2] at hEq
              by_cases c1 : j₁.1 = k + 1
              · rw [if_pos c1] at hEq; omega
              · rw [if_neg c1] at hEq; exact absurd hEq (hno_max _)
            · rw [if_neg b1, if_neg b2] at hEq
              by_cases c1 : j₁.1 = k + 1 <;> by_cases c2 : j₂.1 = k + 1
              · omega
              · rw [if_pos c1, if_neg c2] at hEq
                have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩)
                have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₂.1 - 2, by simp; omega⟩⟩
                omega
              · rw [if_neg c1, if_pos c2] at hEq
                have hb1 := hbound (next ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩)
                have hb2 := hbound ⟨⟨0, by simp⟩, ⟨j₁.1 - 2, by simp; omega⟩⟩
                omega
              · rw [if_neg c1, if_neg c2] at hEq
                have hv := hdiff hEq
                have := congrArg (fun x => x.2.1) hv
                simp at this; omega)
        subst hj; rfl
      | succ i₂' =>
        rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩)
        have hb2 := hbound ⟨⟨i₂' + 1, by simpa using hi₂⟩, j₂⟩
        by_cases a1 : j₁.1 = 0
        · rw [if_pos a1] at hEq; omega
        · rw [if_neg a1] at hEq
          by_cases b1 : j₁.1 = 1
          · rw [if_pos b1] at hEq; exact absurd hEq.symm (hno_max _)
          · rw [if_neg b1] at hEq
            by_cases c1 : j₁.1 = k + 1
            · rw [if_pos c1] at hEq; omega
            · rw [if_neg c1] at hEq
              have hv := hdiff hEq
              have h10 := congrArg (fun x => x.1.1) hv; simp at h10
    | succ i₁' =>
      cases i₂ with
      | zero =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
        have hb1 := hbound (next ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩)
        have hb2 := hbound ⟨⟨i₁' + 1, by simpa using hi₁⟩, j₁⟩
        by_cases a2 : j₂.1 = 0
        · rw [if_pos a2] at hEq; omega
        · rw [if_neg a2] at hEq
          by_cases b2 : j₂.1 = 1
          · rw [if_pos b2] at hEq; exact absurd hEq (hno_max _)
          · rw [if_neg b2] at hEq
            by_cases c2 : j₂.1 = k + 1
            · rw [if_pos c2] at hEq; omega
            · rw [if_neg c2] at hEq
              have hv := hdiff hEq
              have h10 := congrArg (fun x => x.1.1) hv; simp at h10
      | succ i₂' =>
        rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
        have hv := hdiff hEq
        have h1 : i₁' = i₂' := by have := congrArg (fun x => x.1.1) hv; simp at this; exact this
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  · change (if k + 1 = 0 then m + 1 else if k + 1 = 1 then 0
      else f ⟨⟨0, by simp⟩, ⟨k + 1 - 2, by simp; omega⟩⟩ + 1) = 1
    rw [if_neg (by omega), if_neg (by omega)]
    have hEq1 : f ⟨⟨0, by simp⟩, ⟨k + 1 - 2, by simp; omega⟩⟩ =
        f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ := rfl
    rw [hEq1, hB1]
  · change m + 1 = (k + 2) + rest.sum - 1
    simp only [m, List.sum_cons]; omega
  · intro ⟨⟨i, hi⟩, j⟩ d hEq hd1 hd2
    have hmz : ((k :: rest).sum : ℤ) = (m : ℤ) := rfl
    cases i with
    | zero =>
      rw [hf'_diff0 j] at hEq
      by_cases a1 : j.1 = 0
      · rw [if_pos a1] at hEq; omega
      · rw [if_neg a1] at hEq
        by_cases b1 : j.1 = 1
        · rw [if_pos b1] at hEq; omega
        · rw [if_neg b1] at hEq
          by_cases c1 : j.1 = k + 1
          · rw [if_pos c1] at hEq; omega
          · rw [if_neg c1] at hEq
            exact ⟨⟨⟨0, by simp⟩, ⟨j.1 - 2, by have := j.2; simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at this ⊢; omega⟩⟩, hEq⟩
    | succ i' =>
      rw [hf'_diffS i' hi j] at hEq
      exact ⟨⟨⟨i' + 1, by simpa using hi⟩, j⟩, hEq⟩

lemma rev_label {ks : List ℕ} (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v) :
    ∃ g : Vert ks → ℕ, (∀ v, g v < ks.sum) ∧ Function.Injective g ∧
      (Function.Injective fun v => (g (next v) : ℤ) - g v) ∧
      ∀ v, (g (next v) : ℤ) - g v = -((f (next v) : ℤ) - f v) := by
  have hdeq : ∀ v, ((ks.sum - 1 - f (next v) : ℕ) : ℤ) - ((ks.sum - 1 - f v : ℕ) : ℤ) =
      -((f (next v) : ℤ) - f v) :=
    fun v => by have := hbound (next v); have := hbound v; omega
  refine ⟨fun v => ks.sum - 1 - f v,
    fun v => by have := hbound v; show ks.sum - 1 - f v < ks.sum; omega, ?_, ?_, hdeq⟩
  · intro u v hEq
    have := hbound u; have := hbound v
    exact hinj (by simp only at hEq; omega)
  · intro u v hEq
    simp only at hEq
    rw [hdeq, hdeq] at hEq
    exact hdiff (by simp only; omega)

lemma ping_pong_avoid {k : ℕ} {rest : List ℕ} (hk : 2 ≤ k) (t : ℕ) (S : ℤ → Prop)
    (f : Vert (k :: rest) → ℕ)
    (hbound : ∀ v, f v < (k :: rest).sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hstate : (f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 1 ∧
               f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 1) ∨
              (f ⟨⟨0, by simp⟩, ⟨k - 1, by simp; omega⟩⟩ = 0 ∧
               f ⟨⟨0, by simp⟩, ⟨0, by simp; omega⟩⟩ = (k :: rest).sum - 2))
    (hS : ∀ d, S d → d + 2 ≤ ((k :: rest).sum : ℤ) ∧ 2 ≤ d + ((k :: rest).sum : ℤ))
    (hno : ∀ v, ¬ S ((f (next v) : ℤ) - f v)) :
    ∃ f' : Vert ((k + 2 * t) :: rest) → ℕ,
      (∀ v, f' v < ((k + 2 * t) :: rest).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      (∀ v, ¬ S ((f' (next v) : ℤ) - f' v)) := by
  induction t generalizing k f with
  | zero => exact ⟨f, hbound, hinj, hdiff, hno⟩
  | succ t ih =>
    have heq : k + 2 + 2 * t = k + 2 * (t + 1) := by omega
    rw [← heq]
    have hS' : ∀ d, S d → d + 2 ≤ (((k + 2) :: rest).sum : ℤ) ∧
        2 ≤ d + (((k + 2) :: rest).sum : ℤ) := by
      intro d hd
      have := hS d hd
      simp only [List.sum_cons] at this ⊢
      push_cast at this ⊢
      omega
    have hlift : ∀ f1 : Vert ((k + 2) :: rest) → ℕ,
        (∀ v (d : ℤ), (f1 (next v) : ℤ) - f1 v = d → d + 2 ≤ ((k :: rest).sum : ℤ) →
          2 ≤ d + ((k :: rest).sum : ℤ) → ∃ u, (f (next u) : ℤ) - f u = d) →
        ∀ v, ¬ S ((f1 (next v) : ℤ) - f1 v) := by
      intro f1 hsm v hv
      obtain ⟨h1, h2⟩ := hS _ hv
      obtain ⟨u, hu⟩ := hsm v _ rfl h1 h2
      exact hno u (by rw [hu]; exact hv)
    rcases hstate with ⟨hA1, hA2⟩ | ⟨hB1, hB2⟩
    · obtain ⟨f1, hb1, hi1, hd1, hs1, hs2, hsm⟩ := ping_pong_A_to_B hk f hbound hinj hdiff hA1 hA2
      exact ih (by omega : 2 ≤ k + 2) f1 hb1 hi1 hd1 (Or.inr ⟨hs1, hs2⟩) hS' (hlift f1 hsm)
    · obtain ⟨f1, hb1, hi1, hd1, hs1, hs2, hsm⟩ := ping_pong_B_to_A hk f hbound hinj hdiff hB1 hB2
      exact ih (by omega : 2 ≤ k + 2) f1 hb1 hi1 hd1 (Or.inl ⟨hs1, hs2⟩) hS' (hlift f1 hsm)

lemma ext_j {ks : List ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ ks.sum)
    (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hnoj : ∀ v, (f (next v) : ℤ) - f v ≠ j) :
    ∃ f' : Vert ((2 * j + 1) :: ks) → ℕ,
      (∀ v, f' v < ((2 * j + 1) :: ks).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨2 * j + 1 - 1, by simp⟩⟩ = 0 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = ((2 * j + 1) :: ks).sum - 2 ∧
      (∀ v (d : ℤ), (f' (next v) : ℤ) - f' v = d → d ≤ (ks.sum : ℤ) → -(ks.sum : ℤ) ≤ d →
        d = j ∨ ∃ u, (f (next u) : ℤ) - f u = d) := by
  let m := ks.sum
  let c0 : ℕ → ℕ := fun t => if t = 2 * j then 0 else if t = 2 * j - 1 then m + 2 * j
    else if t % 2 = 0 then m + 2 * j - 1 - t / 2 else (t + 1) / 2
  let D : ℕ → ℤ := fun t => if t = 2 * j then (m : ℤ) + 2 * j - 1
    else if t = 2 * j - 1 then -((m : ℤ) + 2 * j)
    else if t = 2 * j - 2 then (j : ℤ)
    else if t % 2 = 1 then (m : ℤ) + 2 * j - 2 - t else -((m : ℤ) + 2 * j - 2 - t)
  have hc0 : ∀ t, t < 2 * j + 1 → (c0 t < j ∨ m + j ≤ c0 t) ∧ c0 t < 2 * j + 1 + m := by
    intro t ht
    simp only [c0]
    split_ifs <;> omega
  have hc0inj : ∀ t₁ t₂, t₁ < 2 * j + 1 → t₂ < 2 * j + 1 → c0 t₁ = c0 t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hEq
    simp only [c0] at hEq
    split_ifs at hEq <;> omega
  have hDinj : ∀ t₁ t₂, t₁ < 2 * j + 1 → t₂ < 2 * j + 1 → D t₁ = D t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hEq
    simp only [D] at hEq
    split_ifs at hEq <;> omega
  have hDbig : ∀ t, t < 2 * j + 1 → t ≠ 2 * j - 2 → (m : ℤ) + 1 ≤ D t ∨ D t ≤ -((m : ℤ) + 1) := by
    intro t ht hne
    simp only [D]
    split_ifs <;> omega
  have hDj : D (2 * j - 2) = j := by
    simp only [D]
    split_ifs <;> omega
  let f' : Vert ((2 * j + 1) :: ks) → ℕ := fun ⟨⟨i, hi⟩, t⟩ =>
    match i with
    | 0 => c0 t.1
    | i' + 1 => f ⟨⟨i', by simpa using hi⟩, t⟩ + j
  have hf'_bound : ∀ v, f' v < ((2 * j + 1) :: ks).sum := by
    intro ⟨⟨i, hi⟩, t⟩
    cases i with
    | zero =>
      have := (hc0 t.1 t.2).2
      change c0 t.1 < (2 * j + 1) + m
      omega
    | succ i' =>
      have := hbound ⟨⟨i', by simpa using hi⟩, t⟩
      change f ⟨⟨i', by simpa using hi⟩, t⟩ + j < (2 * j + 1) + m
      omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, t₁⟩ ⟨⟨i₂, hi₂⟩, t₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change c0 t₁.1 = c0 t₂.1 at hEq
        have ht : t₁ = t₂ := Fin.ext (hc0inj _ _ t₁.2 t₂.2 hEq)
        subst ht; rfl
      | succ i₂' =>
        change c0 t₁.1 = f ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩ + j at hEq
        have := hbound ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩
        have := (hc0 t₁.1 t₁.2).1
        omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩ + j = c0 t₂.1 at hEq
        have := hbound ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩
        have := (hc0 t₂.1 t₂.2).1
        omega
      | succ i₂' =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩ + j = f ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩ + j at hEq
        have hv := hinj (show f ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩ = f ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩ by omega)
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : t₁ = t₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ t : Fin (2 * j + 1),
      (f' (next ⟨⟨0, by simp⟩, t⟩) : ℤ) - f' ⟨⟨0, by simp⟩, t⟩ = D t.1 := by
    intro ⟨t, ht⟩
    change (c0 (finRotate (2 * j + 1) ⟨t, ht⟩).1 : ℤ) - (c0 t : ℤ) = D t
    rw [finRotate_val]
    by_cases h : t + 1 < 2 * j + 1
    · rw [if_pos h]
      simp only [c0, D]
      split_ifs <;> omega
    · rw [if_neg h]
      simp only [c0, D]
      split_ifs <;> omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < ((2 * j + 1) :: ks).length)
      (t : Fin (ks[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, t⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, t⟩ =
        (f (next ⟨⟨i', by simpa using hi⟩, t⟩) : ℤ) - f ⟨⟨i', by simpa using hi⟩, t⟩ := by
    intro i' hi t
    change ((f (next ⟨⟨i', by simpa using hi⟩, t⟩) + j : ℕ) : ℤ) -
      ((f ⟨⟨i', by simpa using hi⟩, t⟩ + j : ℕ) : ℤ) = _
    omega
  refine ⟨f', hf'_bound, hf'_inj, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨i₁, hi₁⟩, t₁⟩ ⟨⟨i₂, hi₂⟩, t₂⟩ hEq
    dsimp only at hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        rw [hf'_diff0 t₁, hf'_diff0 t₂] at hEq
        have ht : t₁ = t₂ := Fin.ext (hDinj _ _ t₁.2 t₂.2 hEq)
        subst ht; rfl
      | succ i₂' =>
        rw [hf'_diff0 t₁, hf'_diffS i₂' hi₂ t₂] at hEq
        have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩)
        have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, t₂⟩
        by_cases hq : t₁.1 = 2 * j - 2
        · rw [hq, hDj] at hEq
          exact absurd hEq.symm (hnoj _)
        · have := hDbig t₁.1 t₁.2 hq
          omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        rw [hf'_diffS i₁' hi₁ t₁, hf'_diff0 t₂] at hEq
        have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩)
        have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, t₁⟩
        by_cases hq : t₂.1 = 2 * j - 2
        · rw [hq, hDj] at hEq
          exact absurd hEq (hnoj _)
        · have := hDbig t₂.1 t₂.2 hq
          omega
      | succ i₂' =>
        rw [hf'_diffS i₁' hi₁ t₁, hf'_diffS i₂' hi₂ t₂] at hEq
        have hv := hdiff hEq
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : t₁ = t₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  · change c0 (2 * j + 1 - 1) = 0
    simp only [c0]
    split_ifs <;> omega
  · change c0 0 = (2 * j + 1) + m - 2
    simp only [c0]
    split_ifs <;> omega
  · intro ⟨⟨i, hi⟩, t⟩ d hEq hd1 hd2
    cases i with
    | zero =>
      rw [hf'_diff0 t] at hEq
      by_cases hq : t.1 = 2 * j - 2
      · rw [hq, hDj] at hEq
        exact Or.inl hEq.symm
      · have := hDbig t.1 t.2 hq
        change d ≤ (m : ℤ) at hd1
        change -(m : ℤ) ≤ d at hd2
        omega
    | succ i' =>
      rw [hf'_diffS i' hi t] at hEq
      exact Or.inr ⟨_, hEq⟩

/-! The next lemma attaches an arbitrary longer odd cycle while retaining any
specified small differences missing from the original labeling, except for
the one signed difference explicitly consumed by the extension. -/

private lemma attach {ks : List ℕ} (j t : ℕ) (P : ℤ → Prop)
    (hj : 1 ≤ j) (hn : j ≤ ks.sum) (free : ¬ P j)
    (small : ∀ d, P d → -(ks.sum : ℤ) ≤ d ∧ d ≤ (ks.sum : ℤ))
    (seed : ∃ f : Vert ks → ℕ, (∀ v, f v < ks.sum) ∧ Function.Injective f ∧
    (Function.Injective fun v => (f (next v) : ℤ) - f v) ∧
    ∀ v, ¬ (((f (next v) : ℤ) - f v) = j ∨ P ((f (next v) : ℤ) - f v))) :
    ∃ f : Vert ((2 * j + 1 + 2 * t) :: ks) → ℕ, (∀ v, f v < ((2 * j + 1 + 2 * t) :: ks).sum) ∧ Function.Injective f ∧
    (Function.Injective fun v => (f (next v) : ℤ) - f v) ∧
    ∀ v, ¬ P ((f (next v) : ℤ) - f v) := by
  obtain ⟨f, hb, hi, hd, hf⟩ := seed
  obtain ⟨g, gb, gi, gd, last, first, newDiff⟩ :=
    ext_j j hj hn f hb hi hd (fun v h => hf v (Or.inl h))
  apply ping_pong_avoid (k := 2*j+1) (by omega) t P g gb gi gd (Or.inr ⟨last, first⟩)
  · intro d h
    have := small d h
    simp only [List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    omega
  · intro v h
    have ⟨lo, up⟩ := small _ h
    rcases newDiff v _ rfl up lo with he | ⟨u, hu⟩
    · exact free (he ▸ h)
    · exact hf u (Or.inr (hu.symm ▸ h))

private lemma nine (t : ℕ) :
    ∃ f : Vert [9 + 2*t] → ℕ, (∀ v, f v < [9 + 2*t].sum) ∧ Function.Injective f ∧
    (Function.Injective fun v => (f (next v) : ℤ) - f v) ∧
    ∀ v, ¬ (((f (next v) : ℤ) - f v) = 2 ∨ ((f (next v) : ℤ) - f v) = 1 ∨ ((f (next v) : ℤ) - f v) = -1) := by
  let f : Vert [9] → ℕ := fun v => [8,2,5,3,7,4,0,6,1].getD v.2.val 0
  exact ping_pong_avoid (k := 9) (rest := []) (by decide) t _
    f (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Or.inl ⟨rfl,rfl⟩)
    (by intro d (hd : d = 2 ∨ d = 1 ∨ d = -1); norm_num; omega)
    (by decide +kernel)

/-- Attach two odd circuits, spending opposite signs of the unit difference. -/
private lemma finishTwo {ks : List ℕ} (hn : 2 ≤ ks.sum) (c d : ℕ)
    (pair : ∃ f : Vert ks → ℕ, (∀ v, f v < ks.sum) ∧ Function.Injective f ∧
    (Function.Injective fun v => (f (next v) : ℤ) - f v) ∧
    ∀ v, ¬ (((f (next v) : ℤ) - f v) = 1 ∨ ((f (next v) : ℤ) - f v) = -1)) :
    HasGDL ((3+2*d) :: (3+2*c) :: ks) := by
  have triple := attach (ks := ks) 1 c (fun x => x = -1)
    (by decide) (by omega) (by decide)
    (by intro x (hx : x = -1); omega) pair
  obtain ⟨f,hb,hi,hd,hf⟩ := triple
  obtain ⟨g,gb,gi,gd,rev⟩ := rev_label f hb hi hd
  have seed : ∃ f : Vert ((3+2*c) :: ks) → ℕ, (∀ v, f v < ((3+2*c) :: ks).sum) ∧ Function.Injective f ∧
    (Function.Injective fun v => (f (next v) : ℤ) - f v) ∧
    ∀ v, ¬ (((f (next v) : ℤ) - f v) = (1 : ℕ) ∨ False) := by
    refine ⟨g,gb,gi,gd,?_⟩
    intro v h
    rcases h with h | h
    · have := rev v
      apply hf v
      omega
    · exact h
  obtain ⟨q,qb,qi,qd,_⟩ := attach (ks := ((3+2*c) :: ks)) 1 d (fun _ => False)
    (by decide) (by simp; omega) (by decide) (fun _ h => h.elim) seed
  exact hasGDL_of_nat q qb qi qd

private lemma large (a b c d : ℕ) :
    HasGDL [3+2*d, 3+2*c, 5+2*b, 9+2*a] := by
  apply finishTwo (ks := [5+2*b,9+2*a]) (by simp; omega) c d
  exact attach (ks := [9+2*a]) 2 b (fun x => x = 1 ∨ x = -1)
    (by decide) (by simp; omega) (by decide)
    (by intro x (hx : x = 1 ∨ x = -1); simp; omega) (nine a)

private lemma triangleTail (t : ℕ) : HasGDL [3+2*t,3,3,3] := by
  let f : Vert [3,3,3,3] → ℕ := fun v =>
    ([[11,8,1],[4,2,10],[5,9,0],[6,7,3]].getD v.1.val []).getD v.2.val 0
  obtain ⟨g,gb,gi,gd,_⟩ :=
    ping_pong_avoid (k := 3) (rest := [3,3,3]) (by decide) t (fun _ => False)
      f (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (Or.inl ⟨rfl,rfl⟩) (fun _ h => h.elim) (fun _ h => h)
  exact hasGDL_of_nat g gb gi gd

private lemma small3355 : HasGDL [3, 3, 5, 5] :=
  hasGDL_of_nat (ks := [3, 3, 5, 5])
    (fun v => ([[3, 6, 1], [4, 13, 7], [12, 8, 14, 0, 11], [2, 15, 5, 10, 9]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small3357 : HasGDL [3, 3, 5, 7] :=
  hasGDL_of_nat (ks := [3, 3, 5, 7])
    (fun v => ([[16, 8, 14], [0, 12, 17], [4, 15, 3, 1, 11], [5, 2, 6, 13, 7, 10, 9]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small3377 : HasGDL [3, 3, 7, 7] :=
  hasGDL_of_nat (ks := [3, 3, 7, 7])
    (fun v => ([[17, 1, 3], [19, 4, 7], [14, 5, 10, 11, 9, 2, 15], [12, 8, 16, 13, 0, 18, 6]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small3555 : HasGDL [3, 5, 5, 5] :=
  hasGDL_of_nat (ks := [3, 5, 5, 5])
    (fun v => ([[17, 0, 11], [4, 3, 12, 7, 14], [1, 16, 8, 5, 13], [9, 10, 15, 2, 6]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small3557 : HasGDL [3, 5, 5, 7] :=
  hasGDL_of_nat (ks := [3, 5, 5, 7])
    (fun v => ([[3, 17, 16], [13, 9, 6, 15, 0], [1, 18, 2, 4, 7], [11, 19, 8, 14, 5, 12, 10]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small3577 : HasGDL [3, 5, 7, 7] :=
  hasGDL_of_nat (ks := [3, 5, 7, 7])
    (fun v => ([[14, 0, 4], [18, 20, 5, 6, 11], [15, 2, 19, 12, 10, 13, 3], [9, 8, 21, 16, 7, 1, 17]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small3777 : HasGDL [3, 7, 7, 7] :=
  hasGDL_of_nat (ks := [3, 7, 7, 7])
    (fun v => ([[12, 22, 9], [19, 2, 23, 5, 17, 10, 11], [7, 14, 8, 21, 13, 18, 3], [4, 15, 6, 20, 1, 0, 16]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small5555 : HasGDL [5, 5, 5, 5] :=
  hasGDL_of_nat (ks := [5, 5, 5, 5])
    (fun v => ([[10, 17, 1, 15, 0], [8, 5, 18, 16, 9], [3, 6, 12, 13, 7], [14, 4, 19, 11, 2]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small5557 : HasGDL [5, 5, 5, 7] :=
  hasGDL_of_nat (ks := [5, 5, 5, 7])
    (fun v => ([[17, 8, 3, 9, 7], [10, 21, 5, 13, 1], [15, 16, 20, 0, 2], [14, 19, 6, 18, 12, 4, 11]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small5577 : HasGDL [5, 5, 7, 7] :=
  hasGDL_of_nat (ks := [5, 5, 7, 7])
    (fun v => ([[10, 14, 12, 19, 9], [23, 3, 5, 13, 8], [6, 18, 21, 15, 7, 0, 17], [22, 1, 20, 2, 11, 16, 4]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small5777 : HasGDL [5, 7, 7, 7] :=
  hasGDL_of_nat (ks := [5, 7, 7, 7])
    (fun v => ([[11, 23, 4, 20, 2], [3, 25, 1, 5, 19, 21, 0], [16, 8, 15, 10, 9, 22, 18], [7, 12, 13, 6, 17, 14, 24]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small7777 : HasGDL [7, 7, 7, 7] :=
  hasGDL_of_nat (ks := [7, 7, 7, 7])
    (fun v => ([[18, 16, 24, 5, 15, 12, 6], [2, 13, 22, 21, 3, 10, 27], [1, 17, 0, 20, 7, 11, 25], [26, 14, 19, 8, 9, 4, 23]].getD v.1.val []).getD v.2.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 700000 in
private lemma ordered (a b c d : ℕ)
    (ha : 3 ≤ a ∧ a % 2 = 1) (hb : 3 ≤ b ∧ b % 2 = 1)
    (hc : 3 ≤ c ∧ c % 2 = 1) (hd : 3 ≤ d ∧ d % 2 = 1)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : HasGDL [a,b,c,d] := by
  by_cases hc5 : 5 ≤ c
  · by_cases hd9 : 9 ≤ d
    · obtain ⟨u, hu⟩ : ∃ u, 3 + 2*u = a := ⟨(a-3)/2, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, 3 + 2*v = b := ⟨(b-3)/2, by omega⟩
      obtain ⟨w, hw⟩ : ∃ w, 5 + 2*w = c := ⟨(c-5)/2, by omega⟩
      obtain ⟨z, hz⟩ : ∃ z, 9 + 2*z = d := ⟨(d-9)/2, by omega⟩
      rw [← hu, ← hv, ← hw, ← hz]
      exact large z w v u
    · have hA : a = 3 ∨ a = 5 ∨ a = 7 := by omega
      have hB : b = 3 ∨ b = 5 ∨ b = 7 := by omega
      have hC : c = 5 ∨ c = 7 := by omega
      have hD : d = 5 ∨ d = 7 := by omega
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        rcases hC with rfl | rfl <;> rcases hD with rfl | rfl <;>
        first | omega | assumption | exact small3355 | exact small3357 | exact small3377
              | exact small3555 | exact small3557 | exact small3577 | exact small3777
              | exact small5555 | exact small5557 | exact small5577 | exact small5777 | exact small7777
  · obtain rfl : a = 3 := by omega
    obtain rfl : b = 3 := by omega
    obtain rfl : c = 3 := by omega
    have hlen : 3 + 2 * ((d-3)/2) = d := by omega
    have g := triangleTail ((d-3)/2)
    rw [hlen] at g
    exact hasGDL_perm (List.perm_append_singleton d [3,3,3]).symm g

/-- Every disjoint union of four directed odd cycles, each of length at least
three, admits a bijective labeling with distinct signed arc differences. -/
theorem four (ks : List ℕ) (hlen : ks.length = 4)
    (hodd : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) : HasGDL ks := by
  let sorted := ks.mergeSort (· ≤ ·)
  have hp : sorted.Perm ks := List.mergeSort_perm _ _
  have hsorted : sorted.Pairwise (· ≤ ·) := (List.sortedLE_mergeSort (l := ks)).pairwise
  have hn : sorted.length = 4 := hp.length_eq.trans hlen
  have hm : ∀ k ∈ sorted, 3 ≤ k ∧ k % 2 = 1 := fun k hk => hodd k (hp.subset hk)
  apply hasGDL_perm hp
  clear_value sorted
  match sorted, hn with
  | [a,b,c,d], _ =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at hsorted
    apply ordered a b c d (hm a (by simp)) (hm b (by simp)) (hm c (by simp)) (hm d (by simp))
    all_goals grind

/-! The following bounded triples and case split are from @mht77, PR 115712. -/
private lemma big (a b c : ℕ) (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    HasGDL [2*c+1,2*b+1,2*a+1] := by
  have start := nine (a-4)
  have eqA : 9 + 2*(a-4) = 2*a+1 := by omega
  rw [eqA] at start
  obtain ⟨f,fb,fi,fd,avoid⟩ := start
  have h := finishTwo (ks := [2*a+1]) (by simp; omega) (b-1) (c-1)
    ⟨f,fb,fi,fd, fun v hv => avoid v (Or.inr hv)⟩
  rwa [show 3+2*(b-1) = 2*b+1 by omega, show 3+2*(c-1) = 2*c+1 by omega] at h

private lemma w333 : HasGDL [3, 3, 3] :=
  hasGDL_of_nat (ks := [3, 3, 3])
    (fun v => ([[7, 2, 0], [6, 3, 4], [8, 1, 5]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma w335 : HasGDL [3, 3, 5] :=
  hasGDL_of_nat (ks := [3, 3, 5])
    (fun v => ([[8, 5, 7], [1, 4, 9], [6, 0, 10, 3, 2]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma w337 : HasGDL [3, 3, 7] :=
  hasGDL_of_nat (ks := [3, 3, 7])
    (fun v => ([[1, 9, 0], [10, 2, 12], [6, 5, 11, 7, 4, 8, 3]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma w355 : HasGDL [3, 5, 5] :=
  hasGDL_of_nat (ks := [3, 5, 5])
    (fun v => ([[1, 9, 0], [10, 2, 6, 3, 8], [5, 12, 11, 4, 7]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma w357 : HasGDL [3, 5, 7] :=
  hasGDL_of_nat (ks := [3, 5, 7])
    (fun v => ([[1, 3, 13], [12, 6, 2, 11, 0], [8, 7, 4, 9, 10, 14, 5]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma w377 : HasGDL [3, 7, 7] :=
  hasGDL_of_nat (ks := [3, 7, 7])
    (fun v => ([[2, 7, 16], [10, 0, 6, 1, 13, 9, 8],
      [12, 15, 3, 4, 14, 11, 5]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma w555 : HasGDL [5, 5, 5] :=
  hasGDL_of_nat (ks := [5, 5, 5])
    (fun v => ([[1, 3, 13, 12, 6], [2, 11, 0, 8, 9], [4, 7, 5, 10, 14]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma w557 : HasGDL [5, 5, 7] :=
  hasGDL_of_nat (ks := [5, 5, 7])
    (fun v => ([[2, 7, 16, 10, 0], [6, 1, 13, 9, 8],
      [12, 15, 3, 11, 4, 14, 5]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma w577 : HasGDL [5, 7, 7] :=
  hasGDL_of_nat (ks := [5, 7, 7])
    (fun v => ([[9, 12, 10, 7, 13], [5, 16, 8, 18, 2, 14, 3],
      [15, 0, 4, 17, 11, 1, 6]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma w777 : HasGDL [7, 7, 7] :=
  hasGDL_of_nat (ks := [7, 7, 7])
    (fun v => ([[10, 1, 13, 2, 15, 3, 9], [12, 17, 14, 6, 8, 4, 18],
      [20, 0, 7, 16, 11, 19, 5]].getD v.1.1 []).getD v.2.1 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma triple (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    HasGDL [2 * a + 1, 2 * b + 1, 2 * c + 1] := by
  by_cases hc4 : 4 ≤ c
  · exact big c b a hc4 hb ha
  by_cases ha4 : 4 ≤ a
  · exact hasGDL_perm (((List.Perm.swap (2 * b + 1) (2 * c + 1) [2 * a + 1]).trans
      ((List.Perm.swap (2 * a + 1) (2 * c + 1) []).cons (2 * b + 1))).trans
      (List.Perm.swap (2 * a + 1) (2 * b + 1) [2 * c + 1])) (big a b c ha4 hb hc)
  by_cases hb4 : 4 ≤ b
  · exact hasGDL_perm ((List.Perm.swap (2 * b + 1) (2 * c + 1) []).cons (2 * a + 1))
      (big b c a hb4 hc ha)
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | exact hasGDL_perm (by decide) w333
    | exact hasGDL_perm (by decide) w335
    | exact hasGDL_perm (by decide) w337
    | exact hasGDL_perm (by decide) w355
    | exact hasGDL_perm (by decide) w357
    | exact hasGDL_perm (by decide) w377
    | exact hasGDL_perm (by decide) w555
    | exact hasGDL_perm (by decide) w557
    | exact hasGDL_perm (by decide) w577
    | exact hasGDL_perm (by decide) w777

private lemma three (ks : List ℕ) (hlen : ks.length = 3) (hodd : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) : HasGDL ks := by
  match ks, hlen with
  | [p, q, r], _ =>
    have hp := hodd p (by simp)
    have hq := hodd q (by simp)
    have hr := hodd r (by simp)
    obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, q = 2 * b + 1 := ⟨q / 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, r = 2 * c + 1 := ⟨r / 2, by omega⟩
    exact triple a b c (by omega) (by omega) (by omega)

end

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1.H1 := by
  intro ht hl ks hlen hodd
  by_cases h3 : ks.length = 3
  · exact three ks h3 hodd
  by_cases h4 : ks.length = 4
  · exact four ks h4 hodd
  have h5 : 5 ≤ ks.length := by omega
  by_cases htri : 3 ∈ ks
  · exact ht ks h5 htri hodd
  · apply hl ks h5
    intro k hk
    have ho := hodd k hk
    have hne : k ≠ 3 := fun e => htri (e ▸ hk)
    exact ⟨by omega, ho.2⟩

end OMA.R_arxiv_1908_11300_R1_H1_R3
