import OMAStatements.S_mo_176061

open OMA.S_mo_176061

namespace OMA.P_mo_176061

open Finset Relation

lemma mem_inv {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) :
    (a, b) ∈ inversions p ↔ a < b ∧ p.symm b < p.symm a := by
  simp [inversions]

lemma swap_lt {n : ℕ} (k k1 u v : Fin n) (hk : k1.val = k.val + 1) :
    Equiv.swap k k1 u < Equiv.swap k k1 v ↔
      (u < v ∧ ¬(u = k ∧ v = k1)) ∨ (u = k1 ∧ v = k) := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff]
  split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> omega

lemma inv_step {n : ℕ} (p : Equiv.Perm (Fin n)) (k k1 : Fin n) (hk : k1.val = k.val + 1)
    (hlt : p k < p k1) (x : Fin n × Fin n) :
    x ∈ inversions ((Equiv.swap k k1).trans p) ↔ x = (p k, p k1) ∨ x ∈ inversions p := by
  obtain ⟨a, b⟩ := x
  rw [mem_inv, mem_inv, Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_swap,
    swap_lt _ _ _ _ hk]
  constructor
  · rintro ⟨hab, (⟨h1, _⟩ | ⟨h1, h2⟩)⟩
    · exact Or.inr ⟨hab, h1⟩
    · left
      rw [Equiv.symm_apply_eq] at h1 h2
      rw [h1, h2]
  · rintro (h | ⟨hab, h⟩)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hlt, Or.inr ?_⟩
      simp
    · refine ⟨hab, Or.inl ⟨h, ?_⟩⟩
      rintro ⟨h1, h2⟩
      rw [Equiv.symm_apply_eq] at h1 h2
      rw [h1, h2] at hab
      exact absurd hlt (not_lt.mpr hab.le)

lemma inv_inj {n : ℕ} {p q : Equiv.Perm (Fin n)} (h : inversions p = inversions q) : p = q := by
  have key : ∀ a b : Fin n, p.symm a < p.symm b ↔ q.symm a < q.symm b := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hab
    · have hh : (a, b) ∈ inversions p ↔ (a, b) ∈ inversions q := by rw [h]
      rw [mem_inv, mem_inv] at hh
      have hp : p.symm a ≠ p.symm b := p.symm.injective.ne hab.ne
      have hq : q.symm a ≠ q.symm b := q.symm.injective.ne hab.ne
      constructor
      · intro h1
        by_contra h2
        have h3 : q.symm b < q.symm a := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hq)
        exact absurd (hh.mpr ⟨hab, h3⟩).2 (not_lt.mpr h1.le)
      · intro h1
        by_contra h2
        have h3 : p.symm b < p.symm a := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hp)
        exact absurd (hh.mp ⟨hab, h3⟩).2 (not_lt.mpr h1.le)
    · simp
    · have hh : (b, a) ∈ inversions p ↔ (b, a) ∈ inversions q := by rw [h]
      rw [mem_inv, mem_inv] at hh
      constructor
      · intro h1; exact (hh.mp ⟨hab, h1⟩).2
      · intro h1; exact (hh.mpr ⟨hab, h1⟩).2
  let φ : Fin n ≃o Fin n :=
    { toEquiv := p.trans q.symm
      map_rel_iff' := by
        intro x y
        simp only [Equiv.trans_apply]
        rw [← not_lt, ← not_lt, ← key]
        simp }
  have hφ : φ = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  ext x
  have hx : φ x = x := by rw [hφ]; rfl
  have hx' : q.symm (p x) = x := hx
  rw [Equiv.symm_apply_eq] at hx'
  rw [hx']

lemma step_ssubset {n : ℕ} (p : Equiv.Perm (Fin n)) (k k1 : Fin n) (hk : k1.val = k.val + 1)
    (hlt : p k < p k1) : inversions p ⊂ inversions ((Equiv.swap k k1).trans p) := by
  have hsub : inversions p ⊆ inversions ((Equiv.swap k k1).trans p) := by
    intro x hx
    exact (inv_step p k k1 hk hlt x).mpr (Or.inr hx)
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨(p k, p k1), (inv_step p k k1 hk hlt _).mpr (Or.inl rfl), ?_⟩
  rw [mem_inv]
  rintro ⟨_, h⟩
  simp only [Equiv.symm_apply_apply, Fin.lt_iff_val_lt_val] at h
  omega

lemma exists_adj {n : ℕ} {p q : Equiv.Perm (Fin n)} (hsub : inversions p ⊆ inversions q)
    (a b : Fin n) (hp : p.symm a < p.symm b) (hq : q.symm b < q.symm a) :
    ∃ k k1 : Fin n, k1.val = k.val + 1 ∧ p k < p k1 ∧ q.symm (p k1) < q.symm (p k) := by
  by_contra hcon
  push_neg at hcon
  have step : ∀ k k1 : Fin n, k1.val = k.val + 1 → q.symm (p k) < q.symm (p k1) := by
    intro k k1 hk
    have hne : p k ≠ p k1 := p.injective.ne (by intro h; subst h; omega)
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact lt_of_le_of_ne (hcon k k1 hk hl) (q.symm.injective.ne hne)
    · have hm : (p k1, p k) ∈ inversions p := by
        rw [mem_inv]
        refine ⟨hl, ?_⟩
        simp only [Equiv.symm_apply_apply, Fin.lt_iff_val_lt_val]
        omega
      have := (mem_inv _ _ _).mp (hsub hm)
      exact this.2
  have chain : ∀ d : ℕ, ∀ x y : Fin n, y.val = x.val + d + 1 → q.symm (p x) < q.symm (p y) := by
    intro d
    induction d with
    | zero => intro x y h; exact step x y (by omega)
    | succ d ih =>
      intro x y h
      have hz : x.val + d + 1 < n := by have := y.isLt; omega
      exact lt_trans (ih x ⟨x.val + d + 1, hz⟩ rfl) (step _ y (by simp only; omega))
  have hp' : (p.symm b).val = (p.symm a).val + ((p.symm b).val - (p.symm a).val - 1) + 1 := by
    rw [Fin.lt_iff_val_lt_val] at hp
    omega
  have := chain _ _ _ hp'
  simp only [Equiv.apply_symm_apply] at this
  exact absurd hq (not_lt.mpr this.le)

theorem forward {n : ℕ} {p q : Equiv.Perm (Fin n)} (h : TransGen descends p q) :
    inversions p ⊂ inversions q := by
  induction h with
  | single h =>
    obtain ⟨i, j, hij, hlt, rfl⟩ := h
    exact step_ssubset _ i j hij hlt
  | tail _ h ih =>
    obtain ⟨i, j, hij, hlt, rfl⟩ := h
    exact ih.trans (step_ssubset _ i j hij hlt)

theorem backward {n : ℕ} : ∀ m : ℕ, ∀ p q : Equiv.Perm (Fin n),
    (inversions q).card ≤ m + (inversions p).card →
    inversions p ⊂ inversions q → TransGen descends p q := by
  intro m
  induction m with
  | zero =>
    intro p q hc hss
    have := Finset.card_lt_card hss
    omega
  | succ m ih =>
    intro p q hc hss
    obtain ⟨⟨a, b⟩, hxq, hxp⟩ := Finset.exists_of_ssubset hss
    rw [mem_inv] at hxq hxp
    have hne : p.symm a ≠ p.symm b := p.symm.injective.ne hxq.1.ne
    have hp : p.symm a < p.symm b := by
      by_contra h2
      exact hxp ⟨hxq.1, lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hne)⟩
    obtain ⟨k, k1, hk, hlt, hq⟩ := exists_adj hss.subset a b hp hxq.2
    have hd : descends p ((Equiv.swap k k1).trans p) := ⟨k, k1, hk, hlt, rfl⟩
    have hss1 := step_ssubset p k k1 hk hlt
    have hsub2 : inversions ((Equiv.swap k k1).trans p) ⊆ inversions q := by
      intro x hx
      rcases (inv_step p k k1 hk hlt x).mp hx with rfl | h
      · rw [mem_inv]; exact ⟨hlt, hq⟩
      · exact hss.subset h
    by_cases heq : inversions ((Equiv.swap k k1).trans p) = inversions q
    · have := inv_inj heq
      rw [← this]
      exact TransGen.single hd
    · have hss2 : inversions ((Equiv.swap k k1).trans p) ⊂ inversions q :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, heq⟩
      have := Finset.card_lt_card hss1
      exact TransGen.head hd (ih _ q (by omega) hss2)

end OMA.P_mo_176061

open OMA.P_mo_176061
theorem OMA.solution : type_of% @OMA.S_mo_176061.main := by
  intro n
  have h1 : ∀ p q : Equiv.Perm (Fin n), Relation.TransGen descends p q ↔
      inversions p ⊂ inversions q :=
    fun p q => ⟨forward, fun h => backward _ p q (Nat.le_add_right _ _) h⟩
  refine ⟨h1, ?_⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => Relation.TransGen descends pq.1 pq.2)
      (q := fun pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => inversions pq.1 ⊂ inversions pq.2)
      (fun pq => h1 pq.1 pq.2)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl
