import OMAReductions.R_mo_454454_R1
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
Credit: @bigdegenenergy

Prescribing all but two points forces the generators to meet every edge
of the transposition graph. If both ends of some edge are generators,
any permutation is a two-factor product. Otherwise membership flips at
every transposition, so its multiplication rule follows by induction.
-/

open OMA.S_mo_454454

private lemma fixing_except_pair {n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    (d : Perm n) (h : ∀ z, z ≠ x → z ≠ y → d z = z) :
    d = 1 ∨ d = Equiv.swap x y := by
  have maps_pair (z : Fin n) (hz : z = x ∨ z = y) : d z = x ∨ d z = y := by
    by_contra hn
    have hx : d z ≠ x := fun e => hn (Or.inl e)
    have hy : d z ≠ y := fun e => hn (Or.inr e)
    have e : d z = z := d.injective (h (d z) hx hy)
    exact hz.elim (fun ez => hx (e.trans ez)) (fun ez => hy (e.trans ez))
  rcases maps_pair x (Or.inl rfl) with hx | hx
  · have hy : d y = y := (maps_pair y (Or.inr rfl)).resolve_left
      (fun e => hxy (d.injective (hx.trans e.symm)))
    left
    apply Equiv.ext
    intro z
    by_cases hz : z = x
    · subst z; exact hx
    by_cases hz' : z = y
    · subst z; exact hy
    exact h z hz hz'
  · have hy : d y = x := (maps_pair y (Or.inr rfl)).resolve_right
      (fun e => hxy (d.injective (hx.trans e.symm)))
    right
    apply Equiv.ext
    intro z
    by_cases hz : z = x
    · subst z; simpa using hx
    by_cases hz' : z = y
    · subst z; simpa using hy
    rw [Equiv.swap_apply_of_ne_of_ne hz hz']
    exact h z hz hz'

private lemma tuple_meets_edge {n m : ℕ} {S : Set (Perm n)} (hmn : m ≤ n)
    (hnm : n ≤ m + 2) (hT : TupleTransitive m S) (p : Perm n)
    (x y : Fin n) (hxy : x ≠ y) : p ∈ S ∨ p * Equiv.swap x y ∈ S := by
  classical
  let A : Finset (Fin n) := ({x, y} : Finset (Fin n))ᶜ
  have hA : A.card ≤ m := by
    dsimp [A]
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hxy]
    omega
  obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq hA (by simpa using hmn)
  obtain ⟨u, hu⟩ := Function.Embedding.exists_of_card_eq_finset
    (α := Fin m) (by simpa using hB.symm)
  obtain ⟨q, hq, he⟩ := hT u (u.trans p.toEmbedding)
  have hfix (z : Fin n) (hzx : z ≠ x) (hzy : z ≠ y) : (p⁻¹ * q) z = z := by
    have hzA : z ∈ A := by simp [A, hzx, hzy]
    have hzB := hAB hzA
    rw [← hu] at hzB
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hzB
    subst z
    change p.symm (q (u i)) = u i
    rw [he i]
    exact p.symm_apply_apply (u i)
  rcases fixing_except_pair hxy (p⁻¹ * q) hfix with h | h
  · left
    have e : q = p := by simpa [mul_assoc] using congrArg (fun r => p * r) h
    rwa [← e]
  · right
    have e : q = p * Equiv.swap x y := by
      simpa [mul_assoc] using congrArg (fun r => p * r) h
    rwa [← e]

private lemma word_of_pair {n : ℕ} {S : Set (Perm n)} {a b σ : Perm n}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a * b = σ) :
    ∃ w : List (Perm n), (∀ π ∈ w, π ∈ S) ∧ w.prod = σ ∧ w.length ≤ 2 := by
  refine ⟨[a, b], ?_, by simpa using hab, by simp⟩
  intro π hπ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact ha
  · exact hb

private lemma edge_cover_bound {n : ℕ} {S : Set (Perm n)} (hne : S.Nonempty)
    (hcover : ∀ (p : Perm n) (x y : Fin n), x ≠ y → p ∈ S ∨ p * Equiv.swap x y ∈ S)
    (σ : Perm n) (hσ : σ ∈ Subgroup.closure S) :
    ∃ w : List (Perm n), (∀ π ∈ w, π ∈ S) ∧ w.prod = σ ∧ w.length ≤ 2 := by
  classical
  by_cases hedge : ∃ (a : Perm n) (x y : Fin n),
      x ≠ y ∧ a ∈ S ∧ a * Equiv.swap x y ∈ S
  · obtain ⟨a, x, y, hxy, ha, hat⟩ := hedge
    let b := a⁻¹ * σ
    rcases hcover b (b⁻¹ x) (b⁻¹ y) ((b⁻¹).injective.ne hxy) with hb | hb
    · exact word_of_pair ha hb (by simp [b, ← mul_assoc])
    · rw [← Equiv.swap_mul_eq_mul_swap] at hb
      exact word_of_pair hat hb (by simp [b, mul_assoc])
  · have hflip (p : Perm n) (x y : Fin n) (hxy : x ≠ y) :
        p * Equiv.swap x y ∈ S ↔ p ∉ S := by
      constructor
      · exact fun h hp => hedge ⟨p, x, y, hxy, hp, h⟩
      · exact fun hp => (hcover p x y hxy).resolve_left hp
    have hmul (p q : Perm n) : p * q ∈ S ↔ (p ∈ S ↔ (q ∈ S ↔ (1 : Perm n) ∈ S)) := by
      induction q using Equiv.Perm.swap_induction_on' with
      | one => simp
      | mul_swap q x y hxy ih =>
        rw [← mul_assoc, hflip _ _ _ hxy, hflip q _ _ hxy, ih]
        tauto
    by_cases hs : σ ∈ S
    · exact ⟨[σ], by simpa using hs, by simp, by simp⟩
    have hone : (1 : Perm n) ∉ S := by
      intro h1
      let T : Subgroup (Perm n) :=
        { carrier := S
          one_mem' := h1
          mul_mem' := by
            intro a b ha hb
            exact (hmul a b).2 (by tauto)
          inv_mem' := by
            intro a ha
            have h := (hmul a a⁻¹).1 (by simpa using h1)
            exact (h.mp ha).mpr h1 }
      have hle : Subgroup.closure S ≤ T := (Subgroup.closure_le T).2 (fun _ h => h)
      exact hs (hle hσ)
    obtain ⟨a, ha⟩ := hne
    have h := hmul a (a⁻¹ * σ)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h
    have hb : a⁻¹ * σ ∈ S := by tauto
    exact word_of_pair ha hb (by simp [← mul_assoc])

theorem OMA.solution : OMA.R_mo_454454_R1.H1 := by
  intro n m S _ hmn hnm hT σ hσ
  let u : Fin m ↪ Fin n := Fin.castLEEmb hmn
  obtain ⟨a, ha, _⟩ := hT u u
  exact edge_cover_bound ⟨a, ha⟩ (tuple_meets_edge hmn hnm hT) σ hσ
