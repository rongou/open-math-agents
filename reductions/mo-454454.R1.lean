import OMAStatements.S_mo_454454
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
Credit: @bigdegenenergy

If at most two points are left unspecified, tuple transitivity makes the
specified generators a vertex cover of the transposition Cayley graph.
Such a cover either contains an edge, giving a two-factor expression for
any permutation, or is one of the two parity classes. Only the case of
three or more unspecified points is left as an open hypothesis.
-/

namespace OMA.R_mo_454454_R1

open OMA.S_mo_454454

/-- At most two uncontrolled points: a bound of two positive factors. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (S : Set (Perm n)), 3 < m → m ≤ n → n ≤ m + 2 →
    TupleTransitive m S →
    ∀ σ ∈ Subgroup.closure S,
      ∃ w : List (Perm n), (∀ π ∈ w, π ∈ S) ∧ w.prod = σ ∧ w.length ≤ 2

/-- The complementary range, with a uniform bound and no inverse moves. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n m : ℕ) (S : Set (Perm n)), 3 < m → m + 2 < n →
      TupleTransitive m S →
      ∀ σ ∈ Subgroup.closure S,
        ∃ w : List (Perm n),
          (∀ π ∈ w, π ∈ S) ∧ w.prod = σ ∧ w.length * m ≤ C * n

lemma eq_one_or_swap {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (d : Perm n)
    (hfix : ∀ z, z ≠ x → z ≠ y → d z = z) : d = 1 ∨ d = Equiv.swap x y := by
  have hpair (z : Fin n) (hz : z = x ∨ z = y) : d z = x ∨ d z = y := by
    by_contra h
    have hx' : d z ≠ x := fun e => h (Or.inl e)
    have hy' : d z ≠ y := fun e => h (Or.inr e)
    have he : d z = z := d.injective (hfix (d z) hx' hy')
    exact hz.elim (fun hzx => hx' (he.trans hzx)) (fun hzy => hy' (he.trans hzy))
  have hx := hpair x (Or.inl rfl)
  have hy := hpair y (Or.inr rfl)
  rcases hx with hx | hx
  · have hy' : d y = y := hy.resolve_left (fun h => hxy (d.injective (hx.trans h.symm)))
    left
    apply Equiv.ext
    intro z
    by_cases hzx : z = x
    · subst z; exact hx
    by_cases hzy : z = y
    · subst z; exact hy'
    exact hfix z hzx hzy
  · have hy' : d y = x := hy.resolve_right (fun h => hxy (d.injective (hx.trans h.symm)))
    right
    apply Equiv.ext
    intro z
    by_cases hzx : z = x
    · subst z; simpa using hx
    by_cases hzy : z = y
    · subst z; simpa using hy'
    simpa [Equiv.swap_apply_of_ne_of_ne hzx hzy] using hfix z hzx hzy

private lemma covers_swaps {n m : ℕ} {S : Set (Perm n)} (hmn : m ≤ n)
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
  rcases eq_one_or_swap hxy (p⁻¹ * q) hfix with h | h
  · left
    have e : q = p := by simpa [mul_assoc] using congrArg (fun r => p * r) h
    rwa [← e]
  · right
    have e : q = p * Equiv.swap x y := by
      simpa [mul_assoc] using congrArg (fun r => p * r) h
    rwa [← e]

private lemma two_letter_word {n : ℕ} {S : Set (Perm n)} {a b σ : Perm n}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a * b = σ) :
    ∃ w : List (Perm n), (∀ π ∈ w, π ∈ S) ∧ w.prod = σ ∧ w.length ≤ 2 := by
  refine ⟨[a, b], ?_, by simpa using hab, by simp⟩
  intro π hπ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact ha
  · exact hb

private lemma cover_word_bound {n : ℕ} {S : Set (Perm n)} (hne : S.Nonempty)
    (hcover : ∀ (p : Perm n) (x y : Fin n), x ≠ y → p ∈ S ∨ p * Equiv.swap x y ∈ S)
    (σ : Perm n) (hσ : σ ∈ Subgroup.closure S) :
    ∃ w : List (Perm n), (∀ π ∈ w, π ∈ S) ∧ w.prod = σ ∧ w.length ≤ 2 := by
  classical
  by_cases hedge : ∃ (a : Perm n) (x y : Fin n),
      x ≠ y ∧ a ∈ S ∧ a * Equiv.swap x y ∈ S
  · -- Translating the two endpoints into candidate second factors gives another edge.
    obtain ⟨a, x, y, hxy, ha, hat⟩ := hedge
    let b := a⁻¹ * σ
    rcases hcover b (b⁻¹ x) (b⁻¹ y) ((b⁻¹).injective.ne hxy) with hb | hb
    · exact two_letter_word ha hb (by simp [b, ← mul_assoc])
    · rw [← Equiv.swap_mul_eq_mul_swap] at hb
      exact two_letter_word hat hb (by simp [b, mul_assoc])
  · -- Every swap changes membership. Induction on swaps gives the multiplication
    -- rule for the two classes without needing to choose one as the even class.
    have hflip (p : Perm n) (x y : Fin n) (hxy : x ≠ y) :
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
    have honecase (hone : (1 : Perm n) ∈ S) : σ ∈ S := by
      let T : Subgroup (Perm n) :=
        { carrier := S
          one_mem' := hone
          mul_mem' := by
            intro a b ha hb
            exact (hmul a b).2 (by tauto)
          inv_mem' := by
            intro a ha
            have h := (hmul a a⁻¹).1 (by simpa using hone)
            exact (h.mp ha).mpr hone }
      have hle : Subgroup.closure S ≤ T := (Subgroup.closure_le T).2 (fun _ h => h)
      exact hle hσ
    by_cases hs : σ ∈ S
    · exact ⟨[σ], by simpa using hs, by simp, by simp⟩
    · have hone : (1 : Perm n) ∉ S := fun h => hs (honecase h)
      obtain ⟨a, ha⟩ := hne
      have h := hmul a (a⁻¹ * σ)
      rw [← mul_assoc, mul_inv_cancel, one_mul] at h
      have hb : a⁻¹ * σ ∈ S := by tauto
      exact two_letter_word ha hb (by simp [← mul_assoc])

/-- The near-full-tuple case is unconditional. -/
lemma near_full_tuple_bound : H1 := by
  intro n m S _hm hmn hnm hT σ hσ
  let u : Fin m ↪ Fin n := Fin.castLEEmb hmn
  obtain ⟨a, ha, _⟩ := hT u u
  exact cover_word_bound ⟨a, ha⟩ (covers_swaps hmn hnm hT) σ hσ

theorem main : H1 → H2 → type_of% @OMA.S_mo_454454.main := by
  intro hnear hfar
  obtain ⟨C, _, hC⟩ := hfar
  refine ⟨max 2 C, lt_of_lt_of_le (by decide) (le_max_left 2 C), ?_⟩
  intro n m S hm hmn hT σ hσ
  by_cases hnm : n ≤ m + 2
  · obtain ⟨w, hw, hp, hl⟩ := hnear n m S hm hmn hnm hT σ hσ
    exact ⟨w, hw, hp, le_trans (Nat.mul_le_mul hl hmn)
      (Nat.mul_le_mul_right n (le_max_left 2 C))⟩
  · obtain ⟨w, hw, hp, hl⟩ := hC n m S hm (Nat.lt_of_not_ge hnm) hT σ hσ
    exact ⟨w, hw, hp, le_trans hl (Nat.mul_le_mul_right n (le_max_right 2 C))⟩

end OMA.R_mo_454454_R1
