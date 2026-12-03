import OMAStatements.S_mo_334650

/-! # Shifted-prime generation and replacement with distinct primes -/

namespace OMA.R_mo_334650_R1

-- Generate positive rationals using shifted odd primes, with repeated factors allowed.
def H1 : Prop :=
  ∀ x : ℚ, 0 < x → ∃ L R : List ℕ,
    (∀ p ∈ L ++ R, p.Prime ∧ p ≠ 2) ∧
    (L.map (fun p : ℕ => (p : ℚ) - 1)).prod = x * (R.map (fun p : ℕ => (p : ℚ) - 1)).prod

-- Replace any one generator by a signed product of distinct shifted primes.
-- The forbidden set lets different generators be replaced without reusing primes.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ F : Finset ℕ, ∃ P Q : Finset ℕ,
    Disjoint P Q ∧ Disjoint (P ∪ Q) F ∧ (∀ q ∈ P ∪ Q, q.Prime ∧ q ≠ 2) ∧
    (∏ q ∈ P, ((q : ℚ) - 1)) = ((p : ℚ) - 1) * ∏ q ∈ Q, ((q : ℚ) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_334650.main := by
  intro generate replace x hx
  let shift := fun p : ℕ => (p : ℚ) - 1
  let represents := fun (y : ℚ) (F : Finset ℕ) => ∃ P Q : Finset ℕ,
    Disjoint P Q ∧ Disjoint (P ∪ Q) F ∧ (∀ p ∈ P ∪ Q, p.Prime ∧ p ≠ 2) ∧
    (∏ p ∈ P, shift p) = y * ∏ p ∈ Q, shift p
  have mulRep (u v : ℚ) (hu : ∀ F, represents u F) (hv : ∀ F, represents v F) :
      ∀ F, represents (u * v) F := by
    intro F
    obtain ⟨P, Q, hpq, hd, hp, he⟩ := hu F
    obtain ⟨S, T, hst, hdf, hs, hf⟩ := hv (F ∪ (P ∪ Q))
    obtain ⟨hP, hQ⟩ := Finset.disjoint_union_left.mp hd
    obtain ⟨hF, hPQ⟩ := Finset.disjoint_union_right.mp hdf
    obtain ⟨hsf, htf⟩ := Finset.disjoint_union_left.mp hF
    obtain ⟨hsPQ, htPQ⟩ := Finset.disjoint_union_left.mp hPQ
    obtain ⟨hsp, hsq⟩ := Finset.disjoint_union_right.mp hsPQ
    obtain ⟨htp, htq⟩ := Finset.disjoint_union_right.mp htPQ
    refine ⟨P ∪ S, Q ∪ T, ?_, ?_, ?_, ?_⟩
    · simp [Finset.disjoint_union_left, Finset.disjoint_union_right, hpq, htp.symm, hsq, hst]
    · simp [Finset.disjoint_union_left, hP, hQ, hsf, htf]
    · intro p hp'
      simp only [Finset.mem_union] at hp'
      rcases hp' with (h | h) | (h | h)
      · exact hp p (Finset.mem_union_left _ h)
      · exact hs p (Finset.mem_union_left _ h)
      · exact hp p (Finset.mem_union_right _ h)
      · exact hs p (Finset.mem_union_right _ h)
    · rw [Finset.prod_union hsp.symm, Finset.prod_union htq.symm, he, hf]
      ring
  have invRep (y : ℚ) (hy : y ≠ 0) (h : ∀ F, represents y F) :
      ∀ F, represents y⁻¹ F := by
    intro F
    obtain ⟨P, Q, hd, hf, hp, he⟩ := h F
    refine ⟨Q, P, hd.symm, by simpa only [Finset.union_comm] using hf,
      by simpa only [Finset.union_comm] using hp, ?_⟩
    rw [he, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]
  have listRep (L : List ℕ) (h : ∀ p ∈ L, p.Prime ∧ p ≠ 2) :
      ∀ F, represents (L.map shift).prod F := by
    induction L with
    | nil =>
        intro F
        exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩
    | cons p L ih =>
        obtain ⟨hp, hp2⟩ := h p List.mem_cons_self
        exact mulRep _ _ (replace p hp hp2)
          (ih fun q hq => h q (List.mem_cons_of_mem p hq))
  obtain ⟨L, R, h, he⟩ := generate x hx
  have hleft := listRep L (fun p hp => h p (List.mem_append_left R hp))
  have hright := listRep R (fun p hp => h p (List.mem_append_right L hp))
  have hrpos : 0 < (R.map shift).prod := List.prod_pos fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hprime := (h p (List.mem_append_right L hp)).1
    dsimp [shift]
    have ht : 1 < (p : ℚ) := by exact_mod_cast hprime.one_lt
    linarith
  have hratio : (L.map shift).prod * ((R.map shift).prod)⁻¹ = x := by
    rw [show (L.map shift).prod = x * (R.map shift).prod from he,
      mul_assoc, mul_inv_cancel₀ hrpos.ne', mul_one]
  obtain ⟨P, Q, hd, _, hp, heq⟩ :=
    mulRep _ _ hleft (invRep _ hrpos.ne' hright) ∅
  rw [hratio] at heq
  exact ⟨P, Q, hd, hp, heq⟩

end OMA.R_mo_334650_R1
