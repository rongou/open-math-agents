import OMAStatements.S_mo_295408

-- Credit: @Aranduil
namespace OMA.R_mo_295408_R2

open OMA.S_mo_295408

/-- Two-label block partitions are Ferrers diagrams inside the k by b
rectangle, of area equal to the multiplicity of the first label. -/
def H1 : Prop := ∀ (k b u v : ℕ) (xs : List ℕ), 0 < k → 0 < b →
    u ≠ v → (∀ a ∈ xs, a = u ∨ a = v) → xs.length = k*b →
    countPartitions xs k b = Nat.card {D : Finset (Fin k × Fin b) //
      D.card = xs.count u ∧ IsLowerSet (D : Set (Fin k × Fin b))}

/-- The outstanding cases have more than two ordinary labels after any single marked entry is removed. -/
def H2 : Prop := ∀ (n m : ℕ) (xs : List ℕ), 0 < n → n < m → xs.length = n*m →
    (¬ ∃ u v : ℕ, u ≠ v ∧ ∀ a ∈ xs, a = u ∨ a = v) →
    (¬ ∃ u v w : ℕ, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ xs.count w = 1 ∧
      ∀ a ∈ xs, a = u ∨ a = v ∨ a = w) →
    countPartitions xs n m ≤ countPartitions xs m n

/-- A third label occurring exactly once marks a cell in a rectangular Ferrers diagram. -/
def H3 : Prop := ∀ (k b u v w : ℕ) (xs : List ℕ), u ≠ v → u ≠ w → v ≠ w →
  (∀ a ∈ xs, a = u ∨ a = v ∨ a = w) → xs.count w = 1 →
  countPartitions xs k b = countPartitions xs b k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_295408.main := by
  classical
  intro binary many marked n m xs hn hnm hl
  by_cases two : ∃ u v : ℕ, u ≠ v ∧ ∀ a ∈ xs, a = u ∨ a = v
  · obtain ⟨u,v,huv,hs⟩ := two
    have hm : 0 < m := hn.trans hnm
    rw [binary n m u v xs hn hm huv hs hl, binary m n u v xs hm hn huv hs (by simpa [Nat.mul_comm] using hl)]
    apply Nat.le_of_eq
    apply Nat.card_congr
    let flip {k b : ℕ} (D : Finset (Fin k × Fin b)) :=
      D.map (Equiv.prodComm (Fin k) (Fin b)).toEmbedding
    have lower {k b : ℕ} {D : Finset (Fin k × Fin b)} (h : IsLowerSet (D : Set (Fin k × Fin b))) :
        IsLowerSet ((flip D : Finset (Fin b × Fin k)) : Set (Fin b × Fin k)) := by
      rintro ⟨yi,yj⟩ ⟨xi,xj⟩ hxy hy
      have hy' : (yj,yi) ∈ D := by simpa [flip] using hy
      have hx' : (xj,xi) ∈ D := h (show (xj,xi) ≤ (yj,yi) from ⟨hxy.2, hxy.1⟩) hy'
      simpa [flip] using hx'
    have inv {k b : ℕ} (D : Finset (Fin k × Fin b)) : flip (flip D) = D := by
      ext z
      simp [flip]
    exact
      { toFun := fun D => ⟨flip D.val, by simpa [flip] using D.property.1, lower D.property.2⟩
        invFun := fun D => ⟨flip D.val, by simpa [flip] using D.property.1, lower D.property.2⟩
        left_inv := fun D => Subtype.ext (inv D.val)
        right_inv := fun D => Subtype.ext (inv D.val) }
  · by_cases single : ∃ u v w : ℕ, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ xs.count w = 1 ∧
          ∀ a ∈ xs, a = u ∨ a = v ∨ a = w
    · obtain ⟨u,v,w,huv,huw,hvw,hw,hs⟩ := single
      exact (marked n m u v w xs huv huw hvw hs hw).le
    · exact many n m xs hn hnm hl two single
end OMA.R_mo_295408_R2
