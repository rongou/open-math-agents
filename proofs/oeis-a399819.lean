import OMAStatements.S_oeis_a399819

open OMA.S_oeis_a399819

private def offsets : List ℕ :=
  [0, 2, 6, 12, 18, 20, 26, 32, 36, 42, 48, 56, 60, 68, 72, 78,
    86, 90, 98, 102, 110, 116, 120, 126, 128, 132, 138, 146, 152, 156, 158]

set_option maxRecDepth 4096 in
private theorem smallAdmissible :
    ∀ p : Fin 32, p.val.Prime →
      ∃ r : Fin 32, r.val < p.val ∧
        ∀ a ∈ offsets.toFinset, a % p.val ≠ r.val := by decide

private theorem offsetsAdmissible : admissible offsets.toFinset := by
  intro p hp
  by_cases hs : p < 32
  · obtain ⟨r, hr, h⟩ := smallAdmissible ⟨p, hs⟩ hp
    exact ⟨r.val, hr, h⟩
  · let residues := offsets.toFinset.image (· % p)
    have hc : residues.card ≤ 31 :=
      Finset.card_image_le.trans (by decide)
    have hsub : ¬ Finset.range p ⊆ residues := by
      intro h
      have hle := Finset.card_le_card h
      rw [Finset.card_range] at hle
      omega
    classical
    rw [Finset.not_subset] at hsub
    obtain ⟨r, hr, hnot⟩ := hsub
    refine ⟨r, Finset.mem_range.mp hr, ?_⟩
    intro a ha he
    exact hnot (Finset.mem_image.mpr ⟨a, ha, he⟩)

private theorem consecutiveOffsets :
    ∀ i : Fin 30,
      let x := offsets[i.val]'(by change i.val < 31; omega)
      let y := offsets[i.val + 1]'(by change i.val + 1 < 31; omega)
      x ≤ y ∧ y ≤ x + 8 := by
  decide

private theorem blockedBelow :
    ∀ p : Fin 127, 119 ≤ p.val → ¬ p.val.Prime := by decide

private theorem lowerBound {p q : ℕ} (hp : 127 ≤ p)
    (reach : Relation.ReflTransGen near p q) : 127 ≤ q := by
  induction reach with
  | refl => exact hp
  | @tail x y _ step ih =>
    by_contra! hn
    have hy : 119 ≤ y := by unfold near at step; omega
    exact blockedBelow ⟨y, hn⟩ hy step.1

private theorem clusterFinite (p : ℕ) : (cluster p).Finite := by
  let F := (p + 12).factorial
  have large : p + 12 ≤ F := Nat.self_le_factorial _
  have neverPrime (m : ℕ) (hlo : F + 2 ≤ m) (hhi : m ≤ F + 9) : ¬ m.Prime := by
    intro hm
    have h₂ : 2 ≤ m - F := by omega
    have h₉ : m - F ≤ p + 12 := by omega
    have hdf : m - F ∣ F := Nat.dvd_factorial (by omega) h₉
    have hd : m - F ∣ m := by
      have hs : F + (m - F) = m := by omega
      have hadd := dvd_add hdf (dvd_refl (m - F))
      rwa [hs] at hadd
    rcases (Nat.dvd_prime hm).mp hd with h | h <;> omega
  have bound {q} (h : Relation.ReflTransGen near p q) : q ≤ F + 1 := by
    induction h with
    | refl => omega
    | tail _ step ih =>
      by_contra! hlarge
      exact neverPrime _ (by omega) (by unfold near at step; omega) step.1
  exact (Set.finite_Iic (F+1)).subset fun _ h => bound h.2

theorem OMA.solution : type_of% @OMA.S_oeis_a399819.main := by
  intro hl
  obtain ⟨p, hp, ht⟩ := hl _ offsetsAdmissible 127
  have hp' : p.Prime := by simpa using ht 0 (by decide)
  have connected : ∀ i : ℕ, (hi : i < offsets.length) →
      Relation.ReflTransGen near p (p + offsets[i]) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa [offsets] using (Relation.ReflTransGen.refl : Relation.ReflTransGen near p p)
    | succ i ih =>
      intro hi
      have h₀ : i < offsets.length := by omega
      have hi' : i < 30 := by change i + 1 < 31 at hi; omega
      have hpair := consecutiveOffsets ⟨i, hi'⟩
      change offsets[i] ≤ offsets[i+1] ∧ offsets[i+1] ≤ offsets[i] + 8 at hpair
      obtain ⟨hmon, hgap⟩ := hpair
      have hprime := ht offsets[i+1] (List.mem_toFinset.mpr (List.getElem_mem _))
      exact (ih h₀).tail ⟨hprime, by omega, by omega⟩
  refine ⟨p, hp', clusterFinite p, fun _ h => lowerBound hp h.2, ?_⟩
  have hsub : (↑(offsets.toFinset.image (p + ·)) : Set ℕ) ⊆ cluster p := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
    exact ⟨ht _ ha, connected i hi⟩
  have card : (offsets.toFinset.image (p + ·)).card = 31 := by
    rw [Finset.card_image_of_injective]
    · decide
    · exact fun _ _ h => Nat.add_left_cancel h
  have hle := Set.encard_mono hsub
  rw [Set.encard_coe_eq_coe_finsetCard, card] at hle
  exact hle
