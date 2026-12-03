import OMAStatements.S_oeis_a239067

/-! Classification of short symmetric degree-five multigrades by centered moments. -/

namespace OMA.S_oeis_a239067

abbrev Radii := ℕ × ℕ × ℕ

/-- The three distances between mirror entries, largest first. -/
def radii (x : Fin 6 → ℕ) : Radii :=
  (x 5 - x 0, x 4 - x 1, x 3 - x 2)

private def momentKey (r : Radii) : ℕ × ℕ × ℕ :=
  (r.1 % 2, r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2, r.1 ^ 4 + r.2.1 ^ 4 + r.2.2 ^ 4)

private def patterns : List Radii :=
  (List.range 23).flatMap fun a => (List.range (a + 1)).flatMap fun b =>
    (List.range (b + 1)).filterMap fun c =>
      if a % 2 = b % 2 ∧ b % 2 = c % 2 then some (a, b, c) else none

private def smallRep (r : Radii) : Radii :=
  if r = (16, 10, 6) then (14, 14, 0)
  else if r = (22, 12, 10) then (20, 18, 2)
  else r

private def representatives : List Radii :=
  patterns.filter fun r => decide (r ≠ (16, 10, 6) ∧ r ≠ (22, 12, 10))

private def bucket (r : Radii) : ℕ := (momentKey r).2.1 / 64

private theorem bucket_keys_nodup (b : Fin 24) :
    ((representatives.filter fun r => decide (bucket r = b.val)).map momentKey).Nodup := by
  fin_cases b <;> decide +kernel

private theorem bucket_lt {r : Radii} (hr : r ∈ representatives) : bucket r < 24 := by
  simp only [representatives, List.mem_filter] at hr
  obtain ⟨hr, _⟩ := hr
  simp only [patterns, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hr
  obtain ⟨a, ha, b, hb, c, hc, hh⟩ := hr
  split_ifs at hh
  · cases hh
    have hA : a ^ 2 ≤ 22 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hB : b ^ 2 ≤ 22 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hC : c ^ 2 ≤ 22 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simp only [bucket, momentKey]
    omega

private theorem key_injective {r s : Radii} (hr : r ∈ representatives)
    (hs : s ∈ representatives) (h : momentKey r = momentKey s) : r = s := by
  let b : Fin 24 := ⟨bucket r, bucket_lt hr⟩
  have hb : bucket s = b.val := congrArg (fun k : ℕ × ℕ × ℕ => k.2.1 / 64) h.symm
  refine List.inj_on_of_nodup_map (bucket_keys_nodup b) ?_ ?_ h
  · simp [hr, b]
  · simp [hs, hb]

private theorem rep_key (r : Radii) : momentKey (smallRep r) = momentKey r := by
  unfold smallRep
  split_ifs with h₁ h₂
  · rw [h₁]; decide
  · rw [h₂]; decide
  · rfl

private theorem rep_mem {r : Radii} (hr : r ∈ patterns) : smallRep r ∈ representatives := by
  unfold smallRep
  split_ifs with h₁ h₂
  · decide +kernel
  · decide +kernel
  · simp [representatives, hr, h₁, h₂]

private def unorderedPair (u v a b : Radii) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

private theorem match_patterns {r s : Radii} (hr : r ∈ patterns) (hs : s ∈ patterns)
    (hne : r ≠ s) (heq : momentKey r = momentKey s) :
    unorderedPair r s (14, 14, 0) (16, 10, 6) ∨
      unorderedPair r s (20, 18, 2) (22, 12, 10) := by
  have h := key_injective (rep_mem hr) (rep_mem hs)
    ((rep_key r).trans (heq.trans (rep_key s).symm))
  unfold smallRep at h
  split_ifs at h with h₁ h₂ h₃ h₄ <;> simp_all [unorderedPair]

private theorem mem_patterns {a b c : ℕ} (ha : a < 23) (hb : b ≤ a) (hc : c ≤ b)
    (p₁ : a % 2 = b % 2) (p₂ : b % 2 = c % 2) : (a, b, c) ∈ patterns := by
  simp only [patterns, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨a, ha, b, by omega, c, by omega, by simp [p₁, p₂]⟩

/-- Up to 23, the only distinct pairs have one of two centered offset patterns.
The first can be translated to common mirror sums between 18 and 30.
The second has common mirror sum 24. -/
theorem classify_short_symmetric_pairs (x y : Fin 6 → ℕ)
    (hgrade : IsIdealMultigrade5 x y) (hsymm : IsSymmetric6 x y) (hx : x 5 ≤ 23)
    (hy : y 5 ≤ 23) :
    (18 ≤ x 0 + x 5 ∧ x 0 + x 5 ≤ 30 ∧
      unorderedPair (radii x) (radii y) (14, 14, 0) (16, 10, 6)) ∨
    (x 0 + x 5 = 24 ∧ unorderedPair (radii x) (radii y) (20, 18, 2) (22, 12, 10)) := by
  obtain ⟨mx, my, px, py, hne, _, h2, _, h4, _⟩ := hgrade
  obtain ⟨sx₁, sx₂, sy₁, sy₂, sxy⟩ := hsymm
  have x50 : x 0 ≤ x 5 := mx (by decide)
  have x41 : x 1 ≤ x 4 := mx (by decide)
  have x32 : x 2 ≤ x 3 := mx (by decide)
  have y50 : y 0 ≤ y 5 := my (by decide)
  have y41 : y 1 ≤ y 4 := my (by decide)
  have y32 : y 2 ≤ y 3 := my (by decide)
  have x01 : x 0 ≤ x 1 := mx (by decide)
  have x12 : x 1 ≤ x 2 := mx (by decide)
  have x34 : x 3 ≤ x 4 := mx (by decide)
  have x45 : x 4 ≤ x 5 := mx (by decide)
  have y01 : y 0 ≤ y 1 := my (by decide)
  have y12 : y 1 ≤ y 2 := my (by decide)
  have y34 : y 3 ≤ y 4 := my (by decide)
  have y45 : y 4 ≤ y 5 := my (by decide)
  have px0 := px 0
  have py0 := py 0
  have hm₁ : (radii x).1 % 2 = (radii y).1 % 2 := by simp only [radii]; omega
  have rm₁ : radii x ∈ patterns := by
    apply mem_patterns <;> omega
  have rm₂ : radii y ∈ patterns := by
    apply mem_patterns <;> omega
  have hne' : radii x ≠ radii y := by
    intro h
    simp only [radii, Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,h₃⟩ := h
    apply hne
    funext i
    fin_cases i <;> simp <;> omega
  have hkey : momentKey (radii x) = momentKey (radii y) := by
    simp only [momentKey, radii, Prod.mk.injEq] at *
    refine ⟨hm₁, ?_, ?_⟩
    all_goals
      simp only [psum] at h2 h4
      zify [x50,x41,x32,y50,y41,y32] at h2 h4 ⊢
      have x4 : (x 4 : ℤ) = x 0 + x 5 - x 1 := by omega
      have x3 : (x 3 : ℤ) = x 0 + x 5 - x 2 := by omega
      have y5 : (y 5 : ℤ) = x 0 + x 5 - y 0 := by omega
      have y4 : (y 4 : ℤ) = x 0 + x 5 - y 1 := by omega
      have y3 : (y 3 : ℤ) = x 0 + x 5 - y 2 := by omega
      rw [x4,x3,y5,y4,y3] at h2 h4 ⊢
    · linear_combination 2 * h2
    · linear_combination 8 * h4 - 12 * ((x 0 : ℤ) + x 5) ^ 2 * h2
  rcases match_patterns rm₁ rm₂ hne' hkey with hp | hp
  · refine Or.inl ⟨?_, ?_, hp⟩
    all_goals
      rcases hp with ⟨_, he⟩ | ⟨he, _⟩
      <;> have hh := congrArg Prod.fst he
      <;> simp only [radii] at hh
      <;> omega
  · refine Or.inr ⟨?_, hp⟩
    rcases hp with ⟨_, he⟩ | ⟨he, _⟩
    <;> have hh := congrArg Prod.fst he
    <;> simp only [radii] at hh
    <;> omega

end OMA.S_oeis_a239067

open OMA.S_oeis_a239067

theorem OMA.solution : type_of% @OMA.S_oeis_a239067.main := by
  intro x y hgrade hsymm
  by_contra hn
  push Not at hn
  obtain ⟨hx,hy⟩ := hn
  have px := hgrade.2.2.1 0
  have py := hgrade.2.2.2.1 0
  rcases classify_short_symmetric_pairs x y hgrade hsymm (by omega) (by omega) with h | h
  · rcases h.2.2 with ⟨_, he⟩ | ⟨he, _⟩
    <;> have hh := congrArg Prod.fst he
    <;> simp only [radii] at hh
    <;> omega
  · rcases h.2 with ⟨_, he⟩ | ⟨he, _⟩
    <;> have hh := congrArg Prod.fst he
    <;> simp only [radii] at hh
    <;> omega
