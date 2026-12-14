import OMAStatements.S_mo_114646

/-!
# Reduction mo-114646.R3: Star vs. Hilton–Milner regime for intersecting triangulations

Credit: @bigdegenenergy

We decompose the Kalai–Meagher Erdős–Ko–Rado conjecture for triangulations of a convex `n`-gon
into:
- `H1`: the star (trivially intersecting) case for all `n ≥ 4`, where every triangulation in the
  family contains a fixed diagonal `d`;
- `H2`: the Hilton–Milner regime of maximal non-trivial intersecting families (no single diagonal
  common to every member) for `n ≥ 7`.

To combine `H1` and `H2` into the full theorem for all `n ≥ 4`, we prove:
1. A minimal-span vertex-compression bound showing every pairwise non-crossing set of diagonals of
   an `n`-gon has size at most `n - 3`.
2. Every intersecting family of triangulations of a quadrilateral (`n = 4`) or pentagon (`n = 5`)
   is a star, hence covered by `H1`.
3. Every non-trivial intersecting family of triangulations of a hexagon (`n = 6`) has size at most
   `4 < 5 = C_3`: it contains an empty-intersection triple `A, B, C` whose pairwise intersections
   form a central triangulation `{x, y, z}` such that `A, B, C` are its three single-diagonal flips
   and every member of the family lies in `{{x, y, z}, A, B, C}` or `{{a, b, c}, A, B, C}` (with
   `{x, y, z}` and `{a, b, c}` disjoint).
4. For `n ≥ 7`, every intersecting family extends to a maximal intersecting family `M`; either `M`
   is a star (handled by `H1`) or `M` lies in the maximal Hilton–Milner regime `H2`.
-/

namespace OMA.R_mo_114646_R3

open OMA.S_mo_114646
open Finset

/-- Star (trivially intersecting) bound: every family of triangulations of a convex `n`-gon
(`n ≥ 4`) sharing a common diagonal has cardinality at most `C_{n-3}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ S, IsTriangulation n T) →
    (∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T) →
    S.card ≤ catalan (n - 3)

/-- Hilton–Milner regime for `n ≥ 7`: every maximal intersecting family of triangulations of a
convex `n`-gon (`n ≥ 7`) with no common diagonal has cardinality at most `C_{n-3}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ S, IsTriangulation n T) →
    (∀ T ∈ S, ∀ T' ∈ S, (T ∩ T').Nonempty) →
    (∀ T : Finset (ℕ × ℕ), IsTriangulation n T →
      (∀ U ∈ S, (T ∩ U).Nonempty) → T ∈ S) →
    (¬ ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T) →
    S.card ≤ catalan (n - 3)

section

private lemma cross_symm {d e : ℕ × ℕ} (h : Cross d e) : Cross e d := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Every pairwise non-crossing set of diagonals of a convex `n`-gon has cardinality at most
`n - 3`, proved by compressing the interior vertices of a minimal-span diagonal. -/
private lemma noncrossing_card_le (n : ℕ) (T : Finset (ℕ × ℕ))
    (hD : ∀ d ∈ T, IsDiagonal n d) (hC : ∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e) :
    T.card ≤ n - 3 := by
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hne : T.Nonempty
    · obtain ⟨⟨a, b⟩, habT, hmin⟩ := exists_min_image T (fun d => d.2 - d.1) hne
      have hab : IsDiagonal n (a, b) := hD (a, b) habT
      let k : ℕ := b - a - 1
      have hk : 1 ≤ k ∧ n - k < n ∧ 3 ≤ n - k := by
        simp only [IsDiagonal, k] at hab ⊢
        omega
      let g : ℕ → ℕ := fun z => if z ≤ a then z else z - k
      let φ : ℕ × ℕ → ℕ × ℕ := fun d => (g d.1, g d.2)
      let E := T.erase (a, b)
      have hout : ∀ d ∈ E, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
        rintro ⟨x, y⟩ hd
        have hd_ne : (x, y) ≠ (a, b) := ne_of_mem_erase hd
        have hdT : (x, y) ∈ T := mem_of_mem_erase hd
        have hdiag := hD (x, y) hdT
        have hnc := hC (a, b) habT (x, y) hdT
        have hspan : b - a ≤ y - x := hmin (x, y) hdT
        simp only [IsDiagonal, Cross, ne_eq, Prod.mk.injEq] at hab hdiag hnc hd_ne hspan ⊢
        omega
      have hinj : Set.InjOn φ E := by
        rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        simp only [φ, g, k, Prod.mk.injEq] at ho1 ho2 heq ⊢
        split_ifs at heq <;> omega
      have hφD : ∀ d ∈ E.image φ, IsDiagonal (n - k) d := by
        intro d hd
        obtain ⟨⟨x, y⟩, hxyE, rfl⟩ := mem_image.mp hd
        have ho := hout (x, y) hxyE
        have hne_ab : (x, y) ≠ (a, b) := ne_of_mem_erase hxyE
        have hdiag := hD (x, y) (mem_of_mem_erase hxyE)
        simp only [IsDiagonal, φ, g, k, ne_eq, Prod.mk.injEq] at hab hdiag hne_ab ho ⊢
        split_ifs <;> omega
      have hφC : ∀ d ∈ E.image φ, ∀ e ∈ E.image φ, ¬ Cross d e := by
        intro d hd e he hcr
        obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
        obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        have hnc := hC (x1, y1) (mem_of_mem_erase h1) (x2, y2) (mem_of_mem_erase h2)
        apply hnc
        have mono_reflect : ∀ u v : ℕ, (u ≤ a ∨ b ≤ u) → (v ≤ a ∨ b ≤ v) →
            g u < g v → u < v := by
          intro u v hu hv hlt
          dsimp only [g, k] at hlt
          split_ifs at hlt <;> omega
        rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · exact Or.inl ⟨mono_reflect _ _ ho1.1 ho2.1 c1,
            mono_reflect _ _ ho2.1 ho1.2 c2, mono_reflect _ _ ho1.2 ho2.2 c3⟩
        · exact Or.inr ⟨mono_reflect _ _ ho2.1 ho1.1 c1,
            mono_reflect _ _ ho1.1 ho2.2 c2, mono_reflect _ _ ho2.2 ho1.2 c3⟩
      have hcard_img : (E.image φ).card ≤ (n - k) - 3 := ih (n - k) hk.2.1 (E.image φ) hφD hφC
      have hcard_eq : (E.image φ).card = E.card := card_image_of_injOn hinj
      have herase : E.card + 1 = T.card := card_erase_add_one habT
      omega
    · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Every intersecting family of triangulations of a 4-gon has a common diagonal. -/
private lemma four_has_common {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 4 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T := by
  by_cases hne : S.Nonempty
  · obtain ⟨T₀, hT₀⟩ := hne
    obtain ⟨d, rfl⟩ := card_eq_one.mp (hS T₀ hT₀).1
    refine ⟨d, fun T hT => ?_⟩
    obtain ⟨x, hx⟩ := hinter {d} hT₀ T hT
    obtain ⟨hxd, hxT⟩ := mem_inter.mp hx
    rwa [mem_singleton.mp hxd] at hxT
  · exact ⟨(0, 0), fun _ hT => False.elim (hne ⟨_, hT⟩)⟩

/-- Every intersecting family of triangulations of a 5-gon has a common diagonal. -/
private lemma five_has_common {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 5 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T := by
  by_cases hne : S.Nonempty
  · by_contra! hnone
    obtain ⟨A, hA⟩ := hne
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hS A hA).1
    obtain ⟨B, hB, haB⟩ := hnone a
    obtain ⟨C, hC, hbC⟩ := hnone b
    have hbB : b ∈ B := by
      obtain ⟨x, hx⟩ := hinter {a, b} hA B hB
      obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxA with rfl | hxb
      · exact False.elim (haB hxB)
      · rwa [mem_singleton.mp hxb] at hxB
    have haC : a ∈ C := by
      obtain ⟨x, hx⟩ := hinter {a, b} hA C hC
      obtain ⟨hxA, hxC⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxA with rfl | hxb
      · exact hxC
      · rw [mem_singleton.mp hxb] at hxC
        exact False.elim (hbC hxC)
    obtain ⟨c, hc⟩ := hinter B hB C hC
    obtain ⟨hcB, hcC⟩ := mem_inter.mp hc
    have hac : a ≠ c := fun h => haB (h ▸ hcB)
    have hbc : b ≠ c := fun h => hbC (h ▸ hcC)
    have hcard : ({a, b, c} : Finset (ℕ × ℕ)).card ≤ 5 - 3 := by
      apply noncrossing_card_le
      · intro d hd
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with hd | hd | hd <;> subst d
        · exact (hS C hC).2.1 a haC
        · exact (hS B hB).2.1 b hbB
        · exact (hS B hB).2.1 c hcB
      · intro d hd e he
        simp only [mem_insert, mem_singleton] at hd he
        have haA : a ∈ ({a, b} : Finset (ℕ × ℕ)) := by simp
        have hbA : b ∈ ({a, b} : Finset (ℕ × ℕ)) := by simp
        rcases hd with hd | hd | hd <;> rcases he with he | he | he <;> subst d <;> subst e
        · exact (hS _ hA).2.2 a haA a haA
        · exact (hS _ hA).2.2 a haA b hbA
        · exact (hS C hC).2.2 a haC c hcC
        · exact (hS _ hA).2.2 b hbA a haA
        · exact (hS _ hA).2.2 b hbA b hbA
        · exact (hS B hB).2.2 b hbB c hcB
        · exact (hS C hC).2.2 c hcC a haC
        · exact (hS B hB).2.2 c hcB b hbB
        · exact (hS B hB).2.2 c hcB c hcB
    simp [card_insert_of_notMem, hab, hac, hbc] at hcard
  · exact ⟨(0, 0), fun _ hT => False.elim (hne ⟨_, hT⟩)⟩

/-- Four distinct diagonals of a 6-gon cannot be pairwise non-crossing. -/
private lemma no_four_noncrossing {a b c d : ℕ × ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : IsDiagonal 6 a) (hb : IsDiagonal 6 b) (hc : IsDiagonal 6 c) (hd : IsDiagonal 6 d)
    (h12 : ¬ Cross a b) (h13 : ¬ Cross a c) (h14 : ¬ Cross a d)
    (h23 : ¬ Cross b c) (h24 : ¬ Cross b d) (h34 : ¬ Cross c d) : False := by
  have hle : ({a, b, c, d} : Finset (ℕ × ℕ)).card ≤ 6 - 3 := by
    apply noncrossing_card_le
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    · intro u hu v hv hcr
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact h12 (by simp [Cross] at hcr)
      · exact h12 hcr
      · exact h13 hcr
      · exact h14 hcr
      · exact h12 (cross_symm hcr)
      · exact h12 (by simp [Cross] at hcr)
      · exact h23 hcr
      · exact h24 hcr
      · exact h13 (cross_symm hcr)
      · exact h23 (cross_symm hcr)
      · exact h12 (by simp [Cross] at hcr)
      · exact h34 hcr
      · exact h14 (cross_symm hcr)
      · exact h24 (cross_symm hcr)
      · exact h34 (cross_symm hcr)
      · exact h12 (by simp [Cross] at hcr)
  simp [card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd] at hle

/-- In a 6-gon, any three pairwise-crossing diagonals must be the three main diameters
`(0, 3)`, `(1, 4)`, `(2, 5)`. -/
private lemma six_cross_triple {x a d : ℕ × ℕ}
    (hx : IsDiagonal 6 x) (ha : IsDiagonal 6 a) (hd : IsDiagonal 6 d)
    (hxa : Cross x a) (hxd : Cross x d) (had : Cross a d) :
    (x = (0, 3) ∨ a = (0, 3) ∨ d = (0, 3)) ∧
    (x = (1, 4) ∨ a = (1, 4) ∨ d = (1, 4)) ∧
    (x = (2, 5) ∨ a = (2, 5) ∨ d = (2, 5)) := by
  rcases x with ⟨x1, x2⟩
  rcases a with ⟨a1, a2⟩
  rcases d with ⟨d1, d2⟩
  simp only [IsDiagonal, Cross, ne_eq, Prod.mk.injEq] at *
  omega

/-- Every diagonal of a 6-gon outside `{(0, 3), (1, 4), (2, 5)}` crosses one of the three main
diameters. -/
private lemma six_diag_hits_diam {y : ℕ × ℕ} (hy : IsDiagonal 6 y)
    (h0 : y ≠ (0, 3)) (h1 : y ≠ (1, 4)) (h2 : y ≠ (2, 5)) :
    Cross y (0, 3) ∨ Cross y (1, 4) ∨ Cross y (2, 5) := by
  rcases y with ⟨y1, y2⟩
  simp only [IsDiagonal, Cross, ne_eq, Prod.mk.injEq] at *
  omega

private lemma third_of_card_three {T : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hc : T.card = 3) (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) :
    ∃ w : ℕ × ℕ, w ≠ u ∧ w ≠ v ∧ T = {u, v, w} := by
  have hv' : v ∈ T.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
  have h1 : ((T.erase u).erase v).card = 1 := by
    rw [card_erase_of_mem hv', card_erase_of_mem hu, hc]
  obtain ⟨w, hw⟩ := card_eq_one.mp h1
  have hmem : w ∈ (T.erase u).erase v := by rw [hw]; simp
  obtain ⟨hwv, hwu'⟩ := mem_erase.mp hmem
  obtain ⟨hwu, hwT⟩ := mem_erase.mp hwu'
  refine ⟨w, hwu, hwv, ?_⟩
  apply eq_of_subset_of_card_le
  · intro z hz
    by_cases hzu : z = u
    · simp [hzu]
    · by_cases hzv : z = v
      · simp [hzv]
      · have hzE : z ∈ (T.erase u).erase v := mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨hzu, hz⟩⟩
        rw [hw, mem_singleton] at hzE
        simp [hzE]
  · simp [card_insert_of_notMem, huv, hwu.symm, hwv.symm, hc]

/-- Two non-crossing diagonals `{y, z}` of a 6-gon extend to at most two triangulations: if
`{x, y, z}` is non-crossing and `A` is a triangulation containing `{y, z}` with `x ∉ A`, then
every triangulation `T` containing `{y, z}` equals `{x, y, z}` or `A`. -/
private lemma six_pair_unique {x y z : ℕ × ℕ} {A T : Finset (ℕ × ℕ)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : IsDiagonal 6 x) (hy : IsDiagonal 6 y) (hz : IsDiagonal 6 z)
    (hcxy : ¬ Cross x y) (hcxz : ¬ Cross x z) (hcyz : ¬ Cross y z)
    (hA : IsTriangulation 6 A) (hyA : y ∈ A) (hzA : z ∈ A) (hxA : x ∉ A)
    (hT : IsTriangulation 6 T) (hyT : y ∈ T) (hzT : z ∈ T) :
    T = {x, y, z} ∨ T = A := by
  obtain ⟨a, hay, haz, hAeq⟩ := third_of_card_three hA.1 hyA hzA hyz
  obtain ⟨d, hdy, hdz, hTeq⟩ := third_of_card_three hT.1 hyT hzT hyz
  have haA : a ∈ A := by rw [hAeq]; simp
  have hdT : d ∈ T := by rw [hTeq]; simp
  have hax : a ≠ x := fun h => hxA (h ▸ haA)
  by_cases hdx : d = x
  · left
    rw [hTeq, hdx]
    ext w
    simp [or_comm, or_left_comm]
  · by_cases hda : d = a
    · right
      rw [hTeq, hda, hAeq]
    · exfalso
      have haD : IsDiagonal 6 a := hA.2.1 a haA
      have hdD : IsDiagonal 6 d := hT.2.1 d hdT
      have hya : ¬ Cross y a := hA.2.2 y hyA a haA
      have hza : ¬ Cross z a := hA.2.2 z hzA a haA
      have hyd : ¬ Cross y d := hT.2.2 y hyT d hdT
      have hzd : ¬ Cross z d := hT.2.2 z hzT d hdT
      have hxa : Cross x a := by
        by_contra hnc
        exact no_four_noncrossing hxy hxz hax.symm hyz hay.symm haz.symm
          hx hy hz haD hcxy hcxz hnc hcyz hya hza
      have hxd : Cross x d := by
        by_contra hnc
        exact no_four_noncrossing hxy hxz (Ne.symm hdx) hyz hdy.symm hdz.symm
          hx hy hz hdD hcxy hcxz hnc hcyz hyd hzd
      have had : Cross a d := by
        by_contra hnc
        exact no_four_noncrossing hay haz (Ne.symm hda) hyz hdy.symm hdz.symm
          haD hy hz hdD (fun h => hya (cross_symm h)) (fun h => hza (cross_symm h))
          hnc hcyz hyd hzd
      obtain ⟨h0, h1, h2⟩ := six_cross_triple hx haD hdD hxa hxd had
      have hy0 : y ≠ (0, 3) := by
        rcases h0 with h | h | h
        · exact h ▸ hxy.symm
        · exact h ▸ hay.symm
        · exact h ▸ hdy.symm
      have hy1 : y ≠ (1, 4) := by
        rcases h1 with h | h | h
        · exact h ▸ hxy.symm
        · exact h ▸ hay.symm
        · exact h ▸ hdy.symm
      have hy2 : y ≠ (2, 5) := by
        rcases h2 with h | h | h
        · exact h ▸ hxy.symm
        · exact h ▸ hay.symm
        · exact h ▸ hdy.symm
      rcases six_diag_hits_diam hy hy0 hy1 hy2 with hcr | hcr | hcr
      · rcases h0 with h | h | h
        · exact hcxy (cross_symm (h ▸ hcr))
        · exact hya (h ▸ hcr)
        · exact hyd (h ▸ hcr)
      · rcases h1 with h | h | h
        · exact hcxy (cross_symm (h ▸ hcr))
        · exact hya (h ▸ hcr)
        · exact hyd (h ▸ hcr)
      · rcases h2 with h | h | h
        · exact hcxy (cross_symm (h ▸ hcr))
        · exact hya (h ▸ hcr)
        · exact hyd (h ▸ hcr)

/-- Helly property for non-trivial intersecting families of 6-gon triangulations: there exist three
members `A, B, C ∈ S` with empty common intersection. -/
private lemma six_empty_triple {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 6 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty)
    (hnonstar : ¬ ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, A ∩ B ∩ C = ∅ := by
  have hne : S.Nonempty := by
    by_contra hemp
    exact hnonstar ⟨(0, 0), fun _ hT => False.elim (hemp ⟨_, hT⟩)⟩
  have havoid : ∀ d : ℕ × ℕ, ∃ U ∈ S, d ∉ U := by
    intro d
    by_contra! hall
    exact hnonstar ⟨d, hall⟩
  obtain ⟨T₀, hT₀⟩ := hne
  obtain ⟨d1, d2, d3, h12, h13, h23, hT₀eq⟩ := card_eq_three.mp (hS T₀ hT₀).1
  obtain ⟨U1, hU1, hd1⟩ := havoid d1
  obtain ⟨U2, hU2, hd2⟩ := havoid d2
  obtain ⟨U3, hU3, hd3⟩ := havoid d3
  by_cases he12 : T₀ ∩ U1 ∩ U2 = ∅
  · exact ⟨T₀, hT₀, U1, hU1, U2, hU2, he12⟩
  · by_cases he13 : T₀ ∩ U1 ∩ U3 = ∅
    · exact ⟨T₀, hT₀, U1, hU1, U3, hU3, he13⟩
    · by_cases he23 : T₀ ∩ U2 ∩ U3 = ∅
      · exact ⟨T₀, hT₀, U2, hU2, U3, hU3, he23⟩
      · refine ⟨U1, hU1, U2, hU2, U3, hU3, ?_⟩
        obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr he12
        obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr he13
        obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr he23
        have hd3_in : d3 ∈ U1 ∧ d3 ∈ U2 := by
          obtain ⟨hu01, hu2⟩ := mem_inter.mp hu
          obtain ⟨hu0, hu1⟩ := mem_inter.mp hu01
          rw [hT₀eq] at hu0
          simp only [mem_insert, mem_singleton] at hu0
          rcases hu0 with hu0 | hu0 | hu0 <;> subst u
          · exact False.elim (hd1 hu1)
          · exact False.elim (hd2 hu2)
          · exact ⟨hu1, hu2⟩
        have hd2_in : d2 ∈ U1 ∧ d2 ∈ U3 := by
          obtain ⟨hv01, hv3⟩ := mem_inter.mp hv
          obtain ⟨hv0, hv1⟩ := mem_inter.mp hv01
          rw [hT₀eq] at hv0
          simp only [mem_insert, mem_singleton] at hv0
          rcases hv0 with hv0 | hv0 | hv0 <;> subst v
          · exact False.elim (hd1 hv1)
          · exact ⟨hv1, hv3⟩
          · exact False.elim (hd3 hv3)
        have hd1_in : d1 ∈ U2 ∧ d1 ∈ U3 := by
          obtain ⟨hq02, hq3⟩ := mem_inter.mp hq
          obtain ⟨hq0, hq2⟩ := mem_inter.mp hq02
          rw [hT₀eq] at hq0
          simp only [mem_insert, mem_singleton] at hq0
          rcases hq0 with hq0 | hq0 | hq0 <;> subst q
          · exact ⟨hq2, hq3⟩
          · exact False.elim (hd2 hq2)
          · exact False.elim (hd3 hq3)
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw12, hw3⟩ := mem_inter.mp hw
        obtain ⟨hw1, hw2⟩ := mem_inter.mp hw12
        have hwd1 : d1 ≠ w := fun h => hd1 (h ▸ hw1)
        have hwd2 : d2 ≠ w := fun h => hd2 (h ▸ hw2)
        have hwd3 : d3 ≠ w := fun h => hd3 (h ▸ hw3)
        have hd10 : d1 ∈ T₀ := by rw [hT₀eq]; simp
        have hd20 : d2 ∈ T₀ := by rw [hT₀eq]; simp
        have hd30 : d3 ∈ T₀ := by rw [hT₀eq]; simp
        exact no_four_noncrossing h12 h13 hwd1 h23 hwd2 hwd3
          ((hS T₀ hT₀).2.1 d1 hd10) ((hS T₀ hT₀).2.1 d2 hd20)
          ((hS T₀ hT₀).2.1 d3 hd30) ((hS U1 hU1).2.1 w hw1)
          ((hS T₀ hT₀).2.2 d1 hd10 d2 hd20) ((hS T₀ hT₀).2.2 d1 hd10 d3 hd30)
          ((hS U2 hU2).2.2 d1 hd1_in.1 w hw2) ((hS T₀ hT₀).2.2 d2 hd20 d3 hd30)
          ((hS U1 hU1).2.2 d2 hd2_in.1 w hw1) ((hS U1 hU1).2.2 d3 hd3_in.1 w hw1)

/-- Every non-trivial intersecting family of triangulations of a 6-gon has size at most `4 ≤ C_3`. -/
private lemma six_nontrivial_bound {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 6 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty)
    (hnonstar : ¬ ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T) :
    S.card ≤ catalan (6 - 3) := by
  obtain ⟨A, hA, B, hB, C, hC, hemp⟩ := six_empty_triple hS hinter hnonstar
  obtain ⟨z, hzAB⟩ := hinter A hA B hB
  obtain ⟨x, hxBC⟩ := hinter B hB C hC
  obtain ⟨y, hyAC⟩ := hinter A hA C hC
  obtain ⟨hzA, hzB⟩ := mem_inter.mp hzAB
  obtain ⟨hxB, hxC⟩ := mem_inter.mp hxBC
  obtain ⟨hyA, hyC⟩ := mem_inter.mp hyAC
  have hxA : x ∉ A := fun h =>
    eq_empty_iff_forall_notMem.mp hemp x (mem_inter.mpr ⟨mem_inter.mpr ⟨h, hxB⟩, hxC⟩)
  have hyB : y ∉ B := fun h =>
    eq_empty_iff_forall_notMem.mp hemp y (mem_inter.mpr ⟨mem_inter.mpr ⟨hyA, h⟩, hyC⟩)
  have hzC : z ∉ C := fun h =>
    eq_empty_iff_forall_notMem.mp hemp z (mem_inter.mpr ⟨mem_inter.mpr ⟨hzA, hzB⟩, h⟩)
  have hxy : x ≠ y := fun h => hxA (h ▸ hyA)
  have hxz : x ≠ z := fun h => hzC (h ▸ hxC)
  have hyz : y ≠ z := fun h => hzC (h ▸ hyC)
  have hxD : IsDiagonal 6 x := (hS B hB).2.1 x hxB
  have hyD : IsDiagonal 6 y := (hS A hA).2.1 y hyA
  have hzD : IsDiagonal 6 z := (hS A hA).2.1 z hzA
  have hcxy : ¬ Cross x y := (hS C hC).2.2 x hxC y hyC
  have hcxz : ¬ Cross x z := (hS B hB).2.2 x hxB z hzB
  have hcyz : ¬ Cross y z := (hS A hA).2.2 y hyA z hzA
  obtain ⟨a, hay, haz, hAeq⟩ := third_of_card_three (hS A hA).1 hyA hzA hyz
  obtain ⟨b, hbx, hbz, hBeq⟩ := third_of_card_three (hS B hB).1 hxB hzB hxz
  obtain ⟨c, hcx, hcy, hCeq⟩ := third_of_card_three (hS C hC).1 hxC hyC hxy
  have haA : a ∈ A := by rw [hAeq]; simp
  have hbB : b ∈ B := by rw [hBeq]; simp
  have hcC : c ∈ C := by rw [hCeq]; simp
  have hax : a ≠ x := fun h => hxA (h ▸ haA)
  have hby : b ≠ y := fun h => hyB (h ▸ hbB)
  have hcz : c ≠ z := fun h => hzC (h ▸ hcC)
  have hcr_xa : Cross x a := by
    by_contra hnc
    exact no_four_noncrossing hxy hxz hax.symm hyz hay.symm haz.symm
      hxD hyD hzD ((hS A hA).2.1 a haA) hcxy hcxz hnc hcyz
      ((hS A hA).2.2 y hyA a haA) ((hS A hA).2.2 z hzA a haA)
  have hcr_yb : Cross y b := by
    by_contra hnc
    exact no_four_noncrossing hxy.symm hyz hby.symm hxz hbx.symm hbz.symm
      hyD hxD hzD ((hS B hB).2.1 b hbB) (fun h => hcxy (cross_symm h)) hcyz hnc hcxz
      ((hS B hB).2.2 x hxB b hbB) ((hS B hB).2.2 z hzB b hbB)
  have hcr_zc : Cross z c := by
    by_contra hnc
    exact no_four_noncrossing hxz.symm hyz.symm hcz.symm hxy hcx.symm hcy.symm
      hzD hxD hyD ((hS C hC).2.1 c hcC) (fun h => hcxz (cross_symm h))
      (fun h => hcyz (cross_symm h)) hnc hcxy
      ((hS C hC).2.2 x hxC c hcC) ((hS C hC).2.2 y hyC c hcC)
  have hab_ne : a ≠ b := fun h => (hS B hB).2.2 x hxB b hbB (h ▸ hcr_xa)
  have hbc_ne : b ≠ c := fun h => (hS C hC).2.2 y hyC c hcC (h ▸ hcr_yb)
  have hac_ne : a ≠ c := fun h => (hS C hC).2.2 x hxC c hcC (h ▸ hcr_xa)
  let Tstar : Finset (ℕ × ℕ) := {x, y, z}
  let Tdual : Finset (ℕ × ℕ) := {a, b, c}
  have hclassify : ∀ T ∈ S, T ∈ ({Tstar, A, B, C} : Finset (Finset (ℕ × ℕ))) ∨ T = Tdual := by
    intro T hT
    have hTT := hS T hT
    by_cases hyzT : y ∈ T ∧ z ∈ T
    · rcases six_pair_unique hxy hxz hyz hxD hyD hzD hcxy hcxz hcyz
          (hS A hA) hyA hzA hxA hTT hyzT.1 hyzT.2 with rfl | rfl
      · left; simp [Tstar]
      · left; simp
    · by_cases hxzT : x ∈ T ∧ z ∈ T
      · rcases six_pair_unique hxy.symm hyz hxz hyD hxD hzD
            (fun h => hcxy (cross_symm h)) hcyz hcxz
            (hS B hB) hxB hzB hyB hTT hxzT.1 hxzT.2 with heq | rfl
        · left
          have hset : ({y, x, z} : Finset (ℕ × ℕ)) = Tstar := by
            ext w; simp [Tstar, or_left_comm]
          rw [heq, hset]; simp
        · left; simp
      · by_cases hxyT : x ∈ T ∧ y ∈ T
        · rcases six_pair_unique hxz.symm hyz.symm hxy hzD hxD hyD
              (fun h => hcxz (cross_symm h)) (fun h => hcyz (cross_symm h)) hcxy
              (hS C hC) hxC hyC hzC hTT hxyT.1 hxyT.2 with heq | rfl
          · left
            have hset : ({z, x, y} : Finset (ℕ × ℕ)) = Tstar := by
              ext w; simp [Tstar, or_comm, or_left_comm]
            rw [heq, hset]; simp
          · left; simp
        · right
          have hitA : y ∉ T → z ∉ T → a ∈ T := by
            intro hy0 hz0
            obtain ⟨u, hu⟩ := hinter T hT A hA
            obtain ⟨huT, huA⟩ := mem_inter.mp hu
            rw [hAeq] at huA
            simp only [mem_insert, mem_singleton] at huA
            rcases huA with rfl | rfl | rfl
            · exact False.elim (hy0 huT)
            · exact False.elim (hz0 huT)
            · exact huT
          have hitB : x ∉ T → z ∉ T → b ∈ T := by
            intro hx0 hz0
            obtain ⟨u, hu⟩ := hinter T hT B hB
            obtain ⟨huT, huB⟩ := mem_inter.mp hu
            rw [hBeq] at huB
            simp only [mem_insert, mem_singleton] at huB
            rcases huB with rfl | rfl | rfl
            · exact False.elim (hx0 huT)
            · exact False.elim (hz0 huT)
            · exact huT
          have hitC : x ∉ T → y ∉ T → c ∈ T := by
            intro hx0 hy0
            obtain ⟨u, hu⟩ := hinter T hT C hC
            obtain ⟨huT, huC⟩ := mem_inter.mp hu
            rw [hCeq] at huC
            simp only [mem_insert, mem_singleton] at huC
            rcases huC with rfl | rfl | rfl
            · exact False.elim (hx0 huT)
            · exact False.elim (hy0 huT)
            · exact huT
          have hnone_xyz : x ∉ T ∧ y ∉ T ∧ z ∉ T := by
            by_cases hx0 : x ∈ T
            · have hy0 : y ∉ T := fun hy0 => hxyT ⟨hx0, hy0⟩
              have hz0 : z ∉ T := fun hz0 => hxzT ⟨hx0, hz0⟩
              have haT : a ∈ T := hitA hy0 hz0
              exact False.elim (hTT.2.2 x hx0 a haT hcr_xa)
            · by_cases hy0 : y ∈ T
              · have hz0 : z ∉ T := fun hz0 => hyzT ⟨hy0, hz0⟩
                have hbT : b ∈ T := hitB hx0 hz0
                exact False.elim (hTT.2.2 y hy0 b hbT hcr_yb)
              · by_cases hz0 : z ∈ T
                · have hcT : c ∈ T := hitC hx0 hy0
                  exact False.elim (hTT.2.2 z hz0 c hcT hcr_zc)
                · exact ⟨hx0, hy0, hz0⟩
          have haT : a ∈ T := hitA hnone_xyz.2.1 hnone_xyz.2.2
          have hbT : b ∈ T := hitB hnone_xyz.1 hnone_xyz.2.2
          have hcT : c ∈ T := hitC hnone_xyz.1 hnone_xyz.2.1
          symm
          apply eq_of_subset_of_card_le
          · intro u hu
            simp only [Tdual, mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · simp [Tdual, card_insert_of_notMem, hab_ne, hac_ne, hbc_ne, hTT.1]
  have hnot_both : ¬ (Tstar ∈ S ∧ Tdual ∈ S) := by
    rintro ⟨hs1, hs2⟩
    obtain ⟨u, hu⟩ := hinter Tstar hs1 Tdual hs2
    obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
    simp only [Tstar, Tdual, mem_insert, mem_singleton] at hu1 hu2
    rcases hu2 with rfl | rfl | rfl
    · rcases hu1 with h | h | h
      · exact hax h
      · exact hay h
      · exact haz h
    · rcases hu1 with h | h | h
      · exact hbx h
      · exact hby h
      · exact hbz h
    · rcases hu1 with h | h | h
      · exact hcx h
      · exact hcy h
      · exact hcz h
  have hcard4 : S.card ≤ 4 := by
    by_cases hdS : Tdual ∈ S
    · have hsS : Tstar ∉ S := fun hs => hnot_both ⟨hs, hdS⟩
      have hsub : S ⊆ ({Tdual, A, B, C} : Finset (Finset (ℕ × ℕ))) := by
        intro T hT
        rcases hclassify T hT with h4 | rfl
        · simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact False.elim (hsS hT)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · simp
      refine (card_le_card hsub).trans ?_
      calc
        ({Tdual, A, B, C} : Finset (Finset (ℕ × ℕ))).card ≤ ({A, B, C} : Finset _).card + 1 :=
          card_insert_le _ _
        _ ≤ ({B, C} : Finset _).card + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ ≤ ({C} : Finset _).card + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ = 4 := by simp
    · have hsub : S ⊆ ({Tstar, A, B, C} : Finset (Finset (ℕ × ℕ))) := by
        intro T hT
        rcases hclassify T hT with h4 | rfl
        · exact h4
        · exact False.elim (hdS hT)
      refine (card_le_card hsub).trans ?_
      calc
        ({Tstar, A, B, C} : Finset (Finset (ℕ × ℕ))).card ≤ ({A, B, C} : Finset _).card + 1 :=
          card_insert_le _ _
        _ ≤ ({B, C} : Finset _).card + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ ≤ ({C} : Finset _).card + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ = 4 := by simp
  have hc3 : (3 + 1) * catalan 3 = Nat.centralBinom 3 := succ_mul_catalan_eq_centralBinom 3
  have hcb3 : Nat.centralBinom 3 = 20 := by decide
  rw [show 6 - 3 = 3 by omega]
  omega

/-- Every intersecting family of triangulations of an `n`-gon (`n ≥ 4`) extends to a maximal
intersecting family. -/
private lemma extend_to_maximal {n : ℕ} (hn : 4 ≤ n) {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation n T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    ∃ M : Finset (Finset (ℕ × ℕ)), S ⊆ M ∧
      (∀ T ∈ M, IsTriangulation n T) ∧
      (∀ T ∈ M, ∀ U ∈ M, (T ∩ U).Nonempty) ∧
      (∀ T : Finset (ℕ × ℕ), IsTriangulation n T →
        (∀ U ∈ M, (T ∩ U).Nonempty) → T ∈ M) := by
  classical
  let U0 := ((range n) ×ˢ (range n)).powerset
  have hmemU0 : ∀ T : Finset (ℕ × ℕ), IsTriangulation n T → T ∈ U0 := by
    intro T hT
    apply mem_powerset.mpr
    intro d hd
    have hdiag := hT.2.1 d hd
    exact mem_product.mpr ⟨mem_range.mpr (hdiag.1.trans hdiag.2.1), mem_range.mpr hdiag.2.1⟩
  let F := U0.powerset.filter (fun M =>
    S ⊆ M ∧ (∀ T ∈ M, IsTriangulation n T) ∧ (∀ T ∈ M, ∀ U ∈ M, (T ∩ U).Nonempty))
  have hSF : S ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (fun T hT => hmemU0 T (hS T hT)), Subset.rfl, hS, hinter⟩
  obtain ⟨M, hMF, hmax⟩ := exists_max_image F card ⟨S, hSF⟩
  obtain ⟨hMU0, hSM, hM, hMM⟩ := mem_filter.mp hMF
  refine ⟨M, hSM, hM, hMM, ?_⟩
  intro T hT hTM
  by_contra hnot
  have hself : (T ∩ T).Nonempty := by
    rw [inter_self]
    exact card_pos.mp (by have := hT.1; omega)
  have hins : insert T M ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hmemU0 T hT, mem_powerset.mp hMU0⟩),
      hSM.trans (subset_insert _ _), ?_, ?_⟩
    · intro U hU
      rcases mem_insert.mp hU with rfl | hUM
      · exact hT
      · exact hM U hUM
    · intro U hU V hV
      rcases mem_insert.mp hU with rfl | hUM
      · rcases mem_insert.mp hV with rfl | hVM
        · exact hself
        · exact hTM V hVM
      · rcases mem_insert.mp hV with rfl | hVM
        · rw [inter_comm]
          exact hTM U hUM
        · exact hMM U hUM V hVM
  have hle := hmax (insert T M) hins
  rw [card_insert_of_notMem hnot] at hle
  omega

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_114646.main := by
  intro h1 h2 n hn S hS hinter
  by_cases hn7 : 7 ≤ n
  · obtain ⟨M, hSM, hM, hMM, hmax⟩ := extend_to_maximal hn hS hinter
    apply (card_le_card hSM).trans
    by_cases hstar : ∃ d : ℕ × ℕ, ∀ T ∈ M, d ∈ T
    · exact h1 n hn M hM hstar
    · exact h2 n hn7 M hM hMM hmax hstar
  · have hn_small : n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hn_small with rfl | rfl | rfl
    · exact h1 4 (by omega) S hS (four_has_common hS hinter)
    · exact h1 5 (by omega) S hS (five_has_common hS hinter)
    · by_cases hstar : ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T
      · exact h1 6 (by omega) S hS hstar
      · exact six_nontrivial_bound hS hinter hstar

end OMA.R_mo_114646_R3
