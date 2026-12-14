import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1

/-! Projective coordinates adapted to two pencils of four-point lines. -/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1

open scoped Classical

/-- The pivot pencils become coordinate fibers after division by the signed area. -/
def H1 : Prop :=
  ∀ (U C : Finset (Fin 3 → ℝ)),
    let canon := fun n : Fin 3 → ℝ =>
      n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))
    let B := fun n : Fin 3 → ℝ =>
      U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    (∀ n, canon n → (B n).card ≤ 4) →
    (∀ n ∈ C, canon n ∧ (B n).card = 4) →
    ∀ p ∈ U, ∀ q ∈ U, p ≠ q →
    let z := fun (u : Fin 3 → ℝ) (i : Fin 3) => u i / (1 - u 2) - p i / (1 - p 2)
    let g := fun u => z q 0 * z u 0 + z q 1 * z u 1
    let h := fun u => z q 0 * z u 1 - z q 1 * z u 0
    let T := U.filter (fun u => h u = 0)
    let f := fun u => (g u / h u, (g u - g q) / h u)
    let P := (U \ T).image f
    T.card ≤ 4 ∧ Set.InjOn f ↑(U \ T) ∧
    (∀ a : ℝ, (P.filter (fun v => v.1 = a)).card ≤ 3 ∧
      (P.filter (fun v => v.2 = a)).card ≤ 3) ∧
    ∀ u ∈ U \ T, ∀ n ∈ C, u ∈ B n →
      (p ∈ B n → (P.filter (fun v => v.1 = (f u).1)).card = 3) ∧
      (q ∈ B n → (P.filter (fun v => v.2 = (f u).2)).card = 3)

/-- Lines missing the exceptional set have distinct graph equations in the chart. -/
def H2 : Prop :=
  ∀ (U C : Finset (Fin 3 → ℝ)),
    let canon := fun n : Fin 3 → ℝ =>
      n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))
    let B := fun n : Fin 3 → ℝ =>
      U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    (∀ n, canon n → (B n).card ≤ 4) →
    (∀ n ∈ C, canon n ∧ (B n).card = 4) →
    ∀ p ∈ U, ∀ q ∈ U, p ≠ q →
    let z := fun (u : Fin 3 → ℝ) (i : Fin 3) => u i / (1 - u 2) - p i / (1 - p 2)
    let g := fun u => z q 0 * z u 0 + z q 1 * z u 1
    let h := fun u => z q 0 * z u 1 - z q 1 * z u 0
    let T := U.filter (fun u => h u = 0)
    let f := fun u => (g u / h u, (g u - g q) / h u)
    let P := (U \ T).image f
    let D := C.filter (fun n => Disjoint (B n) T)
    (∀ a b : ℝ, (P.filter (fun v => v.2 = a * v.1 + b)).card ≤ 4) ∧
    ∃ l : (Fin 3 → ℝ) → ℝ × ℝ, Set.InjOn l ↑D ∧
      ∀ n ∈ D, (B n).image f = P.filter (fun v => v.2 = (l n).1 * v.1 + (l n).2)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H2 := by
  classical
  intro ha hb U C
  dsimp only
  intro hs hc hr p hp q hq hpq
  obtain ⟨ht, hi, haxes, hfiber⟩ := ha U C hs hc hr p hp q hq hpq
  obtain ⟨hgraphs, l, hl, hline⟩ := hb U C hs hc hr p hp q hq hpq
  let B := fun n : Fin 3 → ℝ =>
    U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
  let z := fun (u : Fin 3 → ℝ) (i : Fin 3) => u i / (1 - u 2) - p i / (1 - p 2)
  let g := fun u => z q 0 * z u 0 + z q 1 * z u 1
  let h := fun u => z q 0 * z u 1 - z q 1 * z u 0
  let T := U.filter (fun u => h u = 0)
  let f := fun u => (g u / h u, (g u - g q) / h u)
  let P := (U \ T).image f
  let adj := fun x y => x ≠ y ∧ ∃ n ∈ C, x ∈ B n ∧ y ∈ B n
  let good := fun x => adj p x ∧ adj q x
  let K := C.filter (fun n => Disjoint (B n) T ∧ 2 ≤ ((B n).filter good).card)
  have hcard : P.card = (U \ T).card := Finset.card_image_of_injOn hi
  change T.card ≤ 4 at ht
  have hTU : T ⊆ U := Finset.filter_subset _ _
  have hsum := Finset.card_sdiff_add_card_eq_card hTU
  have hsub {n} (hn : n ∈ K) : n ∈ C.filter (fun m => Disjoint (B m) T) := by
    obtain ⟨hc', hd, _⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hc', hd⟩
  refine ⟨T, P, K.image l, ht, ?_, ?_, ?_, haxes, hgraphs, ?_⟩
  · omega
  · omega
  · exact (Finset.card_image_of_injOn (hl.mono (fun _ hn => hsub hn))).ge
  intro line hmem
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨hnC, hd, htwo⟩ := Finset.mem_filter.mp hn
  have hin {u} (hu : u ∈ B n) : u ∈ U \ T :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, Finset.disjoint_left.mp hd hu⟩
  rw [← hline n (hsub hn)]
  refine ⟨(Finset.card_image_of_injOn (hi.mono (fun _ hu => hin hu))).trans (hr n hnC).2, ?_⟩
  let W := (B n).filter good
  have hw : W.card = (W.image f).card :=
    (Finset.card_image_of_injOn (hi.mono (fun _ hu => hin (Finset.mem_filter.mp hu).1))).symm
  apply le_trans (htwo.trans_eq hw)
  apply Finset.card_le_card
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hun, ⟨_, m, hm, hpm, hum⟩, _, k, hk, hqk, huk⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hun,
    (hfiber u (hin hun) m hm hum).1 hpm, (hfiber u (hin hun) k hk huk).2 hqk⟩

end OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1
