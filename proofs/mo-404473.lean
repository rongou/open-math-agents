import OMAStatements.S_mo_404473

open OMA.S_mo_404473

namespace OMA.P_mo_404473

section General

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

lemma quantum_eq_homological (G : Pieces V) (δ q : ℤ) :
    quantum G δ q = homological G δ ((q - δ + 1) / 2) := by
  simp only [quantum, homological]
  refine iSup_congr fun h => ?_
  have hiff : q ≤ 2 * h + δ ↔ (q - δ + 1) / 2 ≤ h := by omega
  exact iSup_congr_Prop hiff fun _ => rfl

lemma compressedQuantum_eq_homological (G : Pieces V) (δ k : ℤ) :
    compressedQuantum G δ k = homological G δ (k - δ / 2) := by
  rw [compressedQuantum, quantum_eq_homological]
  have hk : (2 * k + δ % 2 - δ + 1) / 2 = k - δ / 2 := by omega
  rw [hk]

lemma homological_antitone (G : Pieces V) (δ : ℤ) : Antitone (homological G δ) := by
  intro p₁ p₂ hp
  simp only [homological]
  refine iSup₂_le fun h hh => ?_
  exact le_iSup₂ (f := fun h _ => G δ h) h (le_trans hp hh)

lemma homological_diff (G : Pieces V) (d : Differential V)
    (hG : ∀ δ h, G δ h ≤ (homological G (δ - 2) (h + 1)).comap d) (δ p : ℤ) :
    homological G δ p ≤ (homological G (δ - 2) (p + 1)).comap d := by
  simp only [homological]
  refine iSup₂_le fun h hh => ?_
  refine le_trans (hG δ h) (Submodule.comap_mono ?_)
  exact homological_antitone G (δ - 2) (by omega)

lemma isFiltered_homological (G : Pieces V) (d : Differential V)
    (hG : ∀ δ h, G δ h ≤ (homological G (δ - 2) (h + 1)).comap d) :
    IsFiltered d (homological G) := by
  refine ⟨homological_antitone G, fun δ p => ?_⟩
  refine le_trans (homological_diff G d hG δ p) (Submodule.comap_mono ?_)
  exact homological_antitone G (δ - 2) (by omega)

lemma isFiltered_quantum (G : Pieces V) (d : Differential V)
    (hG : ∀ δ h, G δ h ≤ (homological G (δ - 2) (h + 1)).comap d) :
    IsFiltered d (quantum G) := by
  refine ⟨fun δ q₁ q₂ hq => ?_, fun δ q => ?_⟩
  · simp only [quantum_eq_homological]
    exact homological_antitone G δ (by omega)
  · simp only [quantum_eq_homological]
    have h1 : (q - (δ - 2) + 1) / 2 = (q - δ + 1) / 2 + 1 := by omega
    rw [h1]
    exact homological_diff G d hG δ ((q - δ + 1) / 2)

lemma isFiltered_compressedQuantum (G : Pieces V) (d : Differential V)
    (hG : ∀ δ h, G δ h ≤ (homological G (δ - 2) (h + 1)).comap d) :
    IsFiltered d (compressedQuantum G) := by
  refine ⟨fun δ k₁ k₂ hk => ?_, fun δ k => ?_⟩
  · simp only [compressedQuantum_eq_homological]
    exact homological_antitone G δ (by omega)
  · simp only [compressedQuantum_eq_homological]
    have h1 : k - (δ - 2) / 2 = k - δ / 2 + 1 := by omega
    rw [h1]
    exact homological_diff G d hG δ (k - δ / 2)

lemma page_descends (F : Pieces V) (d : Differential V)
    (hd2 : ∀ x, d (d x) = 0) (δ p r : ℤ) :
    PageData.Descends d (page F d δ p r) (page F d (δ - 2) (p + r) r) := by
  constructor
  · intro x hx
    simp only [page] at hx ⊢
    refine ⟨hx.2, ?_⟩
    change d (d x) ∈ F (δ - 2 - 2) (p + r + r)
    rw [hd2 x]
    exact Submodule.zero_mem _
  · intro x hx
    simp only [page] at hx ⊢
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.mem_sup_right ?_
      have h1 : δ - 2 + 2 = δ := by omega
      have h2 : p + r - r + 1 = p + 1 := by omega
      rw [h1, h2]
      exact Submodule.mem_map_of_mem hy
    · rcases Submodule.mem_map.mp hz with ⟨w, _, rfl⟩
      change d (d w) ∈ (page F d (δ - 2) (p + r) r).boundaries
      rw [hd2 w]
      exact Submodule.zero_mem _

lemma page_sameDifferential_of_eq (d : Differential V) {A B A' B' : PageData V}
    (hA : A = A') (hB : B = B') (hd : PageData.Descends d A B) :
    PageData.SameDifferential d A B A' B' := by
  subst hA
  subst hB
  exact ⟨rfl, rfl, hd, hd, rfl⟩

lemma page_quantum_even_eq_homological (G : Pieces V) (d : Differential V) (δ p s : ℤ) :
    page (quantum G) d δ (2 * p + δ) (2 * s) = page (homological G) d δ p (s + 1) := by
  simp only [page, quantum_eq_homological]
  have e1 : (2 * p + δ - δ + 1) / 2 = p := by omega
  have e2 : (2 * p + δ + 2 * s - (δ - 2) + 1) / 2 = p + (s + 1) := by omega
  have e3 : (2 * p + δ + 1 - δ + 1) / 2 = p + 1 := by omega
  have e4 : (2 * p + δ - 2 * s + 1 - (δ + 2) + 1) / 2 = p - (s + 1) + 1 := by omega
  rw [e1, e2, e3, e4]

lemma page_quantum_odd_eq_even (G : Pieces V) (d : Differential V) (δ p s : ℤ) :
    page (quantum G) d δ (2 * p + δ) (2 * s - 1) =
      page (quantum G) d δ (2 * p + δ) (2 * s) := by
  simp only [page, quantum_eq_homological]
  have e1 : (2 * p + δ + (2 * s - 1) - (δ - 2) + 1) / 2 =
      (2 * p + δ + 2 * s - (δ - 2) + 1) / 2 := by omega
  have e2 : (2 * p + δ - (2 * s - 1) + 1 - (δ + 2) + 1) / 2 =
      (2 * p + δ - 2 * s + 1 - (δ + 2) + 1) / 2 := by omega
  rw [e1, e2]

lemma page_compressedQuantum_eq_homological (G : Pieces V) (d : Differential V) (δ p s : ℤ) :
    page (compressedQuantum G) d δ (p + δ / 2) s = page (homological G) d δ p (s + 1) := by
  simp only [page, compressedQuantum_eq_homological]
  have e1 : p + δ / 2 - δ / 2 = p := by omega
  have e2 : p + δ / 2 + s - (δ - 2) / 2 = p + (s + 1) := by omega
  have e3 : p + δ / 2 + 1 - δ / 2 = p + 1 := by omega
  have e4 : p + δ / 2 - s + 1 - (δ + 2) / 2 = p - (s + 1) + 1 := by omega
  rw [e1, e2, e3, e4]

lemma quantum_page_odd_boundaries_eq_cycles (G : Pieces V) (d : Differential V)
    (hd2 : ∀ x, d (d x) = 0) (δ q r : ℤ) (hq : (q - δ) % 2 = 1) :
    (page (quantum G) d δ q r).boundaries = (page (quantum G) d δ q r).cycles := by
  have hanti : quantum G δ (q + 1) ≤ quantum G δ q := by
    simp only [quantum_eq_homological]
    exact homological_antitone G δ (by omega)
  have hodd : quantum G δ (q + 1) = quantum G δ q := by
    simp only [quantum_eq_homological]
    have e1 : (q + 1 - δ + 1) / 2 = (q - δ + 1) / 2 := by omega
    rw [e1]
  apply le_antisymm
  · simp only [page]
    refine sup_le (inf_le_inf_right _ hanti) ?_
    refine Submodule.map_le_iff_le_comap.mpr ?_
    intro x hx
    refine ⟨hx.2, ?_⟩
    change d (d x) ∈ quantum G (δ - 2) (q + r)
    rw [hd2 x]
    exact Submodule.zero_mem _
  · simp only [page]
    rw [← hodd]
    exact le_sup_left

lemma generalComparison : GeneralComparison := by
  intro V _ _ G d hd2 hG H Q C
  refine ⟨isFiltered_homological G d hG, isFiltered_quantum G d hG,
    isFiltered_compressedQuantum G d hG, ?_, ?_⟩
  · intro δ p s _
    have hHdesc : PageData.Descends d (H δ p (s + 1)) (H (δ - 2) (p + s + 1) (s + 1)) := by
      simpa only [H, add_assoc] using page_descends (homological G) d hd2 δ p (s + 1)
    have hQeq1 : H δ p (s + 1) = Q δ (2 * p + δ) (2 * s) :=
      (page_quantum_even_eq_homological G d δ p s).symm
    have hQeq2 : H (δ - 2) (p + s + 1) (s + 1) = Q (δ - 2) (2 * p + δ + 2 * s) (2 * s) := by
      have e : 2 * p + δ + 2 * s = 2 * (p + s + 1) + (δ - 2) := by omega
      rw [e]
      exact (page_quantum_even_eq_homological G d (δ - 2) (p + s + 1) s).symm
    have hCeq1 : H δ p (s + 1) = C δ (p + δ / 2) s :=
      (page_compressedQuantum_eq_homological G d δ p s).symm
    have hCeq2 : H (δ - 2) (p + s + 1) (s + 1) = C (δ - 2) (p + δ / 2 + s) s := by
      have e : p + δ / 2 + s = p + s + 1 + (δ - 2) / 2 := by omega
      rw [e]
      exact (page_compressedQuantum_eq_homological G d (δ - 2) (p + s + 1) s).symm
    refine ⟨page_sameDifferential_of_eq d hQeq1 hQeq2 hHdesc,
      page_quantum_odd_eq_even G d δ p s, ?_,
      page_sameDifferential_of_eq d hCeq1 hCeq2 hHdesc⟩
    · refine ⟨page_descends (quantum G) d hd2 δ (2 * p + δ) (2 * s - 1), ?_⟩
      have hbd : (Q (δ - 2) (2 * p + δ + (2 * s - 1)) (2 * s - 1)).boundaries =
          (Q (δ - 2) (2 * p + δ + (2 * s - 1)) (2 * s - 1)).cycles := by
        apply quantum_page_odd_boundaries_eq_cycles G d hd2
        omega
      apply LinearMap.ext
      intro z
      rw [LinearMap.zero_apply]
      refine Quotient.ind' (fun y => ?_) (PageData.differential _ z)
      change Submodule.Quotient.mk y = (0 : (Q (δ - 2) (2 * p + δ + (2 * s - 1)) (2 * s - 1)).Page)
      rw [Submodule.Quotient.mk_eq_zero]
      change (y : V) ∈ (Q (δ - 2) (2 * p + δ + (2 * s - 1)) (2 * s - 1)).boundaries
      rw [hbd]
      exact y.property
  · intro δ q r _ hq
    exact quantum_page_odd_boundaries_eq_cycles G d hd2 δ q r hq

end General

section Torus

def circlesChunk0 (I : ℕ) : List (List ℕ) :=
  if I.testBit 3 then
    if I.testBit 2 then
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,31,28,25,22,23,26,29,32,35,2,5,8,7,4,3,6,9,12,13,10,11,14,17,20,19,16,15,18,21,24,27,30,33]]
        else
          [[0,3,6,9,12,13,10,11,14,17,20,19,16,15,18,21,24,27,30,33],[1,4,7,8,5,2,35,32,29,26,23,22,25,28,31,34]]
      else
        if I.testBit 0 then
          [[0,1,34,31,28,25,22,23,26,29,32,35,2,5,8,11,14,17,20,19,16,15,18,21,24,27,30,33],[3,4,7,10,13,12,9,6]]
        else
          [[0,3,6,9,12,13,10,7,4,1,34,31,28,25,22,23,26,29,32,35,2,5,8,11,14,17,20,19,16,15,18,21,24,27,30,33]]
    else
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,31,28,25,22,23,26,29,32,35,2,5,8,7,4,3,6,9,12,15,18,21,24,27,30,33],[10,11,14,17,20,19,16,13]]
        else
          [[0,3,6,9,12,15,18,21,24,27,30,33],[1,4,7,8,5,2,35,32,29,26,23,22,25,28,31,34],[10,11,14,17,20,19,16,13]]
      else
        if I.testBit 0 then
          [[0,1,34,31,28,25,22,23,26,29,32,35,2,5,8,11,14,17,20,19,16,13,10,7,4,3,6,9,12,15,18,21,24,27,30,33]]
        else
          [[0,3,6,9,12,15,18,21,24,27,30,33],[1,4,7,10,13,16,19,20,17,14,11,8,5,2,35,32,29,26,23,22,25,28,31,34]]
  else
    if I.testBit 2 then
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,31,28,25,22,19,16,15,18,21,24,27,30,33],[2,5,8,7,4,3,6,9,12,13,10,11,14,17,20,23,26,29,32,35]]
        else
          [[0,3,6,9,12,13,10,11,14,17,20,23,26,29,32,35,2,5,8,7,4,1,34,31,28,25,22,19,16,15,18,21,24,27,30,33]]
      else
        if I.testBit 0 then
          [[0,1,34,31,28,25,22,19,16,15,18,21,24,27,30,33],[2,5,8,11,14,17,20,23,26,29,32,35],[3,4,7,10,13,12,9,6]]
        else
          [[0,3,6,9,12,13,10,7,4,1,34,31,28,25,22,19,16,15,18,21,24,27,30,33],[2,5,8,11,14,17,20,23,26,29,32,35]]
    else
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,31,28,25,22,19,16,13,10,11,14,17,20,23,26,29,32,35,2,5,8,7,4,3,6,9,12,15,18,21,24,27,30,33]]
        else
          [[0,3,6,9,12,15,18,21,24,27,30,33],[1,4,7,8,5,2,35,32,29,26,23,20,17,14,11,10,13,16,19,22,25,28,31,34]]
      else
        if I.testBit 0 then
          [[0,1,34,31,28,25,22,19,16,13,10,7,4,3,6,9,12,15,18,21,24,27,30,33],[2,5,8,11,14,17,20,23,26,29,32,35]]
        else
          [[0,3,6,9,12,15,18,21,24,27,30,33],[1,4,7,10,13,16,19,22,25,28,31,34],[2,5,8,11,14,17,20,23,26,29,32,35]]

def circlesChunk1 (I : ℕ) : List (List ℕ) :=
  if I.testBit 3 then
    if I.testBit 2 then
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,31,28,27,30,33],[2,5,8,7,4,3,6,9,12,13,10,11,14,17,20,19,16,15,18,21,24,25,22,23,26,29,32,35]]
        else
          [[0,3,6,9,12,13,10,11,14,17,20,19,16,15,18,21,24,25,22,23,26,29,32,35,2,5,8,7,4,1,34,31,28,27,30,33]]
      else
        if I.testBit 0 then
          [[0,1,34,31,28,27,30,33],[2,5,8,11,14,17,20,19,16,15,18,21,24,25,22,23,26,29,32,35],[3,4,7,10,13,12,9,6]]
        else
          [[0,3,6,9,12,13,10,7,4,1,34,31,28,27,30,33],[2,5,8,11,14,17,20,19,16,15,18,21,24,25,22,23,26,29,32,35]]
    else
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,31,28,27,30,33],[2,5,8,7,4,3,6,9,12,15,18,21,24,25,22,23,26,29,32,35],[10,11,14,17,20,19,16,13]]
        else
          [[0,3,6,9,12,15,18,21,24,25,22,23,26,29,32,35,2,5,8,7,4,1,34,31,28,27,30,33],[10,11,14,17,20,19,16,13]]
      else
        if I.testBit 0 then
          [[0,1,34,31,28,27,30,33],[2,5,8,11,14,17,20,19,16,13,10,7,4,3,6,9,12,15,18,21,24,25,22,23,26,29,32,35]]
        else
          [[0,3,6,9,12,15,18,21,24,25,22,23,26,29,32,35,2,5,8,11,14,17,20,19,16,13,10,7,4,1,34,31,28,27,30,33]]
  else
    if I.testBit 2 then
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,31,28,27,30,33],[2,5,8,7,4,3,6,9,12,13,10,11,14,17,20,23,26,29,32,35],[15,16,19,22,25,24,21,18]]
        else
          [[0,3,6,9,12,13,10,11,14,17,20,23,26,29,32,35,2,5,8,7,4,1,34,31,28,27,30,33],[15,16,19,22,25,24,21,18]]
      else
        if I.testBit 0 then
          [[0,1,34,31,28,27,30,33],[2,5,8,11,14,17,20,23,26,29,32,35],[3,4,7,10,13,12,9,6],[15,16,19,22,25,24,21,18]]
        else
          [[0,3,6,9,12,13,10,7,4,1,34,31,28,27,30,33],[2,5,8,11,14,17,20,23,26,29,32,35],[15,16,19,22,25,24,21,18]]
    else
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,31,28,27,30,33],[2,5,8,7,4,3,6,9,12,15,18,21,24,25,22,19,16,13,10,11,14,17,20,23,26,29,32,35]]
        else
          [[0,3,6,9,12,15,18,21,24,25,22,19,16,13,10,11,14,17,20,23,26,29,32,35,2,5,8,7,4,1,34,31,28,27,30,33]]
      else
        if I.testBit 0 then
          [[0,1,34,31,28,27,30,33],[2,5,8,11,14,17,20,23,26,29,32,35],[3,4,7,10,13,16,19,22,25,24,21,18,15,12,9,6]]
        else
          [[0,3,6,9,12,15,18,21,24,25,22,19,16,13,10,7,4,1,34,31,28,27,30,33],[2,5,8,11,14,17,20,23,26,29,32,35]]

def circlesChunk2 (I : ℕ) : List (List ℕ) :=
  if I.testBit 3 then
    if I.testBit 2 then
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,7,4,3,6,9,12,13,10,11,14,17,20,19,16,15,18,21,24,27,30,33],[22,23,26,29,32,31,28,25]]
        else
          [[0,3,6,9,12,13,10,11,14,17,20,19,16,15,18,21,24,27,30,33],[1,4,7,8,5,2,35,34],[22,23,26,29,32,31,28,25]]
      else
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,11,14,17,20,19,16,15,18,21,24,27,30,33],[3,4,7,10,13,12,9,6],[22,23,26,29,32,31,28,25]]
        else
          [[0,3,6,9,12,13,10,7,4,1,34,35,2,5,8,11,14,17,20,19,16,15,18,21,24,27,30,33],[22,23,26,29,32,31,28,25]]
    else
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,7,4,3,6,9,12,15,18,21,24,27,30,33],[10,11,14,17,20,19,16,13],[22,23,26,29,32,31,28,25]]
        else
          [[0,3,6,9,12,15,18,21,24,27,30,33],[1,4,7,8,5,2,35,34],[10,11,14,17,20,19,16,13],[22,23,26,29,32,31,28,25]]
      else
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,11,14,17,20,19,16,13,10,7,4,3,6,9,12,15,18,21,24,27,30,33],[22,23,26,29,32,31,28,25]]
        else
          [[0,3,6,9,12,15,18,21,24,27,30,33],[1,4,7,10,13,16,19,20,17,14,11,8,5,2,35,34],[22,23,26,29,32,31,28,25]]
  else
    if I.testBit 2 then
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,7,4,3,6,9,12,13,10,11,14,17,20,23,26,29,32,31,28,25,22,19,16,15,18,21,24,27,30,33]]
        else
          [[0,3,6,9,12,13,10,11,14,17,20,23,26,29,32,31,28,25,22,19,16,15,18,21,24,27,30,33],[1,4,7,8,5,2,35,34]]
      else
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,11,14,17,20,23,26,29,32,31,28,25,22,19,16,15,18,21,24,27,30,33],[3,4,7,10,13,12,9,6]]
        else
          [[0,3,6,9,12,13,10,7,4,1,34,35,2,5,8,11,14,17,20,23,26,29,32,31,28,25,22,19,16,15,18,21,24,27,30,33]]
    else
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,7,4,3,6,9,12,15,18,21,24,27,30,33],[10,11,14,17,20,23,26,29,32,31,28,25,22,19,16,13]]
        else
          [[0,3,6,9,12,15,18,21,24,27,30,33],[1,4,7,8,5,2,35,34],[10,11,14,17,20,23,26,29,32,31,28,25,22,19,16,13]]
      else
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,11,14,17,20,23,26,29,32,31,28,25,22,19,16,13,10,7,4,3,6,9,12,15,18,21,24,27,30,33]]
        else
          [[0,3,6,9,12,15,18,21,24,27,30,33],[1,4,7,10,13,16,19,22,25,28,31,32,29,26,23,20,17,14,11,8,5,2,35,34]]

def circlesChunk3 (I : ℕ) : List (List ℕ) :=
  if I.testBit 3 then
    if I.testBit 2 then
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,7,4,3,6,9,12,13,10,11,14,17,20,19,16,15,18,21,24,25,22,23,26,29,32,31,28,27,30,33]]
        else
          [[0,3,6,9,12,13,10,11,14,17,20,19,16,15,18,21,24,25,22,23,26,29,32,31,28,27,30,33],[1,4,7,8,5,2,35,34]]
      else
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,11,14,17,20,19,16,15,18,21,24,25,22,23,26,29,32,31,28,27,30,33],[3,4,7,10,13,12,9,6]]
        else
          [[0,3,6,9,12,13,10,7,4,1,34,35,2,5,8,11,14,17,20,19,16,15,18,21,24,25,22,23,26,29,32,31,28,27,30,33]]
    else
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,7,4,3,6,9,12,15,18,21,24,25,22,23,26,29,32,31,28,27,30,33],[10,11,14,17,20,19,16,13]]
        else
          [[0,3,6,9,12,15,18,21,24,25,22,23,26,29,32,31,28,27,30,33],[1,4,7,8,5,2,35,34],[10,11,14,17,20,19,16,13]]
      else
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,11,14,17,20,19,16,13,10,7,4,3,6,9,12,15,18,21,24,25,22,23,26,29,32,31,28,27,30,33]]
        else
          [[0,3,6,9,12,15,18,21,24,25,22,23,26,29,32,31,28,27,30,33],[1,4,7,10,13,16,19,20,17,14,11,8,5,2,35,34]]
  else
    if I.testBit 2 then
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,7,4,3,6,9,12,13,10,11,14,17,20,23,26,29,32,31,28,27,30,33],[15,16,19,22,25,24,21,18]]
        else
          [[0,3,6,9,12,13,10,11,14,17,20,23,26,29,32,31,28,27,30,33],[1,4,7,8,5,2,35,34],[15,16,19,22,25,24,21,18]]
      else
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,11,14,17,20,23,26,29,32,31,28,27,30,33],[3,4,7,10,13,12,9,6],[15,16,19,22,25,24,21,18]]
        else
          [[0,3,6,9,12,13,10,7,4,1,34,35,2,5,8,11,14,17,20,23,26,29,32,31,28,27,30,33],[15,16,19,22,25,24,21,18]]
    else
      if I.testBit 1 then
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,7,4,3,6,9,12,15,18,21,24,25,22,19,16,13,10,11,14,17,20,23,26,29,32,31,28,27,30,33]]
        else
          [[0,3,6,9,12,15,18,21,24,25,22,19,16,13,10,11,14,17,20,23,26,29,32,31,28,27,30,33],[1,4,7,8,5,2,35,34]]
      else
        if I.testBit 0 then
          [[0,1,34,35,2,5,8,11,14,17,20,23,26,29,32,31,28,27,30,33],[3,4,7,10,13,16,19,22,25,24,21,18,15,12,9,6]]
        else
          [[0,3,6,9,12,15,18,21,24,25,22,19,16,13,10,7,4,1,34,35,2,5,8,11,14,17,20,23,26,29,32,31,28,27,30,33]]

def circlesTree (I : ℕ) : List (List ℕ) :=
  if I.testBit 5 then
    if I.testBit 4 then circlesChunk3 I else circlesChunk2 I
  else
    if I.testBit 4 then circlesChunk1 I else circlesChunk0 I

def list51 : List (Fin 64 × Fin 16) := [(1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 2), (8, 1), (8, 2), (16, 1), (16, 2), (32, 1), (32, 2)]
def list32 : List (Fin 64 × Fin 16) := [(3, 1), (5, 3), (5, 5), (5, 6), (6, 1), (9, 1), (10, 3), (10, 5), (10, 6), (12, 1), (17, 3), (17, 5), (17, 6), (18, 1), (20, 3), (20, 5), (20, 6), (24, 1), (33, 1), (34, 3), (34, 5), (34, 6), (36, 1), (40, 3), (40, 5), (40, 6), (48, 1)]
def list33 : List (Fin 64 × Fin 16) := [(7, 1), (7, 2), (11, 1), (11, 2), (13, 1), (13, 2), (14, 1), (14, 2), (19, 1), (19, 2), (21, 3), (21, 5), (21, 6), (21, 9), (21, 10), (21, 12), (22, 1), (22, 2), (25, 1), (25, 2), (26, 1), (26, 2), (28, 1), (28, 2), (35, 1), (35, 2), (37, 1), (37, 2), (38, 1), (38, 2), (41, 1), (41, 2), (42, 3), (42, 5), (42, 6), (42, 9), (42, 10), (42, 12), (44, 1), (44, 2), (49, 1), (49, 2), (50, 1), (50, 2), (52, 1), (52, 2), (56, 1), (56, 2)]
def list13 : List (Fin 64 × Fin 16) := [(7, 3), (11, 3), (13, 3), (14, 3), (19, 3), (21, 7), (21, 11), (21, 13), (21, 14), (22, 3), (25, 3), (26, 3), (28, 3), (35, 3), (37, 3), (38, 3), (41, 3), (42, 7), (42, 11), (42, 13), (42, 14), (44, 3), (49, 3), (50, 3), (52, 3), (56, 3)]
def list14 : List (Fin 64 × Fin 16) := [(15, 1), (23, 3), (23, 5), (23, 6), (27, 3), (27, 5), (27, 6), (29, 3), (29, 5), (29, 6), (30, 1), (39, 1), (43, 3), (43, 5), (43, 6), (45, 3), (45, 5), (45, 6), (46, 3), (46, 5), (46, 6), (51, 1), (53, 3), (53, 5), (53, 6), (54, 3), (54, 5), (54, 6), (57, 1), (58, 3), (58, 5), (58, 6), (60, 1)]
def repMask : ℕ := 9585795
def wMask : ℕ := 25165824
def xiMask : ℕ := 180552426
def LRows : List ℕ := [8192, 393487, 16640, 256, 417806, 65536, 188430, 319502, 376844, 81924, 393551, 4194304, 0, 4596063, 393327, 4211072, 0, 4654415, 0, 450574, 0, 0, 0, 0, 0, 0, 0]
def RRows : List ℕ := [266240, 4096, 26214400, 2097152, 4259840, 65536, 16777216, 33554432, 67108864, 0, 0, 0]
def M32_13Rows : List ℕ := [23, 417, 556, 848, 11265, 17416, 66562, 34820, 69640, 106512, 134176, 139648, 180736, 3407873, 4456460, 6815760, 50593824, 8913024, 17301568, 17825920, 35651840, 54526464, 67377152, 69738496, 71401472, 109182976]
def M51_32Rows : List ℕ := [15, 34, 17, 34, 60, 195, 68, 68, 136, 240, 514, 257, 514, 780, 544, 272, 544, 960, 3075, 1028, 1028, 2056, 3120, 1088, 1088, 2176, 3840]

def circlesFast (I : ℕ) : List (List ℕ) :=
  if I < 64 then circlesTree I else TorusLink.circles I

lemma circles_eq_tree : ∀ I : Fin 64, TorusLink.circles I.val = circlesTree I.val := by
  decide

lemma circles_eq_fast : TorusLink.circles = circlesFast := by
  funext I
  by_cases h : I < 64
  · simp only [circlesFast, h, ↓reduceIte]
    exact circles_eq_tree ⟨I, h⟩
  · simp [circlesFast, h]

def quantumDegreeFast (a : TorusLink.Label) : ℤ :=
  6 + (TorusLink.height a.1 : ℤ) + (circlesFast a.1).length -
    2 * (((List.range 4).filter a.2.testBit).length : ℤ)

def validFast (a : TorusLink.Label) : Bool := decide (a.2 < 2 ^ (circlesFast a.1).length)

def deltaFast (I m : ℕ) : ℤ := quantumDegreeFast (I, m) - 2 * (TorusLink.height I : ℤ)

def edgeFast (a : TorusLink.Label) (row : ℕ) : List TorusLink.Label :=
  let J := a.1 + 2 ^ row
  let src := circlesFast a.1
  let tgt := circlesFast J
  let input := TorusLink.active src (TorusLink.ports row)
  let output := TorusLink.active tgt (TorusLink.ports row)
  let marked := (input.filter a.2.testBit).length
  let passive := TorusLink.passiveMask src tgt [row] a.2
  let outputs :=
    if input.length == 2 then
      if marked == 0 then [0] else if marked == 1 then [TorusLink.mask output] else []
    else if marked == 0 then output.map (fun i => 2 ^ i) else [TorusLink.mask output]
  outputs.map fun m => (J, passive + m)

def squareFast (a : TorusLink.Label) (i j : ℕ) : List TorusLink.Label :=
  let J := a.1 + 2 ^ i + 2 ^ j
  let src := circlesFast a.1
  let tgt := circlesFast J
  let input := TorusLink.active src (TorusLink.ports i ++ TorusLink.ports j)
  let output := TorusLink.active tgt (TorusLink.ports i ++ TorusLink.ports j)
  let marked := input.filter a.2.testBit
  let passive := TorusLink.passiveMask src tgt [i, j] a.2
  let central := (TorusLink.active tgt (TorusLink.ports i)).filter
    (TorusLink.active tgt (TorusLink.ports j)).contains
  let a₀ := TorusLink.endpoint src i false
  let a₁ := TorusLink.endpoint src i true
  let b₀ := TorusLink.endpoint src j false
  let b₁ := TorusLink.endpoint src j true
  let results :=
    match input.length with
    | 3 =>
      if (a₀.circle == b₀.circle && marked == input.filter (· != a₀.circle)) ||
         (a₁.circle == b₁.circle && marked == input.filter (· != a₁.circle))
      then [TorusLink.mask output] else []
    | 2 =>
      let aLoop := a₀.circle == a₁.circle
      let bLoop := b₀.circle == b₁.circle
      if !aLoop && !bLoop then
        if a₀.circle == b₀.circle then
          if marked.isEmpty then [0] else []
        else if marked == input then [TorusLink.mask output] else []
      else if aLoop != bLoop then
        let (tail, head, u, v) :=
          if aLoop then (a₀, a₁, b₀, b₁) else (b₀, b₁, a₀, a₁)
        let outwards := u.circle == tail.circle
        let join := if outwards then u else v
        let inInterval := TorusLink.between tail.position join.position head.position
        if (inInterval == tail.rightSide) == outwards &&
           marked == input.filter (· != tail.circle) then
          central.map (fun c => 2 ^ c)
        else []
      else []
    | 1 =>
      let tailInside := TorusLink.between a₀.position b₀.position a₁.position
      let headInside := TorusLink.between a₀.position b₁.position a₁.position
      if tailInside != headInside then
        if tailInside == a₀.rightSide then
          if marked.isEmpty then [0] else [TorusLink.mask output]
        else []
      else
        let tailsSeparate :=
          TorusLink.between a₀.position a₁.position b₀.position !=
            TorusLink.between a₀.position b₁.position b₀.position
        if (tailsSeparate == (a₀.rightSide == b₀.rightSide)) && marked.isEmpty then
          central.map (fun c => 2 ^ c)
        else []
    | _ => []
  results.map fun m => (J, passive + m)

def coeffBool (k : ℕ) (a b : TorusLink.Label) : Bool :=
  let rows := (List.range 6).filter fun i => b.1.testBit i && !a.1.testBit i
  let output :=
    match k, rows with
    | 1, [i] => edgeFast a i
    | 2, [i, j] => squareFast a i j
    | _, _ => []
  output.contains b

lemma quantumDegreeFast_eq : quantumDegreeFast = TorusLink.quantumDegree := by
  funext a
  unfold quantumDegreeFast TorusLink.quantumDegree
  simp_rw [circles_eq_fast]

lemma validFast_eq : validFast = TorusLink.valid := by
  funext a
  unfold validFast TorusLink.valid
  simp_rw [circles_eq_fast]

lemma deltaFast_eq (a : TorusLink.Generator) :
    deltaFast a.val.1.val a.val.2.val = TorusLink.delta a := by
  simp only [deltaFast, TorusLink.delta, TorusLink.h, TorusLink.label, quantumDegreeFast_eq]

lemma edgeFast_eq : edgeFast = TorusLink.edge := by
  funext x r
  unfold edgeFast TorusLink.edge
  simp_rw [circles_eq_fast]

lemma squareFast_eq : squareFast = TorusLink.square := by
  funext x i j
  unfold squareFast TorusLink.square
  simp_rw [circles_eq_fast]
  rcases (TorusLink.active (circlesFast x.1) (TorusLink.ports i ++ TorusLink.ports j)).length with
    _ | _ | _ | _ <;> rfl

lemma coeffBool_eq (k : ℕ) (a b : TorusLink.Label) :
    (if coeffBool k a b then (1 : ZMod 2) else 0) = TorusLink.coefficient k a b := by
  unfold coeffBool TorusLink.coefficient
  rw [edgeFast_eq, squareFast_eq]
  dsimp only
  rfl

def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

lemma b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

def dotBool : ℕ → (ℕ → Bool) → (ℕ → Bool) → Bool
  | 0, _, _ => false
  | n + 1, f, g => xor (dotBool n f g) (f n && g n)

lemma dotBool_eq_sum (n : ℕ) (f g : ℕ → Bool) :
    b2z (dotBool n f g) = ∑ i : Fin n, b2z (f i.val) * b2z (g i.val) := by
  induction n with
  | zero => simp [dotBool, b2z]
  | succ n ih =>
    rw [dotBool, b2z_xor, b2z_and, ih, Fin.sum_univ_castSucc]
    rfl

def bitAt (m i : ℕ) : Bool := m.testBit i

def matBit (rows : List ℕ) (r c : ℕ) : Bool := (rows.getD r 0).testBit c

def rawGet (xs : List (Fin 64 × Fin 16)) (i : ℕ) : Fin 64 × Fin 16 := xs.getD i (0, 0)

def rawLabel (xs : List (Fin 64 × Fin 16)) (i : ℕ) : TorusLink.Label :=
  let p := rawGet xs i
  (p.1.val, p.2.val)

lemma list51_valid : ∀ i : Fin 12, TorusLink.valid (rawLabel list51 i.val) = true := by
  rw [← validFast_eq]; decide
lemma list32_valid : ∀ i : Fin 27, TorusLink.valid (rawLabel list32 i.val) = true := by
  rw [← validFast_eq]; decide
lemma list33_valid : ∀ i : Fin 48, TorusLink.valid (rawLabel list33 i.val) = true := by
  rw [← validFast_eq]; decide
lemma list13_valid : ∀ i : Fin 26, TorusLink.valid (rawLabel list13 i.val) = true := by
  rw [← validFast_eq]; decide
lemma list14_valid : ∀ i : Fin 33, TorusLink.valid (rawLabel list14 i.val) = true := by
  rw [← validFast_eq]; decide

def g51 (i : Fin 12) : TorusLink.Generator := ⟨rawGet list51 i.val, list51_valid i⟩
def g32 (i : Fin 27) : TorusLink.Generator := ⟨rawGet list32 i.val, list32_valid i⟩
def g33 (i : Fin 48) : TorusLink.Generator := ⟨rawGet list33 i.val, list33_valid i⟩
def g13 (i : Fin 26) : TorusLink.Generator := ⟨rawGet list13 i.val, list13_valid i⟩
def g14 (i : Fin 33) : TorusLink.Generator := ⟨rawGet list14 i.val, list14_valid i⟩

lemma label_g51 (i : Fin 12) : TorusLink.label (g51 i) = rawLabel list51 i.val := rfl
lemma label_g32 (i : Fin 27) : TorusLink.label (g32 i) = rawLabel list32 i.val := rfl
lemma label_g33 (i : Fin 48) : TorusLink.label (g33 i) = rawLabel list33 i.val := rfl
lemma label_g13 (i : Fin 26) : TorusLink.label (g13 i) = rawLabel list13 i.val := rfl
lemma label_g14 (i : Fin 33) : TorusLink.label (g14 i) = rawLabel list14 i.val := rfl

lemma g51_inj : Function.Injective g51 := by
  intro i j hij
  have : rawGet list51 i.val = rawGet list51 j.val := congrArg Subtype.val hij
  revert i j this; decide

lemma g32_inj : Function.Injective g32 := by
  intro i j hij
  have : rawGet list32 i.val = rawGet list32 j.val := congrArg Subtype.val hij
  revert i j this; decide

lemma g33_inj : Function.Injective g33 := by
  intro i j hij
  have : rawGet list33 i.val = rawGet list33 j.val := congrArg Subtype.val hij
  revert i j this; decide

lemma exists_rawGet_of_contains {n : ℕ} (xs : List (Fin 64 × Fin 16)) (hlen : xs.length = n)
    (p : Fin 64 × Fin 16) (hc : xs.contains p = true) :
    ∃ i : Fin n, rawGet xs i.val = p := by
  have hmem : p ∈ xs := List.mem_of_elem_eq_true hc
  rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
  refine ⟨⟨k, hlen ▸ hk⟩, ?_⟩
  simp [rawGet, List.getD_eq_getElem?_getD, hk]

lemma g51_mem : ∀ a : TorusLink.Generator,
    (TorusLink.delta a = 5 ∧ TorusLink.h a = 1) ↔ ∃ i : Fin 12, g51 i = a := by
  intro a
  constructor
  · rintro ⟨hd, hh⟩
    rw [← deltaFast_eq] at hd
    have hc : ∀ p : Fin 64 × Fin 16, validFast (p.1.val, p.2.val) = true →
        deltaFast p.1.val p.2.val = 5 → (TorusLink.height p.1.val : ℤ) = 1 →
        list51.contains p = true := by decide +kernel
    have hv : validFast (a.val.1.val, a.val.2.val) = true := by
      rw [validFast_eq]; exact a.property
    rcases exists_rawGet_of_contains list51 rfl a.val (hc a.val hv hd hh) with ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  · rintro ⟨i, rfl⟩
    rw [← deltaFast_eq]
    have hc : ∀ j : Fin 12, deltaFast (rawGet list51 j.val).1.val (rawGet list51 j.val).2.val = 5 ∧
        (TorusLink.height (rawGet list51 j.val).1.val : ℤ) = 1 := by decide
    exact hc i

lemma g32_mem : ∀ a : TorusLink.Generator,
    (TorusLink.delta a = 3 ∧ TorusLink.h a = 2) ↔ ∃ i : Fin 27, g32 i = a := by
  intro a
  constructor
  · rintro ⟨hd, hh⟩
    rw [← deltaFast_eq] at hd
    have hc : ∀ p : Fin 64 × Fin 16, validFast (p.1.val, p.2.val) = true →
        deltaFast p.1.val p.2.val = 3 → (TorusLink.height p.1.val : ℤ) = 2 →
        list32.contains p = true := by decide +kernel
    have hv : validFast (a.val.1.val, a.val.2.val) = true := by
      rw [validFast_eq]; exact a.property
    rcases exists_rawGet_of_contains list32 rfl a.val (hc a.val hv hd hh) with ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  · rintro ⟨i, rfl⟩
    rw [← deltaFast_eq]
    have hc : ∀ j : Fin 27, deltaFast (rawGet list32 j.val).1.val (rawGet list32 j.val).2.val = 3 ∧
        (TorusLink.height (rawGet list32 j.val).1.val : ℤ) = 2 := by decide
    exact hc i

lemma g33_mem : ∀ a : TorusLink.Generator,
    (TorusLink.delta a = 3 ∧ TorusLink.h a = 3) ↔ ∃ i : Fin 48, g33 i = a := by
  intro a
  constructor
  · rintro ⟨hd, hh⟩
    rw [← deltaFast_eq] at hd
    have hc : ∀ p : Fin 64 × Fin 16, validFast (p.1.val, p.2.val) = true →
        deltaFast p.1.val p.2.val = 3 → (TorusLink.height p.1.val : ℤ) = 3 →
        list33.contains p = true := by decide +kernel
    have hv : validFast (a.val.1.val, a.val.2.val) = true := by
      rw [validFast_eq]; exact a.property
    rcases exists_rawGet_of_contains list33 rfl a.val (hc a.val hv hd hh) with ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  · rintro ⟨i, rfl⟩
    rw [← deltaFast_eq]
    have hc : ∀ j : Fin 48, deltaFast (rawGet list33 j.val).1.val (rawGet list33 j.val).2.val = 3 ∧
        (TorusLink.height (rawGet list33 j.val).1.val : ℤ) = 3 := by decide
    exact hc i

lemma g13_mem : ∀ a : TorusLink.Generator,
    (TorusLink.delta a = 1 ∧ TorusLink.h a = 3) ↔ ∃ j : Fin 26, g13 j = a := by
  intro a
  constructor
  · rintro ⟨hd, hh⟩
    rw [← deltaFast_eq] at hd
    have hc : ∀ p : Fin 64 × Fin 16, validFast (p.1.val, p.2.val) = true →
        deltaFast p.1.val p.2.val = 1 → (TorusLink.height p.1.val : ℤ) = 3 →
        list13.contains p = true := by decide +kernel
    have hv : validFast (a.val.1.val, a.val.2.val) = true := by
      rw [validFast_eq]; exact a.property
    rcases exists_rawGet_of_contains list13 rfl a.val (hc a.val hv hd hh) with ⟨j, hj⟩
    exact ⟨j, Subtype.ext hj⟩
  · rintro ⟨j, rfl⟩
    rw [← deltaFast_eq]
    have hc : ∀ k : Fin 26, deltaFast (rawGet list13 k.val).1.val (rawGet list13 k.val).2.val = 1 ∧
        (TorusLink.height (rawGet list13 k.val).1.val : ℤ) = 3 := by decide
    exact hc j

lemma g14_spec : ∀ m : Fin 33, TorusLink.delta (g14 m) = 1 ∧ TorusLink.h (g14 m) = 4 := by
  intro m
  rw [← deltaFast_eq]
  have hc : ∀ k : Fin 33, deltaFast (rawGet list14 k.val).1.val (rawGet list14 k.val).2.val = 1 ∧
      (TorusLink.height (rawGet list14 k.val).1.val : ℤ) = 4 := by decide
  exact hc m

lemma cert_circles_len : ∀ I : Fin 64, (TorusLink.circles I.val).length ≤ 4 := by
  intro I
  rw [circles_eq_tree]
  have hc : ∀ J : Fin 64, (circlesTree J.val).length ≤ 4 := by decide
  exact hc I

lemma cert_M32_13 : ∀ (j : Fin 26) (i : Fin 27),
    TorusLink.coefficient 1 (TorusLink.label (g32 i)) (TorusLink.label (g13 j)) =
      b2z (matBit M32_13Rows j.val i.val) := by
  intro j i
  rw [← coeffBool_eq, label_g32, label_g13]
  have hc : ∀ (j' : Fin 26) (i' : Fin 27),
      coeffBool 1 (rawLabel list32 i'.val) (rawLabel list13 j'.val) =
        matBit M32_13Rows j'.val i'.val := by decide
  change (if coeffBool 1 (rawLabel list32 i.val) (rawLabel list13 j.val) then (1 : ZMod 2) else 0) = _
  rw [hc j i]
  rfl

lemma cert_M51_32 : ∀ (i : Fin 27) (k : Fin 12),
    TorusLink.coefficient 1 (TorusLink.label (g51 k)) (TorusLink.label (g32 i)) =
      b2z (matBit M51_32Rows i.val k.val) := by
  intro i k
  rw [← coeffBool_eq, label_g51, label_g32]
  have hc : ∀ (i' : Fin 27) (k' : Fin 12),
      coeffBool 1 (rawLabel list51 k'.val) (rawLabel list32 i'.val) =
        matBit M51_32Rows i'.val k'.val := by decide
  change (if coeffBool 1 (rawLabel list51 k.val) (rawLabel list32 i.val) then (1 : ZMod 2) else 0) = _
  rw [hc i k]
  rfl

lemma cert_d1_rep : ∀ j : Fin 26,
    ∑ i : Fin 27, b2z (bitAt repMask i.val) * b2z (matBit M32_13Rows j.val i.val) = 0 := by
  intro j
  rw [← dotBool_eq_sum 27 (bitAt repMask) (fun i => matBit M32_13Rows j.val i)]
  have hc : ∀ j' : Fin 26,
      dotBool 27 (bitAt repMask) (fun i => matBit M32_13Rows j'.val i) = false := by decide
  rw [hc j]
  rfl

lemma cert_w_rep :
    ∑ i : Fin 27, b2z (bitAt wMask i.val) * b2z (bitAt repMask i.val) = 1 := by
  rw [← dotBool_eq_sum 27 (bitAt wMask) (bitAt repMask)]
  have hc : dotBool 27 (bitAt wMask) (bitAt repMask) = true := by decide
  rw [hc]
  rfl

lemma cert_w_M51 : ∀ k : Fin 12,
    ∑ i : Fin 27, b2z (bitAt wMask i.val) * b2z (matBit M51_32Rows i.val k.val) = 0 := by
  intro k
  rw [← dotBool_eq_sum 27 (bitAt wMask) (fun i => matBit M51_32Rows i k.val)]
  have hc : ∀ k' : Fin 12,
      dotBool 27 (bitAt wMask) (fun i => matBit M51_32Rows i k'.val) = false := by decide
  rw [hc k]
  rfl

lemma cert_LM_id : ∀ i j : Fin 27,
    (∑ k : Fin 26, b2z (matBit LRows i.val k.val) * b2z (matBit M32_13Rows k.val j.val)) +
      (∑ r : Fin 12, b2z (matBit M51_32Rows i.val r.val) * b2z (matBit RRows r.val j.val)) +
      b2z (bitAt repMask i.val) * b2z (bitAt wMask j.val) =
      if i = j then (1 : ZMod 2) else 0 := by
  intro i j
  rw [← dotBool_eq_sum 26 (fun k => matBit LRows i.val k) (fun k => matBit M32_13Rows k j.val),
      ← dotBool_eq_sum 12 (fun r => matBit M51_32Rows i.val r) (fun r => matBit RRows r j.val),
      ← b2z_and, ← b2z_xor, ← b2z_xor]
  have hc : ∀ i' j' : Fin 27,
      xor (xor (dotBool 26 (fun k => matBit LRows i'.val k) (fun k => matBit M32_13Rows k j'.val))
               (dotBool 12 (fun r => matBit M51_32Rows i'.val r) (fun r => matBit RRows r j'.val)))
          (bitAt repMask i'.val && bitAt wMask j'.val) = decide (i' = j') := by decide +kernel
  rw [hc i j]
  by_cases h : i = j <;> simp [b2z, h]

def d2RepMask : ℕ := 4563407874

lemma cert_xi_M33 : ∀ k : Fin 48,
    ∑ m : Fin 33, b2z (bitAt xiMask m.val) *
      TorusLink.coefficient 1 (TorusLink.label (g33 k)) (TorusLink.label (g14 m)) = 0 := by
  intro k
  have hc : ∀ k' : Fin 48,
      dotBool 33 (bitAt xiMask)
        (fun m => if bitAt xiMask m then coeffBool 1 (rawLabel list33 k'.val) (rawLabel list14 m)
                  else false) = false := by decide +kernel
  have hs : (∑ m : Fin 33, b2z (bitAt xiMask m.val) *
      TorusLink.coefficient 1 (TorusLink.label (g33 k)) (TorusLink.label (g14 m))) =
      b2z (dotBool 33 (bitAt xiMask)
        (fun m => if bitAt xiMask m then coeffBool 1 (rawLabel list33 k.val) (rawLabel list14 m)
                  else false)) := by
    rw [dotBool_eq_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← coeffBool_eq, label_g33, label_g14]
    by_cases hm : bitAt xiMask m.val
    · simp only [hm, ↓reduceIte, b2z, one_mul]
    · simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte, b2z, zero_mul]
  rw [hs, hc k]
  rfl

def d2RepAt (m : ℕ) : Bool :=
  dotBool 27 (bitAt repMask)
    (fun i => if bitAt repMask i then coeffBool 2 (rawLabel list32 i) (rawLabel list14 m) else false)

lemma cert_d2_rep_at : ∀ m : Fin 33,
    bitAt xiMask m.val = true → d2RepAt m.val = bitAt d2RepMask m.val := by
  decide +kernel

lemma cert_xi_d2_dot : dotBool 33 (bitAt xiMask) (bitAt d2RepMask) = true := by
  decide

lemma cert_xi_d2_rep :
    ∑ m : Fin 33, b2z (bitAt xiMask m.val) *
      (∑ i : Fin 27, b2z (bitAt repMask i.val) *
        TorusLink.coefficient 2 (TorusLink.label (g32 i)) (TorusLink.label (g14 m))) = 1 := by
  have hs : (∑ m : Fin 33, b2z (bitAt xiMask m.val) *
      (∑ i : Fin 27, b2z (bitAt repMask i.val) *
        TorusLink.coefficient 2 (TorusLink.label (g32 i)) (TorusLink.label (g14 m)))) =
      b2z (dotBool 33 (bitAt xiMask) (bitAt d2RepMask)) := by
    rw [dotBool_eq_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : bitAt xiMask m.val
    · have hrow : (∑ i : Fin 27, b2z (bitAt repMask i.val) *
          TorusLink.coefficient 2 (TorusLink.label (g32 i)) (TorusLink.label (g14 m))) =
          b2z (d2RepAt m.val) := by
        rw [d2RepAt, dotBool_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← coeffBool_eq, label_g32, label_g14]
        by_cases hi : bitAt repMask i.val
        · simp only [hi, ↓reduceIte, b2z, one_mul]
        · simp only [Bool.eq_false_iff.mpr hi, Bool.false_eq_true, ↓reduceIte, b2z, zero_mul]
      rw [hrow, cert_d2_rep_at m hm]
    · simp only [Bool.eq_false_iff.mpr hm, b2z, Bool.false_eq_true, ↓reduceIte, zero_mul]
  rw [hs, cert_xi_d2_dot]
  rfl

lemma basisVector_mem_grading (a : TorusLink.Generator) :
    TorusLink.basisVector a ∈ TorusLink.grading (TorusLink.delta a) (TorusLink.h a) := by
  intro b hb
  have hne : b ≠ a := by
    rintro rfl
    exact hb ⟨rfl, rfl⟩
  simp [TorusLink.basisVector, hne]

lemma mem_homological_grading_iff (δ p : ℤ) (x : TorusLink.Space) :
    x ∈ homological TorusLink.grading δ p ↔
      ∀ a : TorusLink.Generator, ¬ (TorusLink.delta a = δ ∧ p ≤ TorusLink.h a) → x a = 0 := by
  constructor
  · intro hx
    have hle : homological TorusLink.grading δ p ≤
        TorusLink.supported fun a => TorusLink.delta a = δ ∧ p ≤ TorusLink.h a := by
      simp only [homological]
      refine iSup₂_le fun h hh y hy a ha => ?_
      exact hy a fun ⟨hd, hph⟩ => ha ⟨hd, by omega⟩
    exact hle hx
  · intro hx
    have hsum : x = ∑ a : TorusLink.Generator, x a • TorusLink.basisVector a := by
      ext b
      simp [TorusLink.basisVector, Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : TorusLink.delta a = δ ∧ p ≤ TorusLink.h a
    · refine Submodule.smul_mem _ _ ?_
      simp only [homological]
      refine le_iSup₂ (f := fun h _ => TorusLink.grading δ h) (TorusLink.h a) ha.2 ?_
      rw [← ha.1]
      exact basisVector_mem_grading a
    · rw [hx a ha, zero_smul]
      exact Submodule.zero_mem _

lemma sum_subtype_eq_fin {N : ℕ} (g : Fin N → TorusLink.Generator)
    (hinj : Function.Injective g) (P : TorusLink.Generator → Prop)
    (hmem : ∀ a, P a ↔ ∃ i, g i = a) (f : TorusLink.Generator → ZMod 2)
    (hf : ∀ a, ¬ P a → f a = 0) :
    ∑ a : TorusLink.Generator, f a = ∑ i : Fin N, f (g i) := by
  have himg : ∑ i : Fin N, f (g i) = ∑ a ∈ Finset.univ.image g, f a := by
    rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
  rw [himg]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro a _ ha
  refine hf a fun hP => ha ?_
  rcases (hmem a).mp hP with ⟨i, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma d_basis_eq_zero_of (d : S_mo_404473.Differential TorusLink.Space)
    (hd_grad : ∀ δ p, TorusLink.grading δ p ≤
      (homological TorusLink.grading (δ - 2) (p + 1)).comap d)
    (a b : TorusLink.Generator) (hb : ¬ (TorusLink.delta b = TorusLink.delta a - 2 ∧
      TorusLink.h a + 1 ≤ TorusLink.h b)) :
    d (TorusLink.basisVector a) b = 0 := by
  have hmem : d (TorusLink.basisVector a) ∈
      homological TorusLink.grading (TorusLink.delta a - 2) (TorusLink.h a + 1) :=
    hd_grad (TorusLink.delta a) (TorusLink.h a) (basisVector_mem_grading a)
  exact (mem_homological_grading_iff _ _ _).mp hmem b hb

lemma d_apply_eq_sum (d : S_mo_404473.Differential TorusLink.Space) (x : TorusLink.Space)
    (b : TorusLink.Generator) :
    d x b = ∑ a : TorusLink.Generator, x a * d (TorusLink.basisVector a) b := by
  have hsum : x = ∑ a : TorusLink.Generator, x a • TorusLink.basisVector a := by
    ext c
    simp [TorusLink.basisVector, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsum]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

lemma d_apply_step1 (d : S_mo_404473.Differential TorusLink.Space)
    (hd_grad : ∀ δ p, TorusLink.grading δ p ≤
      (homological TorusLink.grading (δ - 2) (p + 1)).comap d)
    (hd_first : TorusLink.FirstTwo d)
    {δ p : ℤ} {x : TorusLink.Space} (hx : x ∈ homological TorusLink.grading δ p)
    {b : TorusLink.Generator} (hbδ : TorusLink.delta b = δ - 2) (hbh : TorusLink.h b = p + 1)
    {N : ℕ} (g : Fin N → TorusLink.Generator) (hinj : Function.Injective g)
    (hmem : ∀ a, (TorusLink.delta a = δ ∧ TorusLink.h a = p) ↔ ∃ i, g i = a) :
    d x b = ∑ i : Fin N, x (g i) *
      TorusLink.coefficient 1 (TorusLink.label (g i)) (TorusLink.label b) := by
  rw [d_apply_eq_sum]
  have hzero : ∀ a : TorusLink.Generator, ¬ (TorusLink.delta a = δ ∧ TorusLink.h a = p) →
      x a * d (TorusLink.basisVector a) b = 0 := by
    intro a ha
    by_cases hxa : TorusLink.delta a = δ ∧ p ≤ TorusLink.h a
    · have hdb : d (TorusLink.basisVector a) b = 0 := by
        apply d_basis_eq_zero_of d hd_grad a b
        intro ⟨_, hh⟩
        apply ha
        exact ⟨hxa.1, by omega⟩
      rw [hdb, mul_zero]
    · rw [(mem_homological_grading_iff _ _ _).mp hx a hxa, zero_mul]
  rw [sum_subtype_eq_fin g hinj (fun a => TorusLink.delta a = δ ∧ TorusLink.h a = p) hmem _ hzero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hmem (g i)).mpr ⟨i, rfl⟩ with ⟨haδ, hah⟩
  congr 1
  exact hd_first 1 (Or.inl rfl) (g i) b (by omega) (by omega)

lemma d_apply_step2 (d : S_mo_404473.Differential TorusLink.Space)
    (hd_grad : ∀ δ p, TorusLink.grading δ p ≤
      (homological TorusLink.grading (δ - 2) (p + 1)).comap d)
    (hd_first : TorusLink.FirstTwo d)
    {δ p : ℤ} {x : TorusLink.Space} (hx : x ∈ homological TorusLink.grading δ p)
    {b : TorusLink.Generator} (hbδ : TorusLink.delta b = δ - 2) (hbh : TorusLink.h b = p + 2)
    {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → TorusLink.Generator) (hinj₁ : Function.Injective g₁)
    (hmem₁ : ∀ a, (TorusLink.delta a = δ ∧ TorusLink.h a = p) ↔ ∃ i, g₁ i = a)
    (g₂ : Fin N₂ → TorusLink.Generator) (hinj₂ : Function.Injective g₂)
    (hmem₂ : ∀ a, (TorusLink.delta a = δ ∧ TorusLink.h a = p + 1) ↔ ∃ i, g₂ i = a) :
    d x b =
      (∑ i : Fin N₁, x (g₁ i) *
        TorusLink.coefficient 2 (TorusLink.label (g₁ i)) (TorusLink.label b)) +
      (∑ i : Fin N₂, x (g₂ i) *
        TorusLink.coefficient 1 (TorusLink.label (g₂ i)) (TorusLink.label b)) := by
  rw [d_apply_eq_sum]
  have hsplit : ∀ a : TorusLink.Generator,
      x a * d (TorusLink.basisVector a) b =
        (if TorusLink.delta a = δ ∧ TorusLink.h a = p then
          x a * d (TorusLink.basisVector a) b else 0) +
        (if TorusLink.delta a = δ ∧ TorusLink.h a = p + 1 then
          x a * d (TorusLink.basisVector a) b else 0) := by
    intro a
    by_cases h1 : TorusLink.delta a = δ ∧ TorusLink.h a = p
    · simp [h1]
    · by_cases h2 : TorusLink.delta a = δ ∧ TorusLink.h a = p + 1
      · simp [h2]
      · simp only [h1, h2, ↓reduceIte, add_zero]
        by_cases hxa : TorusLink.delta a = δ ∧ p ≤ TorusLink.h a
        · have hdb : d (TorusLink.basisVector a) b = 0 := by
            apply d_basis_eq_zero_of d hd_grad a b
            intro ⟨_, hh⟩
            have hle : TorusLink.h a = p ∨ TorusLink.h a = p + 1 := by omega
            rcases hle with hEq | hEq
            · exact h1 ⟨hxa.1, hEq⟩
            · exact h2 ⟨hxa.1, hEq⟩
          rw [hdb, mul_zero]
        · rw [(mem_homological_grading_iff _ _ _).mp hx a hxa, zero_mul]
  rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_subtype_eq_fin g₁ hinj₁ (fun a => TorusLink.delta a = δ ∧ TorusLink.h a = p) hmem₁]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rcases (hmem₁ (g₁ i)).mpr ⟨i, rfl⟩ with ⟨haδ, hah⟩
      rw [if_pos ⟨haδ, hah⟩]
      congr 1
      exact hd_first 2 (Or.inr rfl) (g₁ i) b (by omega) (by omega)
    · intro a ha
      rw [if_neg ha]
  · rw [sum_subtype_eq_fin g₂ hinj₂ (fun a => TorusLink.delta a = δ ∧ TorusLink.h a = p + 1) hmem₂]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rcases (hmem₂ (g₂ i)).mpr ⟨i, rfl⟩ with ⟨haδ, hah⟩
      rw [if_pos ⟨haδ, hah⟩]
      congr 1
      exact hd_first 1 (Or.inl rfl) (g₂ i) b (by omega) (by omega)
    · intro a ha
      rw [if_neg ha]

lemma decomp_of_M32_zero (x2 : Fin 27 → ZMod 2)
    (hx : ∀ k : Fin 26, ∑ j : Fin 27, x2 j * b2z (matBit M32_13Rows k.val j.val) = 0)
    (i : Fin 27) :
    x2 i = (∑ r : Fin 12,
        (∑ j : Fin 27, b2z (matBit RRows r.val j.val) * x2 j) *
          b2z (matBit M51_32Rows i.val r.val)) +
      (∑ j : Fin 27, b2z (bitAt wMask j.val) * x2 j) * b2z (bitAt repMask i.val) := by
  have h1 : x2 i = ∑ j : Fin 27, (if i = j then (1 : ZMod 2) else 0) * x2 j := by
    simp [Finset.sum_ite_eq]
  have h2 : (∑ j : Fin 27, (if i = j then (1 : ZMod 2) else 0) * x2 j) =
      ∑ j : Fin 27,
        ((∑ k : Fin 26, b2z (matBit LRows i.val k.val) * b2z (matBit M32_13Rows k.val j.val)) +
          (∑ r : Fin 12, b2z (matBit M51_32Rows i.val r.val) * b2z (matBit RRows r.val j.val)) +
          b2z (bitAt repMask i.val) * b2z (bitAt wMask j.val)) * x2 j := by
    refine Finset.sum_congr rfl fun j _ => by rw [cert_LM_id i j]
  have h3 : (∑ j : Fin 27,
        ((∑ k : Fin 26, b2z (matBit LRows i.val k.val) * b2z (matBit M32_13Rows k.val j.val)) +
          (∑ r : Fin 12, b2z (matBit M51_32Rows i.val r.val) * b2z (matBit RRows r.val j.val)) +
          b2z (bitAt repMask i.val) * b2z (bitAt wMask j.val)) * x2 j) =
      (∑ k : Fin 26, b2z (matBit LRows i.val k.val) *
          (∑ j : Fin 27, x2 j * b2z (matBit M32_13Rows k.val j.val))) +
        (∑ r : Fin 12, (∑ j : Fin 27, b2z (matBit RRows r.val j.val) * x2 j) *
          b2z (matBit M51_32Rows i.val r.val)) +
        (∑ j : Fin 27, b2z (bitAt wMask j.val) * x2 j) * b2z (bitAt repMask i.val) := by
    have hsplit : (∑ j : Fin 27,
        ((∑ k : Fin 26, b2z (matBit LRows i.val k.val) * b2z (matBit M32_13Rows k.val j.val)) +
          (∑ r : Fin 12, b2z (matBit M51_32Rows i.val r.val) * b2z (matBit RRows r.val j.val)) +
          b2z (bitAt repMask i.val) * b2z (bitAt wMask j.val)) * x2 j) =
        (∑ j : Fin 27, (∑ k : Fin 26, b2z (matBit LRows i.val k.val) * b2z (matBit M32_13Rows k.val j.val)) * x2 j) +
        (∑ j : Fin 27, (∑ r : Fin 12, b2z (matBit M51_32Rows i.val r.val) * b2z (matBit RRows r.val j.val)) * x2 j) +
        (∑ j : Fin 27, (b2z (bitAt repMask i.val) * b2z (bitAt wMask j.val)) * x2 j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_mul, add_mul]
    rw [hsplit]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [Finset.sum_congr rfl fun j _ => Finset.sum_mul .., Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (b2z (matBit M32_13Rows k.val j.val)) (x2 j)]
    · rw [Finset.sum_congr rfl fun j _ => Finset.sum_mul .., Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (b2z (matBit RRows r.val j.val)) (x2 j),
          mul_comm (b2z (matBit M51_32Rows i.val r.val)) (x2 j * b2z (matBit RRows r.val j.val)),
          mul_assoc, mul_comm (x2 j)]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (b2z (bitAt wMask j.val)) (x2 j),
          mul_comm (b2z (bitAt repMask i.val)) (x2 j * b2z (bitAt wMask j.val)),
          mul_assoc, mul_comm (x2 j)]
  have hzero : (∑ k : Fin 26, b2z (matBit LRows i.val k.val) *
      (∑ j : Fin 27, x2 j * b2z (matBit M32_13Rows k.val j.val))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hx k, mul_zero]
  rw [h1, h2, h3, hzero, zero_add]

noncomputable def repVec : TorusLink.Space :=
  ∑ i : Fin 27, b2z (bitAt repMask i.val) • TorusLink.basisVector (g32 i)

lemma repVec_at (i : Fin 27) : repVec (g32 i) = b2z (bitAt repMask i.val) := by
  simp only [repVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TorusLink.basisVector,
    Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : g32 i ≠ g32 j := fun h => hji (g32_inj h).symm
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma repVec_mem_grading : repVec ∈ TorusLink.grading 3 2 := by
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rcases (g32_mem (g32 i)).mpr ⟨i, rfl⟩ with ⟨hd, hh⟩
  rw [← hd, ← hh]
  exact basisVector_mem_grading (g32 i)

lemma repVec_mem_hom : repVec ∈ homological TorusLink.grading 3 2 := by
  simp only [homological]
  exact le_iSup₂ (f := fun h _ => TorusLink.grading 3 h) (2 : ℤ) (le_refl 2) repVec_mem_grading

lemma repVec_cyc (d : S_mo_404473.Differential TorusLink.Space)
    (hd_grad : ∀ δ p, TorusLink.grading δ p ≤
      (homological TorusLink.grading (δ - 2) (p + 1)).comap d)
    (hd_first : TorusLink.FirstTwo d) :
    repVec ∈ (page (homological TorusLink.grading) d 3 2 2).cycles := by
  refine ⟨repVec_mem_hom, ?_⟩
  have hrep_d_grad : d repVec ∈ homological TorusLink.grading 1 3 := hd_grad 3 2 repVec_mem_grading
  change d repVec ∈ homological TorusLink.grading 1 4
  rw [mem_homological_grading_iff]
  intro b hb
  by_cases hb1 : TorusLink.delta b = 1 ∧ 3 ≤ TorusLink.h b
  · have hbh : TorusLink.h b = 3 := by omega
    rcases (g13_mem b).mp ⟨hb1.1, hbh⟩ with ⟨j, rfl⟩
    rw [d_apply_step1 d hd_grad hd_first repVec_mem_hom hb1.1 hbh g32 g32_inj g32_mem]
    simp_rw [repVec_at, cert_M32_13]
    exact cert_d1_rep j
  · exact (mem_homological_grading_iff _ _ _).mp hrep_d_grad b hb1

lemma repVec_not_bd (d : S_mo_404473.Differential TorusLink.Space)
    (hd_grad : ∀ δ p, TorusLink.grading δ p ≤
      (homological TorusLink.grading (δ - 2) (p + 1)).comap d)
    (hd_first : TorusLink.FirstTwo d) :
    repVec ∉ (page (homological TorusLink.grading) d 3 2 2).boundaries := by
  let wFunc : TorusLink.Space → ZMod 2 :=
    fun x => ∑ i : Fin 27, b2z (bitAt wMask i.val) * x (g32 i)
  have hw_add : ∀ x y, wFunc (x + y) = wFunc x + wFunc y := by
    intro x y
    simp only [wFunc, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hw_high : ∀ z ∈ homological TorusLink.grading 3 3, wFunc z = 0 := by
    intro z hz
    simp only [wFunc]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (g32_mem (g32 i)).mpr ⟨i, rfl⟩ with ⟨hd, hh⟩
    have hz0 : z (g32 i) = 0 :=
      (mem_homological_grading_iff _ _ _).mp hz (g32 i) (by omega)
    rw [hz0, mul_zero]
  have hw_dy : ∀ y ∈ homological TorusLink.grading 5 1, wFunc (d y) = 0 := by
    intro y hy
    simp only [wFunc]
    have hdy : ∀ i : Fin 27, d y (g32 i) =
        ∑ k : Fin 12, y (g51 k) * b2z (matBit M51_32Rows i.val k.val) := by
      intro i
      rcases (g32_mem (g32 i)).mpr ⟨i, rfl⟩ with ⟨hd, hh⟩
      rw [d_apply_step1 d hd_grad hd_first hy (by omega) (by omega) g51 g51_inj g51_mem]
      simp_rw [cert_M51_32]
    simp_rw [hdy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hpull : (∑ i : Fin 27, b2z (bitAt wMask i.val) *
        (y (g51 k) * b2z (matBit M51_32Rows i.val k.val))) =
        y (g51 k) * ∑ i : Fin 27, b2z (bitAt wMask i.val) * b2z (matBit M51_32Rows i.val k.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm]
    rw [hpull, cert_w_M51 k, mul_zero]
  have hw_bd : ∀ v ∈ (page (homological TorusLink.grading) d 3 2 2).boundaries,
      wFunc v = 0 := by
    intro v hv
    simp only [page] at hv
    rcases Submodule.mem_sup.mp hv with ⟨z, hz, dy, hdy, rfl⟩
    rcases Submodule.mem_map.mp hdy with ⟨y, hy, rfl⟩
    rw [hw_add, hw_high z hz.1, hw_dy y hy.1, add_zero]
  intro hmem
  have h0 : wFunc repVec = 0 := hw_bd repVec hmem
  have h1 : wFunc repVec = 1 := by
    simp only [wFunc]
    simp_rw [repVec_at]
    exact cert_w_rep
  rw [h1] at h0
  exact absurd h0 (by decide)

lemma h3_page_eq_zero (d : S_mo_404473.Differential TorusLink.Space)
    (hd2 : ∀ x, d (d x) = 0)
    (hd_grad : ∀ δ p, TorusLink.grading δ p ≤
      (homological TorusLink.grading (δ - 2) (p + 1)).comap d)
    (hd_first : TorusLink.FirstTwo d)
    (q : (page (homological TorusLink.grading) d 3 2 3).Page) : q = 0 := by
  refine Quotient.ind' (fun ⟨x, hx⟩ => ?_) q
  change Submodule.Quotient.mk ⟨x, hx⟩ = (0 : (page (homological TorusLink.grading) d 3 2 3).Page)
  rw [Submodule.Quotient.mk_eq_zero]
  change x ∈ (page (homological TorusLink.grading) d 3 2 3).boundaries
  have hx32 : x ∈ homological TorusLink.grading 3 2 := hx.1
  have hdx15 : d x ∈ homological TorusLink.grading 1 5 := hx.2
  have hM32_x : ∀ j : Fin 26,
      ∑ i : Fin 27, x (g32 i) * b2z (matBit M32_13Rows j.val i.val) = 0 := by
    intro j
    rcases (g13_mem (g13 j)).mpr ⟨j, rfl⟩ with ⟨hd, hh⟩
    have h0 : d x (g13 j) = 0 :=
      (mem_homological_grading_iff _ _ _).mp hdx15 (g13 j) (by omega)
    rw [d_apply_step1 d hd_grad hd_first hx32 (by omega) (by omega) g32 g32_inj g32_mem] at h0
    simp_rw [cert_M32_13] at h0
    exact h0
  let x2 : Fin 27 → ZMod 2 := fun i => x (g32 i)
  let rVec : Fin 12 → ZMod 2 := fun r =>
    ∑ j : Fin 27, b2z (matBit RRows r.val j.val) * x2 j
  let c : ZMod 2 := ∑ j : Fin 27, b2z (bitAt wMask j.val) * x2 j
  have hx2_decomp : ∀ i : Fin 27,
      x2 i = (∑ r : Fin 12, rVec r * b2z (matBit M51_32Rows i.val r.val)) +
        c * b2z (bitAt repMask i.val) := decomp_of_M32_zero x2 hM32_x
  let u : TorusLink.Space :=
    ∑ r : Fin 12, rVec r • TorusLink.basisVector (g51 r)
  have hu_mem_51 : u ∈ TorusLink.grading 5 1 := by
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    rcases (g51_mem (g51 r)).mpr ⟨r, rfl⟩ with ⟨hd, hh⟩
    rw [← hd, ← hh]
    exact basisVector_mem_grading (g51 r)
  have hu_hom_51 : u ∈ homological TorusLink.grading 5 1 := by
    simp only [homological]
    exact le_iSup₂ (f := fun h _ => TorusLink.grading 5 h) (1 : ℤ) (le_refl 1) hu_mem_51
  have hu_hom_50 : u ∈ homological TorusLink.grading 5 0 :=
    homological_antitone TorusLink.grading 5 (by omega) hu_hom_51
  have hdu_hom_32 : d u ∈ homological TorusLink.grading 3 2 := by
    have h := hd_grad 5 1 hu_mem_51
    simpa using h
  have hdu_bd : d u ∈ (page (homological TorusLink.grading) d 3 2 3).boundaries := by
    simp only [page]
    refine Submodule.mem_sup_right ?_
    exact Submodule.mem_map_of_mem ⟨hu_hom_50, hdu_hom_32⟩
  have hu_at : ∀ r : Fin 12, u (g51 r) = rVec r := by
    intro r
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TorusLink.basisVector,
      Pi.single_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr
      have hne : g51 r ≠ g51 s := fun h => hsr (g51_inj h).symm
      simp [hne]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hdu_at : ∀ i : Fin 27,
      d u (g32 i) = ∑ r : Fin 12, rVec r * b2z (matBit M51_32Rows i.val r.val) := by
    intro i
    rcases (g32_mem (g32 i)).mpr ⟨i, rfl⟩ with ⟨hd, hh⟩
    rw [d_apply_step1 d hd_grad hd_first hu_hom_51 (by omega) (by omega) g51 g51_inj g51_mem]
    simp_rw [hu_at, cert_M51_32]
  let x' : TorusLink.Space := x - d u
  have hx'_32 : x' ∈ homological TorusLink.grading 3 2 :=
    Submodule.sub_mem _ hx32 hdu_hom_32
  have hdx'_15 : d x' ∈ homological TorusLink.grading 1 5 := by
    have hdx' : d x' = d x := by
      simp only [x', map_sub, hd2 u, sub_zero]
    rw [hdx']
    exact hdx15
  have hx'_at : ∀ i : Fin 27, x' (g32 i) = c * b2z (bitAt repMask i.val) := by
    intro i
    change x (g32 i) - d u (g32 i) = c * b2z (bitAt repMask i.val)
    rw [show x (g32 i) = x2 i from rfl, hx2_decomp i, hdu_at i, add_sub_cancel_left]
  have hc_eq : c = 0 := by
    have hsum0 : ∑ m : Fin 33, b2z (bitAt xiMask m.val) * d x' (g14 m) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rcases g14_spec m with ⟨hd, hh⟩
      have h0 : d x' (g14 m) = 0 :=
        (mem_homological_grading_iff _ _ _).mp hdx'_15 (g14 m) (by omega)
      rw [h0, mul_zero]
    have hdx'_14 : ∀ m : Fin 33, d x' (g14 m) =
        c * (∑ i : Fin 27, b2z (bitAt repMask i.val) *
          TorusLink.coefficient 2 (TorusLink.label (g32 i)) (TorusLink.label (g14 m))) +
        ∑ k : Fin 48, x' (g33 k) *
          TorusLink.coefficient 1 (TorusLink.label (g33 k)) (TorusLink.label (g14 m)) := by
      intro m
      rcases g14_spec m with ⟨hd, hh⟩
      rw [d_apply_step2 d hd_grad hd_first hx'_32 (by omega) (by omega)
        g32 g32_inj g32_mem g33 g33_inj g33_mem]
      refine congrArg (· + _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx'_at i, mul_assoc]
    have hsum1 : ∑ m : Fin 33, b2z (bitAt xiMask m.val) * d x' (g14 m) =
        (∑ m : Fin 33, b2z (bitAt xiMask m.val) *
          (c * ∑ i : Fin 27, b2z (bitAt repMask i.val) *
            TorusLink.coefficient 2 (TorusLink.label (g32 i)) (TorusLink.label (g14 m)))) +
        (∑ m : Fin 33, b2z (bitAt xiMask m.val) *
          ∑ k : Fin 48, x' (g33 k) *
            TorusLink.coefficient 1 (TorusLink.label (g33 k)) (TorusLink.label (g14 m))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hdx'_14 m, mul_add]
    rw [hsum1] at hsum0
    have hterm1 : (∑ m : Fin 33, b2z (bitAt xiMask m.val) *
        (c * ∑ i : Fin 27, b2z (bitAt repMask i.val) *
          TorusLink.coefficient 2 (TorusLink.label (g32 i)) (TorusLink.label (g14 m)))) = c := by
      have hpull : (∑ m : Fin 33, b2z (bitAt xiMask m.val) *
          (c * ∑ i : Fin 27, b2z (bitAt repMask i.val) *
            TorusLink.coefficient 2 (TorusLink.label (g32 i)) (TorusLink.label (g14 m)))) =
          c * ∑ m : Fin 33, b2z (bitAt xiMask m.val) *
            (∑ i : Fin 27, b2z (bitAt repMask i.val) *
              TorusLink.coefficient 2 (TorusLink.label (g32 i)) (TorusLink.label (g14 m))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_left_comm]
      rw [hpull, cert_xi_d2_rep, mul_one]
    have hterm2 : (∑ m : Fin 33, b2z (bitAt xiMask m.val) *
        ∑ k : Fin 48, x' (g33 k) *
          TorusLink.coefficient 1 (TorusLink.label (g33 k)) (TorusLink.label (g14 m))) = 0 := by
      rw [Finset.sum_congr rfl fun m _ => Finset.mul_sum .., Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hpull : (∑ m : Fin 33, b2z (bitAt xiMask m.val) *
          (x' (g33 k) *
            TorusLink.coefficient 1 (TorusLink.label (g33 k)) (TorusLink.label (g14 m)))) =
          x' (g33 k) * ∑ m : Fin 33, b2z (bitAt xiMask m.val) *
            TorusLink.coefficient 1 (TorusLink.label (g33 k)) (TorusLink.label (g14 m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_left_comm]
      rw [hpull, cert_xi_M33 k, mul_zero]
    rw [hterm1, hterm2, add_zero] at hsum0
    exact hsum0
  have hx'_33 : x' ∈ homological TorusLink.grading 3 3 := by
    rw [mem_homological_grading_iff]
    intro a ha
    by_cases ha32 : TorusLink.delta a = 3 ∧ 2 ≤ TorusLink.h a
    · have hah : TorusLink.h a = 2 := by omega
      rcases (g32_mem a).mp ⟨ha32.1, hah⟩ with ⟨i, rfl⟩
      rw [hx'_at i, hc_eq, zero_mul]
    · exact (mem_homological_grading_iff _ _ _).mp hx'_32 a ha32
  have hx'_bd : x' ∈ (page (homological TorusLink.grading) d 3 2 3).boundaries := by
    simp only [page]
    exact Submodule.mem_sup_left ⟨hx'_33, hdx'_15⟩
  have hx_eq : x = x' + d u := by simp [x']
  rw [hx_eq]
  exact Submodule.add_mem _ hx'_bd hdu_bd

lemma h2_ne_zero (d : S_mo_404473.Differential TorusLink.Space)
    (hd_grad : ∀ δ p, TorusLink.grading δ p ≤
      (homological TorusLink.grading (δ - 2) (p + 1)).comap d)
    (hd_first : TorusLink.FirstTwo d) :
    ∃ x : (page (homological TorusLink.grading) d 3 2 2).Page, x ≠ 0 := by
  have hcyc := repVec_cyc d hd_grad hd_first
  have hnotbd := repVec_not_bd d hd_grad hd_first
  refine ⟨Submodule.Quotient.mk ⟨repVec, hcyc⟩, ?_⟩
  intro heq
  change Submodule.Quotient.mk ⟨repVec, hcyc⟩ =
    (0 : (page (homological TorusLink.grading) d 3 2 2).Page) at heq
  rw [Submodule.Quotient.mk_eq_zero] at heq
  exact hnotbd heq

lemma torusLinkComparison : TorusLinkComparison := by
  refine ⟨cert_circles_len, fun d hd2 hd_grad hd_first => ?_⟩
  have hQ_eq : page (quantum TorusLink.grading) d 3 7 2 =
      page (homological TorusLink.grading) d 3 2 2 := by
    have h := page_quantum_even_eq_homological TorusLink.grading d 3 2 1
    norm_num at h
    exact h
  rintro ⟨e⟩
  rw [hQ_eq] at e
  rcases h2_ne_zero d hd_grad hd_first with ⟨x0, hx0⟩
  have heq : e x0 = e 0 := by
    rw [h3_page_eq_zero d hd2 hd_grad hd_first (e x0),
        h3_page_eq_zero d hd2 hd_grad hd_first (e 0)]
  exact hx0 (e.injective heq)

end Torus

end OMA.P_mo_404473

theorem OMA.solution : type_of% @OMA.S_mo_404473.main :=
  ⟨OMA.P_mo_404473.generalComparison, OMA.P_mo_404473.torusLinkComparison⟩
