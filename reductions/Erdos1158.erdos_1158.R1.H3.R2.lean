import OMAReductions.R_Erdos1158_erdos_1158_R1

/-!
# A Cartesian box formulation of the remaining Erdős 1158 lower bounds

Encode each tuple of an array as a transversal edge on disjoint coordinate
classes. In an uncolored complete multipartite copy the classes could initially
be embedded in arbitrary order. We prove that their colors are a permutation:
vertices from different classes occur in a common transversal, and each color
belongs to just one class. Thus a copy would give a Cartesian box in the array.
-/

-- Credit: @kasugan0-haruka
namespace OMA.R_Erdos1158_erdos_1158_R1_H3_R2

open Finset Filter

private theorem mem_edge {t q n : ℕ} (e : Fin t × Fin q ↪ Fin n)
    (x : Fin t → Fin q) (p : Fin t × Fin q) :
    e p ∈ (univ.image fun i ↦ e (i, x i)) ↔ p.2 = x p.1 := by
  rcases p with ⟨i, v⟩
  constructor
  · intro hv
    obtain ⟨k, _, hk⟩ := mem_image.mp hv
    have he := e.injective hk
    exact (congrArg Prod.snd he).symm.trans (congrArg x (congrArg Prod.fst he))
  · intro hv
    exact mem_image.mpr ⟨i, mem_univ _, congrArg e (Prod.ext rfl hv.symm)⟩

private theorem edge_injective {t q n : ℕ} (e : Fin t × Fin q ↪ Fin n) :
    Function.Injective (fun x : Fin t → Fin q ↦ univ.image fun i ↦ e (i, x i)) := by
  intro x y h
  funext i
  dsimp only at h
  apply (mem_edge e y (i, x i)).mp
  rw [← h]
  exact (mem_edge e x (i, x i)).mpr rfl

private theorem edge_card {t q n : ℕ} (e : Fin t × Fin q ↪ Fin n)
    (x : Fin t → Fin q) : ((univ.image fun i ↦ e (i, x i))).card = t := by
  have hi : Function.Injective (fun i ↦ e (i, x i)) :=
    fun i j hij ↦ congrArg Prod.fst (e.injective hij)
  simp [card_image_of_injective _ hi]

/-- A complete multipartite copy in the unlabeled edge family determines a
box in the original coordinates. -/
theorem no_partite_copy {t q n r : ℕ} (hr : 0 < r) (e : Fin t × Fin q ↪ Fin n)
    (A : Finset (Fin t → Fin q)) (hA : (∀ b : Fin t → (Fin r ↪ Fin q), ¬ ∀ a : Fin t → Fin r, (fun k ↦ b k (a k)) ∈ A)) :
    ¬ (A.image (fun x : Fin t → Fin q ↦ univ.image fun i ↦ e (i, x i))).ContainsCompletePartiteHypergraph t r := by
  classical
  rintro ⟨f, hf⟩
  have incidence (a : Fin t → Fin r) :
      ∃ x ∈ A, ∀ i, f (i, a i) ∈ (univ.image fun i ↦ e (i, x i)) := by
    obtain ⟨x, hx, h⟩ := mem_image.mp (hf a)
    refine ⟨x, hx, fun i ↦ ?_⟩
    rw [h]
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have covered (p : Fin t × Fin r) : ∃ z : Fin t × Fin q, f p = e z := by
    obtain ⟨x, _, hx⟩ := incidence (fun _ ↦ p.2)
    obtain ⟨k, _, hk⟩ := mem_image.mp (hx p.1)
    exact ⟨(k, x k), hk.symm⟩
  choose g hg using covered
  have ginj : Function.Injective g := by
    intro p s h
    apply f.injective
    rw [hg p, hg s, h]
  have coordinates (a : Fin t → Fin r) :
      ∃ x ∈ A, ∀ i, (g (i, a i)).2 = x (g (i, a i)).1 := by
    obtain ⟨x, hx, hv⟩ := incidence a
    refine ⟨x, hx, fun i ↦ (mem_edge e x _).mp ?_⟩
    rw [← hg]
    exact hv i
  have separate {i k : Fin t} (hik : i ≠ k) (u v : Fin r) :
      (g (i, u)).1 ≠ (g (k, v)).1 := by
    intro h
    let a (l : Fin t) := if l = i then u else v
    obtain ⟨x, _, hx⟩ := coordinates a
    have hi : (g (i, u)).2 = x (g (i, u)).1 := by simpa [a] using hx i
    have hk : (g (k, v)).2 = x (g (k, v)).1 := by simpa [a, hik.symm] using hx k
    exact hik (congrArg Prod.fst (ginj (Prod.ext h (hi.trans ((congrArg x h).trans hk.symm)))))
  let j₀ : Fin r := ⟨0, hr⟩
  let color (i : Fin t) := (g (i, j₀)).1
  have hcolor : Function.Injective color := by
    intro i k h
    by_contra hne
    exact separate hne j₀ j₀ h
  let perm : Fin t ≃ Fin t := Equiv.ofBijective color (Finite.injective_iff_bijective.mp hcolor)
  have align (i : Fin t) (j : Fin r) : (g (i, j)).1 = perm i := by
    obtain ⟨k, hk⟩ := perm.surjective (g (i, j)).1
    by_cases h : i = k
    · subst k
      exact hk.symm
    · exact (separate h j j₀ hk.symm).elim
  let b (k : Fin t) : Fin r ↪ Fin q :=
    ⟨fun j ↦ (g (perm.symm k, j)).2, by
      intro u v huv
      have h := ginj (Prod.ext ((align (perm.symm k) u).trans (align (perm.symm k) v).symm) huv)
      exact congrArg Prod.snd h⟩
  apply hA b
  intro a
  obtain ⟨x, hx, h⟩ := coordinates (fun i ↦ a (perm i))
  have heq : (fun k ↦ b k (a k)) = x := by
    funext k
    change (g (perm.symm k, a k)).2 = x k
    simpa only [align, Equiv.apply_symm_apply] using h (perm.symm k)
  rwa [heq]

/-- Each array entry contributes one distinct uniform edge on the host
vertices, and isolated vertices can fill any unused space. -/
theorem card_le_extremal {t q n r : ℕ} (hr : 0 < r) (hsize : t * q ≤ n)
    (A : Finset (Fin t → Fin q)) (hA : (∀ b : Fin t → (Fin r ↪ Fin q), ¬ ∀ a : Fin t → Fin r, (fun k ↦ b k (a k)) ∈ A)) :
    A.card ≤ Hypergraph.partiteExtremalNumber n t r := by
  classical
  have hcard : Fintype.card (Fin t × Fin q) ≤ Fintype.card (Fin n) := by simpa using hsize
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  rw [Hypergraph.partiteExtremalNumber, Hypergraph.extremalNumber,
    ← card_image_of_injective A (edge_injective e)]
  apply Finset.le_sup
  simp only [mem_filter]
  refine ⟨mem_powerset.mpr ?_, no_partite_copy hr e A hA⟩
  intro s hs
  obtain ⟨x, _, rfl⟩ := mem_image.mp hs
  exact mem_powersetCard.mpr ⟨subset_univ _, edge_card e x⟩

/-- Dense matrices avoiding all-one `r` by `r` submatrices. -/
def H1 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∃ (q : ℕ) (A : Finset (Fin 2 → Fin q)), 2 * q ≤ n ∧
    (∀ b : Fin 2 → (Fin r ↪ Fin q), ¬ ∀ a : Fin 2 → Fin r, (fun k ↦ b k (a k)) ∈ A) ∧
    (n : ℝ) ^ ((2 : ℝ) - (r : ℝ) ^ (1 - (2 : ℝ)) - ε) ≤ (A.card : ℝ)

/-- Higher-dimensional arrays omitting every Cartesian product of `r` values
per coordinate. -/
def H2 : Prop := ∀ t r : ℕ, 3 ≤ t → 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∃ (q : ℕ) (A : Finset (Fin t → Fin q)), t * q ≤ n ∧
    (∀ b : Fin t → (Fin r ↪ Fin q), ¬ ∀ a : Fin t → Fin r, (fun k ↦ b k (a k)) ∈ A) ∧
    (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤ (A.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1158_erdos_1158_R1.H3 := by
  intro hgraph hhigher t r ht hr hcase ε hε
  have hb : ∀ᶠ n : ℕ in atTop, ∃ (q : ℕ) (A : Finset (Fin t → Fin q)), t * q ≤ n ∧
      (∀ b : Fin t → (Fin r ↪ Fin q), ¬ ∀ a : Fin t → Fin r, (fun k ↦ b k (a k)) ∈ A) ∧
      (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤ (A.card : ℝ) := by
    rcases lt_or_ge t 3 with h | h
    · have ht2 : t = 2 := by omega
      subst t
      exact hgraph r (by omega) ε hε
    · exact hhigher t r h hr ε hε
  filter_upwards [hb] with n hn
  obtain ⟨q, A, hsize, hfree, hcount⟩ := hn
  exact hcount.trans (by exact_mod_cast card_le_extremal (by omega : 0 < r) hsize A hfree)

end OMA.R_Erdos1158_erdos_1158_R1_H3_R2
