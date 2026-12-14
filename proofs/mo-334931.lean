import OMAStatements.S_mo_334931
import Mathlib

namespace OMA.Aux334931

def T (x y z : ℕ) : Prop :=
  (x = 0 ∧ y = z) ∨ (y = 0 ∧ x = z) ∨ (z = 0 ∧ x = y) ∨
    (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y ≠ z ∧ x + z ≠ y ∧ y + z ≠ x)

def comp (X Y : Set ℕ) : Set ℕ := {z | ∃ x ∈ X, ∃ y ∈ Y, T x y z}

theorem T_comm {x y z : ℕ} (h : T x y z) : T y x z := by
  unfold T at *; omega

theorem T_rot {x y z : ℕ} (h : T x y z) : T x z y := by
  unfold T at *; omega

theorem comp_comm (X Y : Set ℕ) : comp X Y = comp Y X := by
  ext z; constructor
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, T_comm h⟩
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, T_comm h⟩

theorem assoc_atoms (x y z w : ℕ) :
    (∃ d, T x y d ∧ T d z w) ↔ (∃ d, T y z d ∧ T x d w) := by
  by_cases hx : x = 0
  · subst hx
    constructor
    · rintro ⟨d, h1, h2⟩
      have : y = d := by unfold T at h1; omega
      subst this
      refine ⟨w, h2, ?_⟩; unfold T; omega
    · rintro ⟨d, h1, h2⟩
      have : d = w := by unfold T at h2; omega
      subst this
      exact ⟨y, by unfold T; omega, h1⟩
  by_cases hy : y = 0
  · subst hy
    constructor
    · rintro ⟨d, h1, h2⟩
      have : x = d := by unfold T at h1; omega
      subst this
      exact ⟨z, by unfold T; omega, h2⟩
    · rintro ⟨d, h1, h2⟩
      have : z = d := by unfold T at h1; omega
      subst this
      exact ⟨x, by unfold T; omega, h2⟩
  by_cases hz : z = 0
  · subst hz
    constructor
    · rintro ⟨d, h1, h2⟩
      have : d = w := by unfold T at h2; omega
      subst this
      exact ⟨y, by unfold T; omega, h1⟩
    · rintro ⟨d, h1, h2⟩
      have : y = d := by unfold T at h1; omega
      subst this
      exact ⟨w, h2, by unfold T; omega⟩
  by_cases hw : w = 0
  · subst hw
    constructor
    · rintro ⟨d, h1, h2⟩
      have : d = z := by unfold T at h2; omega
      subst this
      exact ⟨x, by unfold T at *; omega, by unfold T; omega⟩
    · rintro ⟨d, h1, h2⟩
      have : x = d := by unfold T at h2; omega
      subst this
      exact ⟨z, by unfold T at *; omega, by unfold T; omega⟩
  constructor
  · rintro -
    exact ⟨x + y + z + w + 1, by unfold T; omega, by unfold T; omega⟩
  · rintro -
    exact ⟨x + y + z + w + 1, by unfold T; omega, by unfold T; omega⟩

theorem comp_assoc (X Y Z : Set ℕ) : comp (comp X Y) Z = comp X (comp Y Z) := by
  ext w; constructor
  · rintro ⟨d, ⟨x, hx, y, hy, h1⟩, z, hz, h2⟩
    obtain ⟨e, h3, h4⟩ := (assoc_atoms x y z w).1 ⟨d, h1, h2⟩
    exact ⟨x, hx, e, ⟨y, hy, z, hz, h3⟩, h4⟩
  · rintro ⟨x, hx, d, ⟨y, hy, z, hz, h1⟩, h2⟩
    obtain ⟨e, h3, h4⟩ := (assoc_atoms x y z w).2 ⟨d, h1, h2⟩
    exact ⟨e, ⟨x, hx, y, hy, h3⟩, z, hz, h4⟩

theorem one_comp (X : Set ℕ) : comp {0} X = X := by
  ext z; constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rw [Set.mem_singleton_iff] at hx; subst hx
    have : y = z := by unfold T at h; omega
    rwa [← this]
  · intro hz; exact ⟨0, rfl, z, hz, by unfold T; omega⟩

theorem comp_one (X : Set ℕ) : comp X {0} = X := by
  rw [comp_comm]; exact one_comp X

theorem comp_union (X Y Z : Set ℕ) : comp (X ∪ Y) Z = comp X Z ∪ comp Y Z := by
  ext w; constructor
  · rintro ⟨x, hx | hx, z, hz, h⟩
    · exact Or.inl ⟨x, hx, z, hz, h⟩
    · exact Or.inr ⟨x, hx, z, hz, h⟩
  · rintro (⟨x, hx, z, hz, h⟩ | ⟨x, hx, z, hz, h⟩)
    · exact ⟨x, Or.inl hx, z, hz, h⟩
    · exact ⟨x, Or.inr hx, z, hz, h⟩

theorem tarski (P Q : Set ℕ) : comp P (comp P Q)ᶜ ∪ Qᶜ = Qᶜ := by
  apply Set.union_eq_right.2
  rintro z ⟨x, hx, y, hy, h⟩ hz
  exact hy ⟨x, hx, z, hz, T_rot h⟩

theorem comp_empty_left (X : Set ℕ) : comp ∅ X = ∅ := by
  ext z; simp [comp]

theorem comp_cofinite (X Y : Set ℕ) (n m : ℕ) (hn : n ∈ X) (hn0 : n ≠ 0) (hm : m ∈ Y)
    (hm0 : m ≠ 0) : (comp X Y)ᶜ.Finite := by
  apply (Set.finite_Iic (n + m)).subset
  intro z hz
  simp only [Set.mem_Iic]
  by_contra hlt
  exact hz ⟨n, hn, m, hm, by unfold T; omega⟩

theorem comp_mem (X Y : Set ℕ) :
    (comp X Y).Finite ∨ (comp X Y)ᶜ.Finite ∨ X ⊆ {0} ∨ Y ⊆ {0} := by
  by_cases hX : X ⊆ {0}
  · exact Or.inr (Or.inr (Or.inl hX))
  by_cases hY : Y ⊆ {0}
  · exact Or.inr (Or.inr (Or.inr hY))
  obtain ⟨n, hn, hn0⟩ := Set.not_subset.1 hX
  obtain ⟨m, hm, hm0⟩ := Set.not_subset.1 hY
  exact Or.inr (Or.inl (comp_cofinite X Y n m hn hn0 hm hm0))

def FC : BooleanSubalgebra (Set ℕ) where
  carrier := {s | s.Finite ∨ sᶜ.Finite}
  supClosed' := by
    rintro a (ha | ha) b (hb | hb)
    · exact Or.inl (ha.union hb)
    · exact Or.inr (hb.subset (Set.compl_subset_compl.2 le_sup_right))
    · exact Or.inr (ha.subset (Set.compl_subset_compl.2 le_sup_left))
    · exact Or.inr (ha.subset (Set.compl_subset_compl.2 le_sup_left))
  infClosed' := by
    rintro a (ha | ha) b (hb | hb)
    · exact Or.inl (ha.subset Set.inter_subset_left)
    · exact Or.inl (ha.subset Set.inter_subset_left)
    · exact Or.inl (hb.subset Set.inter_subset_right)
    · exact Or.inr (by rw [compl_inf]; exact ha.union hb)
  compl_mem' := by
    rintro a (ha | ha)
    · exact Or.inr (by rwa [compl_compl])
    · exact Or.inl ha
  bot_mem' := Or.inl Set.finite_empty

theorem mem_FC (s : Set ℕ) : s ∈ FC ↔ s.Finite ∨ sᶜ.Finite := Iff.rfl

theorem comp_mem_FC (X Y : Set ℕ) (hX : X ∈ FC) (hY : Y ∈ FC) : comp X Y ∈ FC := by
  rcases comp_mem X Y with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rcases Set.subset_singleton_iff_eq.1 h with h | h
    · subst h; rw [comp_empty_left]; exact Or.inl Set.finite_empty
    · subst h; rwa [one_comp]
  · rcases Set.subset_singleton_iff_eq.1 h with h | h
    · subst h; rw [comp_comm, comp_empty_left]; exact Or.inl Set.finite_empty
    · subst h; rwa [comp_one]

abbrev R : Type := FC

instance instMonoidR : Monoid R where
  mul a b := ⟨comp a.1 b.1, comp_mem_FC _ _ a.2 b.2⟩
  one := ⟨{0}, Or.inl (Set.finite_singleton 0)⟩
  mul_assoc a b c := Subtype.ext (comp_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_comp a.1)
  mul_one a := Subtype.ext (comp_one a.1)

theorem val_mul (a b : R) : (a * b).1 = comp a.1 b.1 := rfl
theorem val_one : (1 : R).1 = {0} := rfl


theorem comp_single (a b : ℕ) : comp {a} {b} = {z | T a b z} := by
  ext z; simp [comp]

def sg (n : ℕ) : R := ⟨{n}, Or.inl (Set.finite_singleton n)⟩

theorem sg_one : sg 0 = 1 := rfl

theorem sg_two : sg 2 = (sg 1 * sg 1)ᶜ := by
  apply Subtype.ext
  show ({2} : Set ℕ) = (comp {1} {1})ᶜ
  rw [comp_single]; ext z; simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
  unfold T; omega

theorem sg_succ (k : ℕ) (hk : 2 ≤ k) : sg (k + 1) = (sg 1 * sg k ⊔ sg 0 ⊔ sg (k - 1))ᶜ := by
  apply Subtype.ext
  show ({k + 1} : Set ℕ) = (comp {1} {k} ∪ {0} ∪ {k - 1})ᶜ
  rw [comp_single]; ext z
  simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
  unfold T; omega

theorem gen (S : Set R) (h1g : sg 1 ∈ S) (h1 : (1 : R) ∈ S)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hcompl : ∀ x ∈ S, xᶜ ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) : S = Set.univ := by
  have hsg : ∀ n, sg n ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | k
      · exact h1
      · exact h1g
      · rw [sg_two]; exact hcompl _ (hmul _ h1g _ h1g)
      · rw [sg_succ (k + 2) (by omega)]
        exact hcompl _ (hsup _ (hsup _ (hmul _ h1g _ (ih _ (by omega))) _ h1) _
          (ih _ (by omega)))
  have hfin : ∀ (F : Finset ℕ) (h : (↑F : Set ℕ) ∈ FC), (⟨↑F, h⟩ : R) ∈ S := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro h
      have : (⟨↑(∅ : Finset ℕ), h⟩ : R) = ((1 : R) ⊔ (1 : R)ᶜ)ᶜ := by
        apply Subtype.ext
        show ((∅ : Finset ℕ) : Set ℕ) = ({0} ∪ {0}ᶜ)ᶜ
        simp
      rw [this]; exact hcompl _ (hsup _ h1 _ (hcompl _ h1))
    | insert a F _ ih =>
      intro h
      have : (⟨↑(insert a F), h⟩ : R) = sg a ⊔ ⟨↑F, Or.inl F.finite_toSet⟩ := by
        apply Subtype.ext
        show ((insert a F : Finset ℕ) : Set ℕ) = {a} ∪ ↑F
        rw [Finset.coe_insert, Set.insert_eq]
      rw [this]; exact hsup _ (hsg a) _ (ih _)
  apply Set.eq_univ_of_forall
  rintro ⟨x, hx | hx⟩
  · obtain ⟨F, rfl⟩ := hx.exists_finset_coe
    exact hfin F _
  · obtain ⟨F, hF⟩ := hx.exists_finset_coe
    have : (⟨x, Or.inr hx⟩ : R) = (⟨↑F, Or.inl F.finite_toSet⟩ : R)ᶜ := by
      apply Subtype.ext
      show x = (↑F)ᶜ
      rw [hF, compl_compl]
    rw [this]; exact hcompl _ (hfin F _)

theorem comp_univ_left (P : Set ℕ) (n : ℕ) (hn : n ∈ P) : comp Set.univ P = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  by_cases hz : z = 0
  · subst hz; exact ⟨n, trivial, n, hn, by unfold T; omega⟩
  · by_cases h0 : n = 0
    · subst h0; exact ⟨z, trivial, 0, hn, by unfold T; omega⟩
    · exact ⟨n + z + 1, trivial, n, hn, by unfold T; omega⟩

theorem cube_univ (P : Set ℕ) (n : ℕ) (hn : n ∈ P) (hn0 : n ≠ 0) :
    comp (comp P P) P = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  by_cases hz : z = 0
  · subst hz; exact ⟨n, ⟨n, hn, n, hn, by unfold T; omega⟩, n, hn, by unfold T; omega⟩
  · exact ⟨2 * n + z + 1, ⟨n, hn, n, hn, by unfold T; omega⟩, n, hn, by unfold T; omega⟩

theorem pow43 (P : Set ℕ) : comp (comp (comp P P) P) P = comp (comp P P) P := by
  by_cases hP : P ⊆ {0}
  · rcases Set.subset_singleton_iff_eq.1 hP with h | h
    · subst h; simp only [comp_empty_left]
    · subst h; simp only [one_comp]
  · obtain ⟨n, hn, hn0⟩ := Set.not_subset.1 hP
    rw [cube_univ P n hn hn0, comp_univ_left P n hn]

theorem rpow43 (p : R) : p ^ 4 = p ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul]
  exact Subtype.ext (pow43 p.1)

theorem rpow_ge (p : R) (m : ℕ) : p ^ (m + 3) = p ^ 3 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ, ih, ← pow_succ, rpow43]

end OMA.Aux334931

open OMA.Aux334931 in
theorem OMA.solution : type_of% @OMA.S_mo_334931.main := by
  refine ⟨R, inferInstance, inferInstance, id, {sg 1}, ?_, ?_, fun _ => rfl, ?_, fun _ _ => rfl,
    ?_, ?_, ?_⟩
  · refine Infinite.of_injective sg ?_
    intro a b h
    have := congrArg Subtype.val h
    exact Set.singleton_eq_singleton_iff.1 this
  · intro S hg h1 hsup hcompl hmul _
    exact gen S (hg _ (Finset.mem_singleton_self _)) h1 hsup hcompl hmul
  · intro x y
    exact Subtype.ext (comp_comm x.1 y.1)
  · intro x y z
    exact Subtype.ext (comp_union x.1 y.1 z.1)
  · intro p q
    exact Subtype.ext (tarski p.1 q.1)
  · intro p
    apply ((Set.finite_Iic 3).image fun k : ℕ => p ^ k).subset
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ 3
    · exact ⟨k, hk, rfl⟩
    · refine ⟨3, Set.mem_Iic.2 (le_refl 3), ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      exact (rpow_ge p m).symm
