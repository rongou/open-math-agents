import OMAStatements.S_mo_23793

-- Problem: Characterization of minimal homeomorphisms (MathOverflow 23793)
-- Upstream: statements/mo-23793.lean (declaration OMA.S_mo_23793.main)
-- Credit: @yhay81

namespace OMA.P_mo_23793

open OMA.S_mo_23793

private lemma iterZ_succ {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X) (n : ℤ) (x : X) :
    D (iterZ D n x) = iterZ D (n + 1) x := by
  cases n with
  | ofNat k =>
    change D (D^[k] x) = D^[k + 1] x
    rw [Function.iterate_succ_apply']
  | negSucc k =>
    cases k with
    | zero =>
      change D (D.symm x) = x
      exact D.apply_symm_apply x
    | succ m =>
      change D (D.symm^[m + 2] x) = D.symm^[m + 1] x
      rw [Function.iterate_succ_apply', D.apply_symm_apply]

private lemma image_orbit {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X) (x : X) :
    D '' orbit D x = orbit D x := by
  ext y
  constructor
  · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, (iterZ_succ D n x).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨iterZ D (n - 1) x, ⟨n - 1, rfl⟩, ?_⟩
    rw [iterZ_succ, sub_add_cancel]

private lemma mem_of_invariant {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X)
    {F : Set X} (hF : D '' F = F) {x : X} (hx : x ∈ F) (n : ℤ) :
    iterZ D n x ∈ F := by
  have hD : ∀ z ∈ F, D z ∈ F := fun z hz => hF ▸ Set.mem_image_of_mem D hz
  have hDs : ∀ z ∈ F, D.symm z ∈ F := by
    intro z hz
    rw [← hF] at hz
    rcases hz with ⟨w, hw, rfl⟩
    rwa [D.symm_apply_apply]
  cases n with
  | ofNat k =>
    change D^[k] x ∈ F
    induction k with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hD _ ih
  | negSucc k =>
    change D.symm^[k + 1] x ∈ F
    induction k with
    | zero => exact hDs x hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hDs _ ih

private lemma eq_on_orbit {X Y : Type*} [TopologicalSpace X] (D : X ≃ₜ X)
    {f : X → Y} (hf : ∀ x, f (D x) = f x) (x : X) (n : ℤ) :
    f (iterZ D n x) = f x := by
  have hfs : ∀ z, f (D.symm z) = f z := fun z => by
    rw [← hf (D.symm z), D.apply_symm_apply]
  cases n with
  | ofNat k =>
    change f (D^[k] x) = f x
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', hf, ih]
  | negSucc k =>
    change f (D.symm^[k + 1] x) = f x
    induction k with
    | zero => exact hfs x
    | succ m ih =>
      rw [Function.iterate_succ_apply', hfs, ih]

end OMA.P_mo_23793

open OMA.S_mo_23793 OMA.P_mo_23793 in
theorem OMA.solution : type_of% @OMA.S_mo_23793.main := by
  intro X _ D
  have hiff : (∀ F : Set X, IsClosed F → D '' F = F → F = ∅ ∨ F = Set.univ) ↔
      ∀ x : X, Dense (orbit D x) := by
    constructor
    · intro hmin x
      have hinv : D '' closure (orbit D x) = closure (orbit D x) := by
        rw [D.image_closure, image_orbit]
      rcases hmin (closure (orbit D x)) isClosed_closure hinv with h0 | huniv
      · exfalso
        have hx : x ∈ closure (orbit D x) := subset_closure ⟨0, rfl⟩
        rw [h0] at hx
        exact hx
      · exact dense_iff_closure_eq.2 huniv
    · intro hdense F hFcl hFinv
      rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact Or.inl rfl
      · right
        have hsub : orbit D x ⊆ F := by
          rintro _ ⟨n, rfl⟩
          exact mem_of_invariant D hFinv hx n
        have hcl : closure (orbit D x) ⊆ F := closure_minimal hsub hFcl
        rw [(hdense x).closure_eq] at hcl
        exact Set.eq_univ_of_univ_subset hcl
  refine ⟨hiff, fun hmin Y _ _ f hfc hfinv x y => ?_⟩
  have hdense : Dense (orbit D x) := hiff.1 hmin x
  have heq : f = fun _ => f x := by
    refine hfc.ext_on hdense continuous_const ?_
    rintro _ ⟨n, rfl⟩
    exact eq_on_orbit D hfinv x n
  exact (congrFun heq y).symm
