import OMAStatements.S_mo_466728
import Mathlib

namespace OMA.W278

abbrev V0 (k : ℕ) := Fin k × (Fin k → ZMod 2)

def G0 (k : ℕ) : SimpleGraph (V0 k) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 y.1 + y.2 x.1 = 1
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

def twist {k : ℕ} (π : Equiv.Perm (Fin k)) (δ : Fin k → Fin k → ZMod 2) : V0 k ≃ V0 k where
  toFun x := (π x.1, fun b => x.2 (π.symm b) + δ x.1 (π.symm b))
  invFun y := (π.symm y.1, fun b => y.2 (π b) - δ (π.symm y.1) b)
  left_inv x := by
    rcases x with ⟨a, χ⟩
    ext b <;> simp
  right_inv y := by
    rcases y with ⟨a, χ⟩
    ext b <;> simp

lemma z2_self (t : ZMod 2) : t + t = 0 := by revert t; decide

lemma z2_eq (x y : ZMod 2) : x + y = 0 → x = y := by revert x y; decide

lemma twist_adj {k : ℕ} (π : Equiv.Perm (Fin k)) (δ : Fin k → Fin k → ZMod 2)
    (hδ : ∀ a b, δ a b = δ b a) (x y : V0 k) :
    (G0 k).Adj (twist π δ x) (twist π δ y) ↔ (G0 k).Adj x y := by
  rcases x with ⟨a, χ⟩
  rcases y with ⟨b, ψ⟩
  simp only [G0, twist, Equiv.coe_fn_mk, Equiv.symm_apply_apply, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]
  have : χ b + δ a b + (ψ a + δ b a) = χ b + ψ a := by
    rw [hδ b a]; linear_combination z2_self (δ a b)
  rw [this]

lemma exists_perm_extend {k : ℕ} (D : Finset (Fin k)) (f : Fin k → Fin k)
    (hf : Set.InjOn f D) : ∃ π : Equiv.Perm (Fin k), ∀ a ∈ D, π a = f a := by
  classical
  let e : {x // x ∈ D} ≃ {y // y ∈ D.image f} :=
    Equiv.ofBijective (fun x => ⟨f x, Finset.mem_image_of_mem f x.2⟩)
      ⟨fun x y h => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)), fun y => by
        obtain ⟨a, ha, h⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
  exact ⟨Equiv.extendSubtype e, fun a ha => Equiv.extendSubtype_apply_of_mem e a ha⟩

end OMA.W278

open OMA.W278 in
theorem OMA.solution : type_of% @OMA.S_mo_466728.main := by
  intro V _ G F n φ
  classical
  let e : F ≃ Fin F.card := F.equivFin
  let c : Fin F.card → Fin F.card → ZMod 2 := fun a b =>
    if a < b ∧ G.Adj (e.symm a) (e.symm b) then 1 else 0
  have hc : ∀ a b, c a b + c b a = if G.Adj (e.symm a) (e.symm b) then 1 else 0 := by
    intro a b
    simp only [c]
    by_cases hab : G.Adj (e.symm a) (e.symm b)
    · have hne : a ≠ b := by
        rintro rfl
        exact G.irrefl hab
      have hba : G.Adj (e.symm b) (e.symm a) := hab.symm
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h, hab, hba, not_lt_of_gt h]
      · simp [h, hab, hba, not_lt_of_gt h]
    · have hba : ¬ G.Adj (e.symm b) (e.symm a) := fun h => hab h.symm
      simp [hab, hba]
  have key : ∀ i : Fin n, ∃ T : (G0 F.card) ≃g (G0 F.card), ∀ (v : F) (h : φ i v ∈ F),
      T (e v, c (e v)) = (e ⟨φ i v, h⟩, c (e ⟨φ i v, h⟩)) := by
    intro i
    let f : Fin F.card → Fin F.card := fun a =>
      if h : φ i (e.symm a) ∈ F then e ⟨φ i (e.symm a), h⟩ else a
    let D : Finset (Fin F.card) := Finset.univ.filter (fun a => φ i (e.symm a) ∈ F)
    have hfD : ∀ a (h : a ∈ D), f a = e ⟨φ i (e.symm a), (Finset.mem_filter.mp h).2⟩ := by
      intro a h
      simp only [f, dif_pos (Finset.mem_filter.mp h).2]
    have hf : Set.InjOn f D := by
      intro a ha b hb hab
      rw [hfD a ha, hfD b hb] at hab
      have h1 := congrArg Subtype.val (e.injective hab)
      simp only at h1
      exact e.symm.injective (Subtype.ext ((φ i).injective h1))
    obtain ⟨π, hπ⟩ := exists_perm_extend D f hf
    have hπs : ∀ a (h : a ∈ D), (e.symm (π a) : V) = φ i (e.symm a) := by
      intro a h
      rw [hπ a h, hfD a h, Equiv.symm_apply_apply]
    let d : Fin F.card → Fin F.card → ZMod 2 := fun a b => c a b + c (π a) (π b)
    have hd : ∀ a b, a ∈ D → b ∈ D → d a b = d b a := by
      intro a b ha hb
      apply z2_eq
      have h1 : d a b + d b a = (c a b + c b a) + (c (π a) (π b) + c (π b) (π a)) := by
        simp only [d]; ring
      rw [h1, hc, hc]
      have h2 : G.Adj (e.symm (π a)) (e.symm (π b)) ↔ G.Adj (e.symm a) (e.symm b) := by
        have := (φ i).map_adj_iff (v := e.symm a) (w := e.symm b)
        rw [← hπs a ha, ← hπs b hb] at this
        exact this
      simp only [h2]
      exact z2_self _
    let δ : Fin F.card → Fin F.card → ZMod 2 := fun a b =>
      if a ∈ D then d a b else if b ∈ D then d b a else 0
    have hδ : ∀ a b, δ a b = δ b a := by
      intro a b
      simp only [δ]
      by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
      · simp [ha, hb, hd a b ha hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    refine ⟨⟨twist π δ, fun {x y} => twist_adj π δ hδ x y⟩, ?_⟩
    intro v h
    have hv : e v ∈ D := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact h
    have hπv : π (e v) = e ⟨φ i v, h⟩ := by
      rw [hπ _ hv, hfD _ hv]
      congr 2
      simp
    show (π (e v), fun b => c (e v) (π.symm b) + δ (e v) (π.symm b)) = _
    rw [hπv]
    congr 1
    funext b
    simp only [δ, if_pos hv, d]
    rw [Equiv.apply_symm_apply, hπv, ← add_assoc, z2_self, zero_add]
  choose ψ hψ using key
  refine ⟨V0 F.card, inferInstance, G0 F.card,
    ⟨fun v => (e v, c (e v)), fun x y h => e.injective (congrArg Prod.fst h)⟩, ψ, ?_,
    fun i v h => hψ i v h⟩
  intro v₁ v₂
  show G.Adj v₁ v₂ ↔ (e v₁ ≠ e v₂ ∧ c (e v₁) (e v₂) + c (e v₂) (e v₁) = 1)
  rw [hc]
  simp only [Equiv.symm_apply_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro h
    refine ⟨fun h' => ?_, by simp [h]⟩
    subst h'
    exact G.irrefl h
  · rintro ⟨-, h⟩
    by_contra h'
    simp [h'] at h
