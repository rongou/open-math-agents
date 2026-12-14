import OMAReductions.R_arxiv_2506_00360_R1_H2_R1

namespace Arxiv250600360R1H2R1H1

open OMA.S_arxiv_2506_00360 Finset
open scoped BigOperators

private noncomputable def swaps (n : ℕ) : Finset (SymmetricGroup n) := by
  classical
  exact Finset.univ.filter (· ∈ transpositions n)

private lemma mem_swaps {n : ℕ} {t : SymmetricGroup n} :
    t ∈ swaps n ↔ t ∈ transpositions n := by
  classical
  simp [swaps]

private lemma swap_eq_swap_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b = Equiv.swap c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : (Equiv.swap a b) a = (Equiv.swap c d) a := congrArg (fun p => p a) h
    have hb : (Equiv.swap a b) b = (Equiv.swap c d) b := congrArg (fun p => p b) h
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at ha hb
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · exact Or.inl ⟨rfl, hbd⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbd] at hb
        exact absurd hb hab
    · by_cases had : a = d
      · subst had
        rw [Equiv.swap_apply_right] at ha
        by_cases hbc : b = c
        · exact Or.inr ⟨rfl, hbc⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hbc hab.symm] at hb
          exact absurd hb hab
      · rw [Equiv.swap_apply_of_ne_of_ne hac had] at ha
        exact absurd ha.symm hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Equiv.swap_comm _ _

private lemma twice_sum_swaps {n : ℕ} (F : SymmetricGroup n → ℤ) :
    2 * ∑ t ∈ swaps n, F t =
      ∑ x : Fin n, ∑ y ∈ Finset.univ.erase x, F (Equiv.swap x y) := by
  classical
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hP : ∑ x : Fin n, ∑ y ∈ Finset.univ.erase x, F (Equiv.swap x y) =
      ∑ p ∈ P, F (Equiv.swap p.1 p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.symm⟩
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · intro ⟨x, y⟩ hp
      have hne : x ≠ y := (Finset.mem_filter.mp hp).2
      exact ⟨⟨x, y⟩, by simp [hne.symm], rfl⟩
    · intro _ _; rfl
  rw [hP]
  have hmaps : ∀ p ∈ P, Equiv.swap p.1 p.2 ∈ swaps n := by
    intro p hp
    exact mem_swaps.mpr ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨a, b, hab, rfl⟩ := mem_swaps.mp ht
  have hfib : P.filter (fun p => Equiv.swap p.1 p.2 = Equiv.swap a b) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, heq⟩
      exact (swap_eq_swap_iff hxy hab).mp heq
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · subst hx; subst hy; exact ⟨hab, rfl⟩
      · subst hx; subst hy; exact ⟨hab.symm, Equiv.swap_comm _ _⟩
  have hne_pair : ((a, b) : Fin n × Fin n) ≠ (b, a) := by
    intro h
    exact hab (congrArg Prod.fst h)
  rw [hfib, Finset.sum_pair hne_pair, Equiv.swap_comm b a]
  ring

private lemma card_swaps_eq (n : ℕ) : (swaps n).card = n * (n - 1) / 2 := by
  have h := twice_sum_swaps (n := n) (fun _ => (1 : ℤ))
  have hnat : 2 * (swaps n).card = n * (n - 1) := by
    cases n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
      omega
    | succ m =>
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at h
      have h' : (2 * ((swaps (m + 1)).card : ℤ)) = ((m + 1 : ℕ) : ℤ) * ((m : ℕ) : ℤ) := by
        simpa [Nat.add_sub_cancel] using h
      have h'' : 2 * (swaps (m + 1)).card = (m + 1) * m := by exact_mod_cast h'
      simpa [Nat.add_sub_cancel] using h''
  omega

private def Tabloids (n : ℕ) (L : List ℕ) : Finset (Fin n → Fin L.length) :=
  Finset.univ.filter fun c =>
    ∀ k : Fin L.length, (Finset.univ.filter (fun x : Fin n => c x = k)).card = L[k.val]

private lemma comp_perm_mem_tabloids {n : ℕ} {L : List ℕ} {c : Fin n → Fin L.length}
    (hc : c ∈ Tabloids n L) (g : SymmetricGroup n) :
    (fun x => c (g x)) ∈ Tabloids n L := by
  simp only [Tabloids, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  intro k
  rw [← hc k]
  refine Finset.card_bij (fun x _ => g x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact g.injective h
  · intro y hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa using hy

private lemma exists_tabloid : ∀ L : List ℕ, ∃ c : Fin L.sum → Fin L.length, c ∈ Tabloids L.sum L
  | [] => by
    refine ⟨fun x => Fin.elim0 x, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => Fin.elim0 k⟩
  | a :: rest => by
    obtain ⟨c_rest, hc_rest⟩ := exists_tabloid rest
    simp only [Tabloids, Finset.mem_filter, Finset.mem_univ, true_and] at hc_rest
    let c : Fin (a :: rest).sum → Fin (a :: rest).length := fun x =>
      if h : x.val < a then ⟨0, Nat.succ_pos _⟩
      else (c_rest ⟨x.val - a, by have hx : x.val < a + rest.sum := x.isLt; omega⟩).succ
    refine ⟨c, ?_⟩
    rw [Tabloids, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro k
    refine Fin.cases ?_ ?_ k
    · change (Finset.univ.filter (fun x : Fin (a + rest.sum) => c x = 0)).card = a
      have hcard : (Finset.univ.filter (fun x : Fin (a + rest.sum) => c x = 0)).card =
          (Finset.univ : Finset (Fin a)).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val, ?_⟩) ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hx
          by_contra hge
          simp only [dif_neg hge] at hx
          exact Fin.succ_ne_zero _ hx
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h
          exact Fin.ext (@congrArg (Fin a) ℕ _ _ Fin.val h)
        · intro y _
          refine ⟨⟨y.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, dif_pos y.isLt]
          rfl
      simpa using hcard
    · intro j
      change (Finset.univ.filter (fun x : Fin (a + rest.sum) => c x = j.succ)).card = rest[j.val]
      rw [← hc_rest j]
      refine Finset.card_bij (fun x hx => ⟨x.val - a, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hx
        have hge : ¬ x.val < a := by
          intro hlt; simp only [dif_pos hlt] at hx
          exact absurd hx.symm (Fin.succ_ne_zero j)
        have hlt2 : x.val < a + rest.sum := x.isLt
        omega⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hx ⊢
        by_cases hlt : x.val < a
        · simp only [dif_pos hlt] at hx
          exact absurd hx.symm (Fin.succ_ne_zero j)
        · simp only [dif_neg hlt] at hx
          exact Fin.succ_injective _ hx
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hx₁ hx₂
        have h1 : ¬ x₁.val < a := by
          intro hlt; simp only [dif_pos hlt] at hx₁
          exact absurd hx₁.symm (Fin.succ_ne_zero j)
        have h2 : ¬ x₂.val < a := by
          intro hlt; simp only [dif_pos hlt] at hx₂
          exact absurd hx₂.symm (Fin.succ_ne_zero j)
        have hval : x₁.val - a = x₂.val - a := @congrArg (Fin rest.sum) ℕ _ _ Fin.val h
        exact Fin.ext (by omega)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.val + a, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
        have hge : ¬ (y.val + a < a) := by omega
        simp only [dif_neg hge]
        have heq : (⟨y.val + a - a, by omega⟩ : Fin rest.sum) = y := Fin.ext (by simp)
        rw [heq, hy]

private lemma exists_tabloid_of_sum {n : ℕ} {L : List ℕ} (hsum : L.sum = n) :
    ∃ c : Fin n → Fin L.length, c ∈ Tabloids n L := by
  subst hsum
  exact exists_tabloid L

private lemma prod_fin_getElem_factorial (L : List ℕ) :
    ∏ k : Fin L.length, (L[k.val]).factorial = (L.map Nat.factorial).prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    dsimp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    simp [ih]

private lemma card_fiber_eq_prod_factorial {n : ℕ} {L : List ℕ}
    {c₀ c : Fin n → Fin L.length} (hc₀ : c₀ ∈ Tabloids n L) (hc : c ∈ Tabloids n L) :
    ((Finset.univ : Finset (SymmetricGroup n)).filter (fun g => (fun x => c (g x)) = c₀)).card =
      (L.map Nat.factorial).prod := by
  classical
  simp only [Tabloids, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀ hc
  have hsymm_cast : ∀ (f : ∀ k : Fin L.length, {x : Fin n // c₀ x = k} ≃ {y : Fin n // c y = k})
      {k₁ k₂ : Fin L.length} (hk : k₁ = k₂) (y : Fin n) (hy₁ : c y = k₁) (hy₂ : c y = k₂),
      ((f k₁).symm ⟨y, hy₁⟩).1 = ((f k₂).symm ⟨y, hy₂⟩).1 := by
    intro f k₁ k₂ hk y hy₁ hy₂
    subst hk; rfl
  have hfwd_cast : ∀ (f : ∀ k : Fin L.length, {x : Fin n // c₀ x = k} ≃ {y : Fin n // c y = k})
      {k₁ k₂ : Fin L.length} (hk : k₁ = k₂) (x : Fin n) (hx₁ : c₀ x = k₁) (hx₂ : c₀ x = k₂),
      (f k₁ ⟨x, hx₁⟩).1 = (f k₂ ⟨x, hx₂⟩).1 := by
    intro f k₁ k₂ hk x hx₁ hx₂
    subst hk; rfl
  let e : {g : SymmetricGroup n // (fun x => c (g x)) = c₀} ≃
      (∀ k : Fin L.length, {x : Fin n // c₀ x = k} ≃ {y : Fin n // c y = k}) :=
    { toFun := fun g k =>
        { toFun := fun x => ⟨g.1 x.1, by
            have h := congrFun g.2 x.1
            simpa [x.2] using h⟩
          invFun := fun y => ⟨g.1.symm y.1, by
            have h := congrFun g.2 (g.1.symm y.1)
            simpa [y.2] using h.symm⟩
          left_inv := fun x => Subtype.ext (g.1.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (g.1.apply_symm_apply y.1) }
      invFun := fun f =>
        ⟨{ toFun := fun x => (f (c₀ x) ⟨x, rfl⟩).1
           invFun := fun y => ((f (c y)).symm ⟨y, rfl⟩).1
           left_inv := fun x => by
             dsimp only
             have hprop : c (f (c₀ x) ⟨x, rfl⟩).1 = c₀ x := (f (c₀ x) ⟨x, rfl⟩).2
             rw [hsymm_cast f hprop _ rfl hprop]
             exact congrArg Subtype.val ((f (c₀ x)).symm_apply_apply ⟨x, rfl⟩)
           right_inv := fun y => by
             dsimp only
             have hprop : c₀ ((f (c y)).symm ⟨y, rfl⟩).1 = c y := ((f (c y)).symm ⟨y, rfl⟩).2
             rw [hfwd_cast f hprop _ rfl hprop]
             exact congrArg Subtype.val ((f (c y)).apply_symm_apply ⟨y, rfl⟩) },
         by
           funext x
           exact (f (c₀ x) ⟨x, rfl⟩).2⟩
      left_inv := fun g => by
        apply Subtype.ext
        ext x
        rfl
      right_inv := fun f => by
        funext k
        ext ⟨x, hx⟩
        exact congrArg Fin.val (hfwd_cast f hx x rfl hx) }
  have hcard1 :
      ((Finset.univ : Finset (SymmetricGroup n)).filter (fun g => (fun x => c (g x)) = c₀)).card =
      Fintype.card {g : SymmetricGroup n // (fun x => c (g x)) = c₀} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_pi, ← prod_fin_getElem_factorial]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hc0k : Fintype.card {x : Fin n // c₀ x = k} = L[k.val] := by
    rw [Fintype.card_subtype]; exact hc₀ k
  have hck : Fintype.card {y : Fin n // c y = k} = L[k.val] := by
    rw [Fintype.card_subtype]; exact hc k
  have heq : {x : Fin n // c₀ x = k} ≃ {y : Fin n // c y = k} :=
    Fintype.equivOfCardEq (hc0k.trans hck.symm)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm), Fintype.card_perm, hc0k]

private lemma sum_swap_pair_ge {n : ℕ} {L : List ℕ} (f : (Fin n → Fin L.length) → ℤ)
    (k l : Fin L.length) (hkl : k ≠ l) :
    -((L[l.val] : ℤ) * ∑ c ∈ Tabloids n L, f c ^ 2) ≤
      ∑ c ∈ Tabloids n L,
        ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
          ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
            f c * f (fun u => c (Equiv.swap x y u)) := by
  classical
  let g : (Fin n → Fin L.length) → ℤ := fun c => if c ∈ Tabloids n L then f c else 0
  have hnonneg : (0 : ℤ) ≤
      ∑ d : Fin n → Fin L.length,
        (∑ z ∈ Finset.univ.filter (fun z : Fin n => d z = k), g (Function.update d z l)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hexpand : ∀ d : Fin n → Fin L.length,
      (∑ z ∈ Finset.univ.filter (fun z : Fin n => d z = k), g (Function.update d z l)) ^ 2 =
        (∑ z ∈ Finset.univ.filter (fun z : Fin n => d z = k), g (Function.update d z l) ^ 2) +
        (∑ z₁ ∈ Finset.univ.filter (fun z : Fin n => d z = k),
          ∑ z₂ ∈ (Finset.univ.filter (fun z : Fin n => d z = k)).erase z₁,
            g (Function.update d z₁ l) * g (Function.update d z₂ l)) := by
    intro d
    set A := Finset.univ.filter (fun z : Fin n => d z = k)
    rw [sq, Finset.sum_mul_sum]
    have hsplit : ∀ z₁ ∈ A,
        ∑ z₂ ∈ A, g (Function.update d z₁ l) * g (Function.update d z₂ l) =
          g (Function.update d z₁ l) ^ 2 +
          ∑ z₂ ∈ A.erase z₁, g (Function.update d z₁ l) * g (Function.update d z₂ l) := by
      intro z₁ hz₁
      rw [← Finset.add_sum_erase A _ hz₁, sq]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp_rw [hexpand, Finset.sum_add_distrib] at hnonneg
  -- Diagonal sum
  have hdiag :
      (∑ d : Fin n → Fin L.length,
        ∑ z ∈ Finset.univ.filter (fun z : Fin n => d z = k), g (Function.update d z l) ^ 2) =
      (L[l.val] : ℤ) * ∑ c ∈ Tabloids n L, f c ^ 2 := by
    rw [Finset.sum_sigma']
    have hbij :
        (∑ p ∈ (Finset.univ : Finset (Fin n → Fin L.length)).sigma
            (fun d => Finset.univ.filter (fun z : Fin n => d z = k)),
          g (Function.update p.1 p.2 l) ^ 2) =
        ∑ p ∈ (Finset.univ : Finset (Fin n → Fin L.length)).sigma
            (fun c => Finset.univ.filter (fun z : Fin n => c z = l)),
          g p.1 ^ 2 := by
      refine Finset.sum_bij (fun p _ => ⟨Function.update p.1 p.2 l, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
        simp
      · intro ⟨d₁, z₁⟩ hp₁ ⟨d₂, z₂⟩ hp₂ heq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
        have hz : z₁ = z₂ := congrArg Sigma.snd heq
        have hf : Function.update d₁ z₁ l = Function.update d₂ z₂ l := congrArg Sigma.fst heq
        subst hz
        have h1 : d₁ = d₂ := by
          funext u
          by_cases hu : u = z₁
          · subst hu; exact hp₁.trans hp₂.symm
          · have hfu := congrFun hf u
            simpa [Function.update, hu] using hfu
        subst h1; rfl
      · intro ⟨c, z⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
        refine ⟨⟨Function.update c z k, z⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          simp
        · apply Sigma.ext
          · funext u
            by_cases hu : u = z
            · subst hu; simp [hq]
            · simp [Function.update, hu]
          · rfl
      · intro _ _; rfl
    rw [hbij]
    have hunsigma :
        (∑ p ∈ (Finset.univ : Finset (Fin n → Fin L.length)).sigma
            (fun c => Finset.univ.filter (fun z : Fin n => c z = l)), g p.1 ^ 2) =
        ∑ c : Fin n → Fin L.length,
          ∑ _z ∈ Finset.univ.filter (fun z : Fin n => c z = l), g c ^ 2 :=
      (Finset.sum_sigma' Finset.univ (fun c => Finset.univ.filter (fun z : Fin n => c z = l))
        (fun c _ => g c ^ 2)).symm
    rw [hunsigma]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum]
    have hzero : ∀ c : Fin n → Fin L.length, c ∉ Tabloids n L →
        ((Finset.univ.filter (fun z : Fin n => c z = l)).card : ℤ) * g c ^ 2 = 0 := by
      intro c hc; simp [g, hc]
    rw [← Finset.sum_subset (Finset.subset_univ (Tabloids n L)) (fun c _ hc => hzero c hc)]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcard : (Finset.univ.filter (fun z : Fin n => c z = l)).card = L[l.val] :=
      (Finset.mem_filter.mp hc).2 l
    simp [g, hc, hcard]
  -- Off-diagonal sum
  have hoff :
      (∑ d : Fin n → Fin L.length,
        ∑ z₁ ∈ Finset.univ.filter (fun z : Fin n => d z = k),
          ∑ z₂ ∈ (Finset.univ.filter (fun z : Fin n => d z = k)).erase z₁,
            g (Function.update d z₁ l) * g (Function.update d z₂ l)) =
      ∑ c ∈ Tabloids n L,
        ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
          ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
            f c * f (fun u => c (Equiv.swap x y u)) := by
    let D := Finset.univ.filter (fun t : (Fin n → Fin L.length) × Fin n × Fin n =>
      t.1 t.2.1 = k ∧ t.1 t.2.2 = k ∧ t.2.2 ≠ t.2.1)
    let C := Finset.univ.filter (fun t : (Fin n → Fin L.length) × Fin n × Fin n =>
      t.1 t.2.1 = k ∧ t.1 t.2.2 = l)
    have hD :
        (∑ d : Fin n → Fin L.length,
          ∑ z₁ ∈ Finset.univ.filter (fun z : Fin n => d z = k),
            ∑ z₂ ∈ (Finset.univ.filter (fun z : Fin n => d z = k)).erase z₁,
              g (Function.update d z₁ l) * g (Function.update d z₂ l)) =
        ∑ t ∈ D, g (Function.update t.1 t.2.1 l) * g (Function.update t.1 t.2.2 l) := by
      have h1 : ∀ d : Fin n → Fin L.length,
          (∑ z₁ ∈ Finset.univ.filter (fun z : Fin n => d z = k),
            ∑ z₂ ∈ (Finset.univ.filter (fun z : Fin n => d z = k)).erase z₁,
              g (Function.update d z₁ l) * g (Function.update d z₂ l)) =
          ∑ p ∈ (Finset.univ.filter (fun z : Fin n => d z = k)).sigma
              (fun z₁ => (Finset.univ.filter (fun z : Fin n => d z = k)).erase z₁),
            g (Function.update d p.1 l) * g (Function.update d p.2 l) :=
        fun d => Finset.sum_sigma' _ _ _
      simp_rw [h1]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.1, p.2.1, p.2.2)) ?_ ?_ ?_ ?_
      · intro ⟨d, ⟨z₁, z₂⟩⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_erase,
          true_and] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.2, hp.2.1⟩
      · intro ⟨d₁, ⟨z₁, w₁⟩⟩ _ ⟨d₂, ⟨z₂, w₂⟩⟩ _ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · intro ⟨d, z₁, z₂⟩ ht
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨⟨d, ⟨z₁, z₂⟩⟩, by simp [ht.1, ht.2.1, ht.2.2], rfl⟩
      · intro _ _; rfl
    have hC :
        (∑ t ∈ C, g t.1 * g (fun u => t.1 (Equiv.swap t.2.1 t.2.2 u))) =
        ∑ c ∈ Tabloids n L,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
            ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
              f c * f (fun u => c (Equiv.swap x y u)) := by
      have hC_all :
          (∑ t ∈ C, g t.1 * g (fun u => t.1 (Equiv.swap t.2.1 t.2.2 u))) =
          ∑ c : Fin n → Fin L.length,
            ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
              ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
                g c * g (fun u => c (Equiv.swap x y u)) := by
        have h1 : ∀ c : Fin n → Fin L.length,
            (∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
              ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
                g c * g (fun u => c (Equiv.swap x y u))) =
            ∑ p ∈ (Finset.univ.filter (fun x : Fin n => c x = k)).sigma
                (fun _ => Finset.univ.filter (fun y : Fin n => c y = l)),
              g c * g (fun u => c (Equiv.swap p.1 p.2 u)) :=
          fun c => Finset.sum_sigma' _ _ _
        simp_rw [h1]
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun t _ => ⟨t.1, ⟨t.2.1, t.2.2⟩⟩) ?_ ?_ ?_ ?_
        · intro ⟨c, x, y⟩ ht
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp [ht.1, ht.2]
        · intro ⟨c₁, x₁, y₁⟩ _ ⟨c₂, x₂, y₂⟩ _ h
          have h1 : c₁ = c₂ := congrArg Sigma.fst h
          have h2 : x₁ = x₂ := congrArg (fun p => p.2.1) h
          have h3 : y₁ = y₂ := congrArg (fun p => p.2.2) h
          subst h1; subst h2; subst h3; rfl
        · intro ⟨c, ⟨x, y⟩⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
          exact ⟨(c, x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hC_all]
      have hzero : ∀ c : Fin n → Fin L.length, c ∉ Tabloids n L →
          ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
            ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
              g c * g (fun u => c (Equiv.swap x y u)) = 0 := by
        intro c hc
        simp [g, hc]
      rw [← Finset.sum_subset (Finset.subset_univ (Tabloids n L)) (fun c _ hc => hzero c hc)]
      refine Finset.sum_congr rfl fun c hc => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcs : (fun u => c (Equiv.swap x y u)) ∈ Tabloids n L :=
        comp_perm_mem_tabloids hc (Equiv.swap x y)
      simp [g, hc, hcs]
    rw [hD, ← hC]
    refine Finset.sum_bij (fun t _ => (Function.update t.1 t.2.1 l, t.2.2, t.2.1)) ?_ ?_ ?_ ?_
    · intro ⟨d, z₁, z₂⟩ ht
      simp only [D, C, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨by simp [Function.update, ht.2.2, ht.2.1], by simp⟩
    · intro ⟨d₁, z₁, w₁⟩ h₁ ⟨d₂, z₂, w₂⟩ h₂ heq
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hf, rfl, rfl⟩
      have hd : d₁ = d₂ := by
        funext u
        by_cases hu : u = z₁
        · subst hu; exact h₁.1.trans h₂.1.symm
        · have hfu := congrFun hf u
          simpa [Function.update, hu] using hfu
      subst hd; rfl
    · intro ⟨c, x, y⟩ ht
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hxy : x ≠ y := by
        intro h; subst h; exact hkl (ht.1.symm.trans ht.2)
      refine ⟨(Function.update c y k, y, x), ?_, ?_⟩
      · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simp, by simp [Function.update, hxy, ht.1], hxy⟩
      · simp only [Prod.mk.injEq, and_true]
        funext u
        by_cases hu : u = y
        · subst hu; simp [ht.2]
        · simp [Function.update, hu]
    · intro ⟨d, z₁, z₂⟩ ht
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      dsimp only
      congr 2
      funext u
      by_cases hu2 : u = z₂
      · subst hu2
        rw [Equiv.swap_apply_left]
        simp [Function.update]
      · by_cases hu1 : u = z₁
        · subst hu1
          rw [Equiv.swap_apply_right]
          simp [Function.update, hu2, ht.1, ht.2.1, ht.2.2]
        · rw [Equiv.swap_apply_of_ne_of_ne hu2 hu1]
          simp [Function.update, hu1, hu2]
  rw [hdiag, hoff] at hnonneg
  linarith

private lemma sum_twiceContent_eq (L : List ℕ) :
    (L.zipIdx.map (fun p => (p.1 : ℤ) * ((p.1 : ℤ) - 2 * (p.2 : ℤ) - 1))).sum =
      ∑ l : Fin L.length, (L[l.val] : ℤ) * ((L[l.val] : ℤ) - 2 * (l.val : ℤ) - 1) := by
  have hgen : ∀ (M : List ℕ) (s : ℕ),
      (M.zipIdx s |>.map (fun p => (p.1 : ℤ) * ((p.1 : ℤ) - 2 * (p.2 : ℤ) - 1))).sum =
        ∑ l : Fin M.length,
          (M[l.val] : ℤ) * ((M[l.val] : ℤ) - 2 * ((s + l.val : ℕ) : ℤ) - 1) := by
    intro M
    induction M with
    | nil => intro s; simp
    | cons a rest ih =>
      intro s
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
        add_zero]
      rw [ih (s + 1)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have : s + 1 + j.val = s + (j.val + 1) := by omega
      rw [this]
  simpa using hgen L 0

private lemma quadratic_form_ge {n : ℕ} {L : List ℕ} (f : (Fin n → Fin L.length) → ℤ) :
    (L.zipIdx.map (fun p => (p.1 : ℤ) * ((p.1 : ℤ) - 2 * (p.2 : ℤ) - 1))).sum *
        (∑ c ∈ Tabloids n L, f c ^ 2) ≤
      2 * ∑ c ∈ Tabloids n L, f c * ∑ t ∈ swaps n, f (fun u => c (t u)) := by
  classical
  let S := Tabloids n L
  have hQ :
      2 * ∑ c ∈ S, f c * ∑ t ∈ swaps n, f (fun u => c (t u)) =
        ∑ c ∈ S, ∑ x : Fin n, ∑ y ∈ Finset.univ.erase x,
          f c * f (fun u => c (Equiv.swap x y u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc
      2 * (f c * ∑ t ∈ swaps n, f (fun u => c (t u)))
          = f c * (2 * ∑ t ∈ swaps n, f (fun u => c (t u))) := by ring
      _ = f c * ∑ x : Fin n, ∑ y ∈ Finset.univ.erase x, f (fun u => c (Equiv.swap x y u)) := by
            rw [twice_sum_swaps (fun t => f (fun u => c (t u)))]
      _ = ∑ x : Fin n, ∑ y ∈ Finset.univ.erase x, f c * f (fun u => c (Equiv.swap x y u)) := by
            simp_rw [Finset.mul_sum]
  rw [hQ]
  have hpart : ∀ c ∈ S,
      (∑ x : Fin n, ∑ y ∈ Finset.univ.erase x, f c * f (fun u => c (Equiv.swap x y u))) =
        (∑ k : Fin L.length, (L[k.val] : ℤ) * ((L[k.val] : ℤ) - 1)) * f c ^ 2 +
        ∑ k : Fin L.length, ∑ l ∈ Finset.univ.erase k,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
            ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
              f c * f (fun u => c (Equiv.swap x y u)) := by
    intro c hc
    have hc_fib : ∀ k : Fin L.length, (Finset.univ.filter (fun x : Fin n => c x = k)).card = L[k.val] :=
      (Finset.mem_filter.mp hc).2
    have hinner : ∀ x : Fin n,
        (∑ y ∈ Finset.univ.erase x, f c * f (fun u => c (Equiv.swap x y u))) =
          (((Finset.univ.filter (fun y : Fin n => c y = c x)).card : ℤ) - 1) * f c ^ 2 +
          ∑ l ∈ Finset.univ.erase (c x),
            ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
              f c * f (fun u => c (Equiv.swap x y u)) := by
      intro x
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase x)
        (fun y => c y = c x) (fun y => f c * f (fun u => c (Equiv.swap x y u)))
      rw [← hsplit]
      congr 1
      · have hsame : ∀ y ∈ (Finset.univ.erase x).filter (fun y => c y = c x),
            f c * f (fun u => c (Equiv.swap x y u)) = f c ^ 2 := by
          intro y hy
          have hcy : c y = c x := (Finset.mem_filter.mp hy).2
          have hfun : (fun u => c (Equiv.swap x y u)) = c := by
            funext u
            by_cases hux : u = x
            · subst hux; simp [hcy]
            · by_cases huy : u = y
              · subst huy; simp [hcy]
              · simp [Equiv.swap_apply_of_ne_of_ne hux huy]
          rw [hfun, sq]
        rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul]
        have hset : (Finset.univ.erase x).filter (fun y => c y = c x) =
            (Finset.univ.filter (fun y => c y = c x)).erase x := by
          ext y; simp [and_comm]
        have hxmem : x ∈ Finset.univ.filter (fun y : Fin n => c y = c x) := by simp
        rw [hset, Finset.card_erase_of_mem hxmem]
        have hpos : 1 ≤ (Finset.univ.filter (fun y : Fin n => c y = c x)).card :=
          Finset.card_pos.mpr ⟨x, hxmem⟩
        have hcast : (((Finset.univ.filter (fun y : Fin n => c y = c x)).card - 1 : ℕ) : ℤ) =
            ((Finset.univ.filter (fun y : Fin n => c y = c x)).card : ℤ) - 1 := by omega
        rw [hcast]
      · have hmaps : ∀ y ∈ (Finset.univ.erase x).filter (fun y => ¬ c y = c x),
            c y ∈ Finset.univ.erase (c x) := by
          intro y hy
          exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2, Finset.mem_univ _⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hne : l ≠ c x := (Finset.mem_erase.mp hl).1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨⟨_, _⟩, rfl⟩; rfl
        · intro hyl
          refine ⟨⟨?_, ?_⟩, hyl⟩
          · intro hyx; subst hyx; exact hne hyl.symm
          · rw [hyl]; exact hne
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
          (((Finset.univ.filter (fun y : Fin n => c y = c x)).card : ℤ) - 1) * f c ^ 2 =
            ((L[k.val] : ℤ) - 1) * f c ^ 2 := by
        intro x hx
        have hcx : c x = k := (Finset.mem_filter.mp hx).2
        rw [hcx, hc_fib k]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hc_fib k]
      ring
    · rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hswap_sum :
          (∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
            ∑ l ∈ Finset.univ.erase (c x),
              ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
                f c * f (fun u => c (Equiv.swap x y u))) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
            ∑ l ∈ Finset.univ.erase k,
              ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
                f c * f (fun u => c (Equiv.swap x y u)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hswap_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, ← Finset.mul_sum]
  let T : Fin L.length → Fin L.length → ℤ := fun k l =>
    ∑ c ∈ S, ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
      ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
        f c * f (fun u => c (Equiv.swap x y u))
  have hT_symm : ∀ k l, T k l = T l k := by
    intro k l
    dsimp only [T]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.swap_comm]
  have hpart1 :
      (∑ k : Fin L.length, ∑ l ∈ (Finset.univ.erase k).filter (fun l => k < l), T k l) =
      ∑ l : Fin L.length, ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => k < l), T k l := by
    rw [Finset.sum_sigma' Finset.univ (fun k => (Finset.univ.erase k).filter (fun l => k < l)) T,
      Finset.sum_sigma' Finset.univ (fun l => Finset.univ.filter (fun k => k < l)) (fun l k => T k l)]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, l⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_erase,
        true_and] at hp ⊢
      exact hp.2
    · intro ⟨k₁, l₁⟩ _ ⟨k₂, l₂⟩ _ h
      have h1 : l₁ = l₂ := congrArg Sigma.fst h
      have h2 : k₁ = k₂ := congrArg Sigma.snd h
      subst h1; subst h2; rfl
    · intro ⟨l, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨k, l⟩, by simp [hp, ne_of_gt hp], rfl⟩
    · intro _ _; rfl
  have hpart2 :
      (∑ k : Fin L.length, ∑ l ∈ (Finset.univ.erase k).filter (fun l => ¬ k < l), T k l) =
      ∑ l : Fin L.length, ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => k < l), T k l := by
    rw [Finset.sum_sigma' Finset.univ (fun k => (Finset.univ.erase k).filter (fun l => ¬ k < l)) T,
      Finset.sum_sigma' Finset.univ (fun l => Finset.univ.filter (fun k => k < l)) (fun l k => T k l)]
    refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, l⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_erase,
        true_and] at hp ⊢
      exact lt_of_le_of_ne (not_lt.mp hp.2) hp.1.1
    · intro _ _ _ _ h; exact h
    · intro ⟨l, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨l, k⟩, by simp [ne_of_lt hp, le_of_lt hp], rfl⟩
    · intro ⟨k, l⟩ _; exact hT_symm k l
  have hsum_T :
      (∑ c ∈ S, ∑ k : Fin L.length, ∑ l ∈ Finset.univ.erase k,
        ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
          ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
            f c * f (fun u => c (Equiv.swap x y u))) =
      2 * ∑ l : Fin L.length, ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => k < l), T k l := by
    calc
      (∑ c ∈ S, ∑ k : Fin L.length, ∑ l ∈ Finset.univ.erase k,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n => c x = k),
            ∑ y ∈ Finset.univ.filter (fun y : Fin n => c y = l),
              f c * f (fun u => c (Equiv.swap x y u)))
          = ∑ k : Fin L.length, ∑ l ∈ Finset.univ.erase k, T k l := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
      _ = (∑ k : Fin L.length, ∑ l ∈ (Finset.univ.erase k).filter (fun l => k < l), T k l) +
          (∑ k : Fin L.length, ∑ l ∈ (Finset.univ.erase k).filter (fun l => ¬ k < l), T k l) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_filter_add_sum_filter_not]
      _ = (∑ l : Fin L.length, ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => k < l), T k l) +
          (∑ l : Fin L.length, ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => k < l), T k l) := by
            rw [hpart1, hpart2]
      _ = 2 * ∑ l : Fin L.length, ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => k < l), T k l := by
            ring
  rw [hsum_T, sum_twiceContent_eq]
  have hT_lb :
      -(∑ l : Fin L.length, (l.val : ℤ) * (L[l.val] : ℤ) * (∑ c ∈ S, f c ^ 2)) ≤
        ∑ l : Fin L.length, ∑ k ∈ Finset.univ.filter (fun k : Fin L.length => k < l), T k l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have hcard_lt : (Finset.univ.filter (fun k : Fin L.length => k < l)).card = l.val := by
      have hbij : (Finset.univ.filter (fun k : Fin L.length => k < l)).card =
          (Finset.univ : Finset (Fin l.val)).card := by
        refine Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ h; exact Fin.ext (@congrArg (Fin l.val) ℕ _ _ Fin.val h)
        · intro j _
          exact ⟨⟨j.val, lt_trans j.isLt l.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      simpa using hbij
    have hconst_sum :
        -((l.val : ℤ) * (L[l.val] : ℤ) * (∑ c ∈ S, f c ^ 2)) =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin L.length => k < l),
            -((L[l.val] : ℤ) * ∑ c ∈ S, f c ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_lt]
      ring
    rw [hconst_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hne : k ≠ l := ne_of_lt (Finset.mem_filter.mp hk).2
    exact sum_swap_pair_ge f k l hne
  have halg :
      (∑ l : Fin L.length, (L[l.val] : ℤ) * ((L[l.val] : ℤ) - 2 * (l.val : ℤ) - 1)) *
          (∑ c ∈ S, f c ^ 2) =
        (∑ l : Fin L.length, (L[l.val] : ℤ) * ((L[l.val] : ℤ) - 1)) * (∑ c ∈ S, f c ^ 2) -
        2 * (∑ l : Fin L.length, (l.val : ℤ) * (L[l.val] : ℤ) * (∑ c ∈ S, f c ^ 2)) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  linarith

private lemma tiling_partition_divisibility {n : ℕ} (hT : Tiles (transpositions n))
    (L : List ℕ) (hsum : L.sum = n)
    (htc : 0 < (L.zipIdx.map (fun p => (p.1 : ℤ) * ((p.1 : ℤ) - 2 * (p.2 : ℤ) - 1))).sum) :
    n * (n - 1) / 2 ∣ (L.map Nat.factorial).prod := by
  classical
  rcases hT with ⟨_, Yset, _, huniq⟩
  let Y : Finset (SymmetricGroup n) := Finset.univ.filter (· ∈ Yset)
  obtain ⟨c₀, hc₀⟩ := exists_tabloid_of_sum hsum
  let w : (Fin n → Fin L.length) → ℕ := fun c => (Y.filter (fun y => (fun x => c (y x)) = c₀)).card
  let M : ℕ := (swaps n).card
  let P : ℕ := (L.map Nat.factorial).prod
  have hsum_w : ∀ c ∈ Tabloids n L, ∑ t ∈ swaps n, w (fun u => c (t u)) = P := by
    intro c hc
    dsimp only [P]
    rw [← card_fiber_eq_prod_factorial hc₀ hc]
    dsimp only [w]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ty _ => ty.1 * ty.2) ?_ ?_ ?_
    · intro ⟨t, y⟩ hty
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hty ⊢
      exact hty.2.2
    · intro ⟨t₁, y₁⟩ h₁ ⟨t₂, y₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Y, Finset.mem_univ, true_and] at h₁ h₂
      rcases huniq (t₁ * y₁) with ⟨u, _, hu⟩
      have e1 : (t₁, y₁) = u := hu (t₁, y₁) ⟨mem_swaps.mp h₁.1, h₁.2.1, rfl⟩
      have e2 : (t₂, y₂) = u := hu (t₂, y₂) ⟨mem_swaps.mp h₂.1, h₂.2.1, heq.symm⟩
      have e := e1.trans e2.symm
      have ht : t₁ = t₂ := congrArg Prod.fst e
      have hy : y₁ = y₂ := congrArg Prod.snd e
      subst ht; subst hy; rfl
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rcases huniq g with ⟨⟨t, y⟩, ⟨ht, hy, hty⟩, _⟩
      refine ⟨⟨t, y⟩, ?_, hty⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Y, Finset.mem_univ, true_and]
      refine ⟨mem_swaps.mpr ht, hy, ?_⟩
      simpa [← hty] using hg
  let f : (Fin n → Fin L.length) → ℤ := fun c => (M : ℤ) * (w c : ℤ) - (P : ℤ)
  have hAf_zero : ∀ c ∈ Tabloids n L, ∑ t ∈ swaps n, f (fun u => c (t u)) = 0 := by
    intro c hc
    dsimp only [f]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hsw : ∑ t ∈ swaps n, (w (fun u => c (t u)) : ℤ) = (P : ℤ) := by
      exact_mod_cast hsum_w c hc
    rw [hsw]
    dsimp only [M]
    ring
  have hQ0 : 2 * ∑ c ∈ Tabloids n L, f c * ∑ t ∈ swaps n, f (fun u => c (t u)) = 0 := by
    have hzero : ∑ c ∈ Tabloids n L, f c * ∑ t ∈ swaps n, f (fun u => c (t u)) = 0 :=
      Finset.sum_eq_zero fun c hc => by rw [hAf_zero c hc, mul_zero]
    rw [hzero, mul_zero]
  have hge := quadratic_form_ge f
  rw [hQ0] at hge
  have hsq_nonpos : ∑ c ∈ Tabloids n L, f c ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hmul : 0 < (L.zipIdx.map (fun p => (p.1 : ℤ) * ((p.1 : ℤ) - 2 * (p.2 : ℤ) - 1))).sum *
        (∑ c ∈ Tabloids n L, f c ^ 2) := mul_pos htc hpos
    linarith
  have hsq_nonneg : 0 ≤ ∑ c ∈ Tabloids n L, f c ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq_zero : ∑ c ∈ Tabloids n L, f c ^ 2 = 0 := le_antisymm hsq_nonpos hsq_nonneg
  have hf_zero : f c₀ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq_zero c₀ hc₀
  have hfc0 : f c₀ = 0 := sq_eq_zero_iff.mp hf_zero
  have hMP : (M : ℤ) * (w c₀ : ℤ) = (P : ℤ) := sub_eq_zero.mp hfc0
  have hMP_nat : M * w c₀ = P := by exact_mod_cast hMP
  rw [← card_swaps_eq n]
  exact ⟨w c₀, hMP_nat.symm⟩

end Arxiv250600360R1H2R1H1

theorem OMA.solution : OMA.R_arxiv_2506_00360_R1_H2_R1.H1 := by
  intro n _ _ hT L _ hsum _ htc
  exact Arxiv250600360R1H2R1H1.tiling_partition_divisibility hT L hsum htc
