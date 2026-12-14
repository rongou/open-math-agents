import OMAStatements.S_mo_439133
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_439133

open Equiv Finset

theorem rp_spec {d k : ℕ} (π : Perm (Fin d)) (A : Finset (Fin d)) (h : A.card = k)
    (hinv : ∀ x, x ∈ A ↔ π x ∈ A) (i : Fin k) :
    A.orderEmbOfFin h (restrictPerm π A h hinv i) = π (A.orderEmbOfFin h i) := by
  rw [← Finset.coe_orderIsoOfFin_apply, ← Finset.coe_orderIsoOfFin_apply]
  show ((A.orderIsoOfFin h) ((A.orderIsoOfFin h).symm
    ((π.subtypePerm (fun x => (hinv x).symm)) ((A.orderIsoOfFin h) i))) : Fin d) = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem rp_eq {d k : ℕ} (π : Perm (Fin d)) (A : Finset (Fin d)) (h : A.card = k)
    (hinv : ∀ x, x ∈ A ↔ π x ∈ A) (ρ : Perm (Fin k))
    (hρ : ∀ i, A.orderEmbOfFin h (ρ i) = π (A.orderEmbOfFin h i)) :
    restrictPerm π A h hinv = ρ :=
  Equiv.ext fun i => (A.orderEmbOfFin h).injective (by rw [rp_spec, hρ])

theorem inv_iff {d : ℕ} (π : Perm (Fin d)) (A : Finset (Fin d)) :
    (∀ x, x ∈ A ↔ π x ∈ A) ↔ ∀ x ∈ A, π x ∈ A := by
  constructor
  · intro h x hx
    exact (h x).1 hx
  · intro h x
    refine ⟨h x, fun hx => ?_⟩
    have hsub : A.map π.toEmbedding ⊆ A := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
      exact h z hz
    have heq : A.map π.toEmbedding = A :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map])
    rw [← heq] at hx
    obtain ⟨z, hz, hzx⟩ := Finset.mem_map.1 hx
    have : z = x := π.injective hzx
    rw [← this]
    exact hz

/-- Value of a class function on the restriction of `π` to `A` (zero if not applicable). -/
def cvv {d k : ℕ} (χ : Perm (Fin k) → Int) (π : Perm (Fin d)) (A : Finset (Fin d)) : Int :=
  if h : A.card = k ∧ ∀ x, x ∈ A ↔ π x ∈ A then χ (restrictPerm π A h.1 h.2) else 0

theorem cvv_ne_zero {d k : ℕ} {χ : Perm (Fin k) → Int} {π : Perm (Fin d)} {A : Finset (Fin d)}
    (h : cvv χ π A ≠ 0) : A.card = k ∧ ∀ x ∈ A, π x ∈ A := by
  unfold cvv at h
  split_ifs at h with h'
  · exact ⟨h'.1, (inv_iff π A).1 h'.2⟩
  · exact absurd rfl h

theorem indProd_eq {d1 d2 : ℕ} (χ1 : Perm (Fin d1) → Int) (χ2 : Perm (Fin d2) → Int)
    (π : Perm (Fin (d1 + d2))) :
    indProd χ1 χ2 π = ∑ A : Finset (Fin (d1 + d2)), cvv χ1 π A * cvv χ2 π Aᶜ := by
  unfold indProd
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : A.card = d1 ∧ ∀ x, x ∈ A ↔ π x ∈ A
  · rw [dif_pos h]
    unfold cvv
    rw [dif_pos h, dif_pos ⟨by rw [Finset.card_compl, Fintype.card_fin, h.1]; omega,
      fun x => by simp [Finset.mem_compl, h.2 x]⟩]
  · rw [dif_neg h]
    unfold cvv
    rw [dif_neg h, zero_mul]

theorem restrict_conj {d d' k : ℕ} (π : Perm (Fin d)) (π' : Perm (Fin d'))
    (A : Finset (Fin d)) (A' : Finset (Fin d')) (h : A.card = k) (h' : A'.card = k)
    (hinv : ∀ x, x ∈ A ↔ π x ∈ A) (hinv' : ∀ x, x ∈ A' ↔ π' x ∈ A')
    (ψ : Fin d → Fin d') (hinj : Function.Injective ψ) (hψ : ∀ x, ψ (π x) = π' (ψ x))
    (hmap : ∀ x ∈ A, ψ x ∈ A') :
    ∃ τ : Perm (Fin k), restrictPerm π' A' h' hinv' = τ * restrictPerm π A h hinv * τ⁻¹ := by
  let f : Fin k → Fin k := fun i => (A'.orderIsoOfFin h').symm
    ⟨ψ (A.orderEmbOfFin h i), hmap _ (A.orderEmbOfFin_mem h i)⟩
  have hf : ∀ i, A'.orderEmbOfFin h' (f i) = ψ (A.orderEmbOfFin h i) := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp only [f, OrderIso.apply_symm_apply]
  have hfinj : Function.Injective f := by
    intro i j hij
    have := congrArg (A'.orderEmbOfFin h') hij
    rw [hf, hf] at this
    exact (A.orderEmbOfFin h).injective (hinj this)
  let τ : Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have hτ : ∀ i, A'.orderEmbOfFin h' (τ i) = ψ (A.orderEmbOfFin h i) := hf
  refine ⟨τ, rp_eq π' A' h' hinv' _ fun i => ?_⟩
  obtain ⟨j, rfl⟩ := τ.surjective i
  have hj : τ⁻¹ (τ j) = j := τ.symm_apply_apply j
  simp only [Perm.mul_apply, hj]
  rw [hτ, rp_spec, hψ, ← hτ]

theorem cvv_map {d d' k : ℕ} (χ : Perm (Fin k) → Int) (hχ : IsClassFun χ)
    (π : Perm (Fin d)) (π' : Perm (Fin d')) (ψ : Fin d ↪ Fin d')
    (hψ : ∀ x, ψ (π x) = π' (ψ x)) (A : Finset (Fin d)) :
    cvv χ π' (A.map ψ) = cvv χ π A := by
  have hinv : (∀ x, x ∈ A ↔ π x ∈ A) ↔ (∀ x, x ∈ A.map ψ ↔ π' x ∈ A.map ψ) := by
    rw [inv_iff, inv_iff]
    constructor
    · intro h x' hx'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
      rw [← hψ]
      exact Finset.mem_map_of_mem ψ (h x hx)
    · intro h x hx
      have := h (ψ x) (Finset.mem_map_of_mem ψ hx)
      rw [← hψ] at this
      exact (Finset.mem_map' ψ).1 this
  unfold cvv
  by_cases hA : A.card = k ∧ ∀ x, x ∈ A ↔ π x ∈ A
  · have hA' : (A.map ψ).card = k ∧ ∀ x, x ∈ A.map ψ ↔ π' x ∈ A.map ψ :=
      ⟨by rw [Finset.card_map]; exact hA.1, hinv.1 hA.2⟩
    rw [dif_pos hA, dif_pos hA']
    obtain ⟨τ, hτ⟩ := restrict_conj π π' A (A.map ψ) hA.1 hA'.1 hA.2 hA'.2 ψ ψ.injective hψ
      (fun x hx => Finset.mem_map_of_mem ψ hx)
    rw [hτ, hχ]
  · have hA' : ¬ ((A.map ψ).card = k ∧ ∀ x, x ∈ A.map ψ ↔ π' x ∈ A.map ψ) := by
      rintro ⟨h1, h2⟩
      exact hA ⟨by rw [Finset.card_map] at h1; exact h1, hinv.2 h2⟩
    rw [dif_neg hA, dif_neg hA']

theorem emb_univ {k : ℕ} (h : (Finset.univ : Finset (Fin k)).card = k) (i : Fin k) :
    (Finset.univ : Finset (Fin k)).orderEmbOfFin h i = i := by
  have := Finset.orderEmbOfFin_unique h (f := id) (fun x => Finset.mem_univ _) strictMono_id
  rw [← this]
  rfl

theorem cvv_univ {k : ℕ} (χ : Perm (Fin k) → Int) (π : Perm (Fin k)) :
    cvv χ π Finset.univ = χ π := by
  unfold cvv
  rw [dif_pos ⟨by simp, fun x => by simp⟩]
  congr 1
  exact rp_eq _ _ _ _ π fun i => by rw [emb_univ, emb_univ]

theorem cvv_cast {k d : ℕ} (h : d = k) (χ : Perm (Fin k) → Int) (π : Perm (Fin d)) :
    χ (Equiv.permCongr (finCongr h) π) = cvv χ π Finset.univ := by
  subst h
  rw [cvv_univ]
  congr 1

theorem cvv_cast' {k d : ℕ} (h : k = d) (χ : Perm (Fin k) → Int) (π : Perm (Fin d)) :
    χ (Equiv.permCongr (finCongr h).symm π) = cvv χ π Finset.univ := by
  subst h
  rw [cvv_univ]
  congr 1


theorem cvv_indProd {d d1 d2 : ℕ} (χ1 : Perm (Fin d1) → Int) (χ2 : Perm (Fin d2) → Int)
    (h1 : IsClassFun χ1) (h2 : IsClassFun χ2) (π : Perm (Fin d)) (A : Finset (Fin d)) :
    cvv (indProd χ1 χ2) π A = ∑ X ∈ A.powerset, cvv χ1 π X * cvv χ2 π (A \ X) := by
  by_cases hA : A.card = d1 + d2 ∧ ∀ x, x ∈ A ↔ π x ∈ A
  · have hc : cvv (indProd χ1 χ2) π A = indProd χ1 χ2 (restrictPerm π A hA.1 hA.2) := dif_pos hA
    rw [hc, indProd_eq]
    set ρ := restrictPerm π A hA.1 hA.2 with hρ
    let e := A.orderEmbOfFin hA.1
    have he : ∀ i, e.toEmbedding (ρ i) = π (e.toEmbedding i) := fun i => rp_spec π A hA.1 hA.2 i
    rw [Finset.sum_congr rfl fun B _ => by
      rw [← cvv_map χ1 h1 ρ π e.toEmbedding he B, ← cvv_map χ2 h2 ρ π e.toEmbedding he Bᶜ]]
    have hrange : ∀ y ∈ A, ∃ i, e i = y := by
      intro y hy
      have : y ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hy
      exact this
    apply Finset.sum_nbij (fun B => B.map e.toEmbedding)
    · intro B _
      rw [Finset.mem_powerset]
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hy
      exact A.orderEmbOfFin_mem hA.1 i
    · intro B _ B' _ hBB
      exact Finset.map_injective _ hBB
    · intro X hX
      refine ⟨Finset.univ.filter (fun i => e i ∈ X), Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hy
        obtain ⟨i, rfl⟩ := hrange y (Finset.mem_powerset.1 (Finset.mem_coe.1 hX) hy)
        exact ⟨i, hy, rfl⟩
    · intro B _
      congr 2
      ext y
      simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_sdiff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨A.orderEmbOfFin_mem hA.1 i, ?_⟩
        rintro ⟨j, hj, hji⟩
        exact hi ((e.injective hji) ▸ hj)
      · rintro ⟨hy, hn⟩
        obtain ⟨i, rfl⟩ := hrange y hy
        exact ⟨i, fun hi => hn ⟨i, hi, rfl⟩, rfl⟩
  · have hc : cvv (indProd χ1 χ2) π A = 0 := dif_neg hA
    rw [hc]
    symm
    apply Finset.sum_eq_zero
    intro X hX
    by_contra hne
    obtain ⟨hn1, hn2⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨c1, i1⟩ := cvv_ne_zero hn1
    obtain ⟨c2, i2⟩ := cvv_ne_zero hn2
    have hXA := Finset.mem_powerset.1 hX
    apply hA
    refine ⟨?_, (inv_iff π A).2 fun x hx => ?_⟩
    · rw [← Finset.card_sdiff_add_card_eq_card hXA, c1, c2]
      omega
    · by_cases hxX : x ∈ X
      · exact hXA (i1 x hxX)
      · exact (Finset.mem_sdiff.1 (i2 x (Finset.mem_sdiff.2 ⟨hx, hxX⟩))).1

theorem map_compl' {n m : ℕ} (e : Fin n ≃ Fin m) (A : Finset (Fin n)) :
    (A.map e.toEmbedding)ᶜ = Aᶜ.map e.toEmbedding := by
  ext y
  simp [Finset.mem_map_equiv]

theorem indProd_class {d1 d2 : ℕ} (χ1 : Perm (Fin d1) → Int) (χ2 : Perm (Fin d2) → Int)
    (h1 : IsClassFun χ1) (h2 : IsClassFun χ2) : IsClassFun (indProd χ1 χ2) := by
  intro σ π
  rw [indProd_eq, indProd_eq]
  have hψ : ∀ x, σ.toEmbedding (π x) = (σ * π * σ⁻¹) (σ.toEmbedding x) := by
    intro x
    simp [Perm.mul_apply]
  symm
  apply Fintype.sum_equiv (Equiv.finsetCongr σ)
  intro A
  rw [Equiv.finsetCongr_apply, cvv_map χ1 h1 π _ σ.toEmbedding hψ A, map_compl',
    cvv_map χ2 h2 π _ σ.toEmbedding hψ Aᶜ]

/-- Complement as an equivalence. -/
def complE (d : ℕ) : Finset (Fin d) ≃ Finset (Fin d) :=
  ⟨compl, compl, compl_compl, compl_compl⟩

theorem indProd_comm' {d1 d2 : ℕ} (χ1 : Perm (Fin d1) → Int) (χ2 : Perm (Fin d2) → Int)
    (h1 : IsClassFun χ1) (h2 : IsClassFun χ2) (π : Perm (Fin (d2 + d1))) :
    indProd χ1 χ2 (Equiv.permCongr (finCongr (Nat.add_comm d1 d2)).symm π) =
      indProd χ2 χ1 π := by
  rw [cvv_cast' (Nat.add_comm d1 d2) (indProd χ1 χ2) π, cvv_indProd χ1 χ2 h1 h2, indProd_eq,
    Finset.powerset_univ]
  apply Fintype.sum_equiv (complE _)
  intro X
  show _ = cvv χ2 π Xᶜ * cvv χ1 π Xᶜᶜ
  rw [compl_compl, ← Finset.compl_eq_univ_sdiff, mul_comm]

theorem dsum {d : ℕ} (A : Finset (Fin d)) (F : Finset (Fin d) → Finset (Fin d) → Int) :
    ∑ W ∈ A.powerset, ∑ X ∈ W.powerset, F X W =
      ∑ X ∈ A.powerset, ∑ Z ∈ (A \ X).powerset, F X (X ∪ Z) := by
  rw [Finset.sum_comm' (t' := A.powerset) (s' := fun X => A.powerset.filter (fun W => X ⊆ W))]
  · refine Finset.sum_congr rfl fun X hX => ?_
    have hXA := Finset.mem_powerset.1 hX
    apply Finset.sum_nbij' (fun W => W \ X) (fun Z => X ∪ Z)
    · intro W hW
      rw [Finset.mem_filter, Finset.mem_powerset] at hW
      exact Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hW.1 le_rfl)
    · intro Z hZ
      rw [Finset.mem_powerset] at hZ
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hXA (hZ.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro W hW
      rw [Finset.mem_filter] at hW
      exact Finset.union_sdiff_of_subset hW.2
    · intro Z hZ
      rw [Finset.mem_powerset] at hZ
      exact Finset.union_sdiff_cancel_left
        (Finset.disjoint_of_subset_right hZ Finset.disjoint_sdiff)
    · intro W hW
      rw [Finset.mem_filter] at hW
      rw [Finset.union_sdiff_of_subset hW.2]
  · intro W X
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨h1, h2⟩

theorem sdiff_union_eq {d : ℕ} (A X Z : Finset (Fin d)) : A \ (X ∪ Z) = (A \ X) \ Z := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem union_sdiff_left' {d : ℕ} {A X Z : Finset (Fin d)} (hZ : Z ∈ (A \ X).powerset) :
    (X ∪ Z) \ X = Z :=
  Finset.union_sdiff_cancel_left
    (Finset.disjoint_of_subset_right (Finset.mem_powerset.1 hZ) Finset.disjoint_sdiff)

theorem indProd_assoc' {d1 d2 d3 : ℕ} (χ1 : Perm (Fin d1) → Int)
    (χ2 : Perm (Fin d2) → Int) (χ3 : Perm (Fin d3) → Int)
    (h1 : IsClassFun χ1) (h2 : IsClassFun χ2) (h3 : IsClassFun χ3)
    (π : Perm (Fin (d1 + (d2 + d3)))) :
    indProd (indProd χ1 χ2) χ3 (Equiv.permCongr (finCongr (Nat.add_assoc d1 d2 d3)).symm π) =
      indProd χ1 (indProd χ2 χ3) π := by
  rw [cvv_cast' (Nat.add_assoc d1 d2 d3) (indProd (indProd χ1 χ2) χ3) π,
    cvv_indProd _ _ (indProd_class χ1 χ2 h1 h2) h3, indProd_eq]
  simp only [cvv_indProd χ1 χ2 h1 h2, cvv_indProd χ2 χ3 h2 h3, Finset.sum_mul, Finset.mul_sum]
  rw [dsum Finset.univ (fun X W => cvv χ1 π X * cvv χ2 π (W \ X) * cvv χ3 π (Finset.univ \ W)),
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.compl_eq_univ_sdiff]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  rw [union_sdiff_left' (A := Finset.univ) (by rw [← Finset.compl_eq_univ_sdiff]; exact hZ),
    sdiff_union_eq, ← Finset.compl_eq_univ_sdiff, mul_assoc]

/-- The Young character evaluated on a set, as an iterated sum. -/
def YA {d : ℕ} (π : Perm (Fin d)) : List ℕ → Finset (Fin d) → Int
  | [], A => if A = ∅ then 1 else 0
  | a :: α, A => ∑ X ∈ A.powerset, cvv (trivChar a) π X * YA π α (A \ X)

theorem triv_class (a : ℕ) : IsClassFun (trivChar a) := fun _ _ => rfl

theorem young_class : ∀ α : List ℕ, IsClassFun (youngChar α)
  | [] => triv_class 0
  | a :: α => indProd_class _ _ (triv_class a) (young_class α)

theorem cvv_triv0 {d : ℕ} (π : Perm (Fin d)) (A : Finset (Fin d)) :
    cvv (trivChar 0) π A = if A = ∅ then 1 else 0 := by
  unfold cvv
  by_cases hA : A = ∅
  · subst hA
    rw [dif_pos ⟨by simp, fun x => by simp⟩, if_pos rfl]
    rfl
  · rw [if_neg hA, dif_neg]
    rintro ⟨h, _⟩
    exact hA (Finset.card_eq_zero.1 h)

theorem cvv_young {d : ℕ} (π : Perm (Fin d)) :
    ∀ (α : List ℕ) (A : Finset (Fin d)), cvv (youngChar α) π A = YA π α A
  | [], A => cvv_triv0 π A
  | a :: α, A => by
    show cvv (indProd (trivChar a) (youngChar α)) π A = _
    rw [cvv_indProd _ _ (triv_class a) (young_class α)]
    simp only [cvv_young π α]
    rfl

theorem young_eq (α : List ℕ) (π : Perm (Fin α.sum)) :
    youngChar α π = YA π α Finset.univ := by
  rw [← cvv_univ (youngChar α) π, cvv_young]

theorem sum_empty_term {d : ℕ} (A : Finset (Fin d)) (F : Finset (Fin d) → Int) :
    ∑ X ∈ A.powerset, (if X = ∅ then (1 : Int) else 0) * F (A \ X) = F A := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' A.powerset ∅ (fun X => F (A \ X)), if_pos (Finset.empty_mem_powerset A),
    Finset.sdiff_empty]

theorem YA_append {d : ℕ} (π : Perm (Fin d)) :
    ∀ (α β : List ℕ) (A : Finset (Fin d)),
      YA π (α ++ β) A = ∑ X ∈ A.powerset, YA π α X * YA π β (A \ X)
  | [], β, A => by
    show YA π β A = ∑ X ∈ A.powerset, (if X = ∅ then (1 : Int) else 0) * YA π β (A \ X)
    rw [sum_empty_term]
  | a :: α, β, A => by
    show ∑ X ∈ A.powerset, cvv (trivChar a) π X * YA π (α ++ β) (A \ X) =
      ∑ W ∈ A.powerset, (∑ X ∈ W.powerset, cvv (trivChar a) π X * YA π α (W \ X)) *
        YA π β (A \ W)
    simp only [YA_append π α β, Finset.sum_mul, Finset.mul_sum]
    rw [dsum A (fun X W => cvv (trivChar a) π X * YA π α (W \ X) * YA π β (A \ W))]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Z hZ => ?_
    rw [union_sdiff_left' hZ, sdiff_union_eq, mul_assoc]

theorem YA_swap {d : ℕ} (π : Perm (Fin d)) (a b : ℕ) (l : List ℕ) (A : Finset (Fin d)) :
    YA π (a :: b :: l) A = YA π (b :: a :: l) A := by
  show ∑ X ∈ A.powerset, cvv (trivChar a) π X *
      ∑ Y ∈ (A \ X).powerset, cvv (trivChar b) π Y * YA π l ((A \ X) \ Y) =
    ∑ Y ∈ A.powerset, cvv (trivChar b) π Y *
      ∑ X ∈ (A \ Y).powerset, cvv (trivChar a) π X * YA π l ((A \ Y) \ X)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := A.powerset) (s' := fun Y => (A \ Y).powerset)]
  · refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun X _ => ?_
    rw [sdiff_sdiff_comm]
    ring
  · intro X Y
    simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun x hx => ⟨h1 hx, fun hy => (h2 hy).2 hx⟩, fun y hy => (h2 hy).1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun x hx => (h1 hx).1, fun y hy => ⟨h2 hy, fun hx => (h1 hx).2 hy⟩⟩

theorem YA_zero {d : ℕ} (π : Perm (Fin d)) (l : List ℕ) (A : Finset (Fin d)) :
    YA π (0 :: l) A = YA π l A := by
  show ∑ X ∈ A.powerset, cvv (trivChar 0) π X * YA π l (A \ X) = _
  simp only [cvv_triv0]
  exact sum_empty_term A (YA π l)

theorem YA_insert {d : ℕ} (π : Perm (Fin d)) (a : ℕ) :
    ∀ (l : List ℕ) (A : Finset (Fin d)), YA π (insertSorted a l) A = YA π (a :: l) A
  | [], A => rfl
  | b :: l, A => by
    unfold insertSorted
    split_ifs
    · rfl
    · show ∑ X ∈ A.powerset, cvv (trivChar b) π X * YA π (insertSorted a l) (A \ X) = _
      simp only [YA_insert π a l]
      exact (YA_swap π a b l A).symm

theorem YA_norm {d : ℕ} (π : Perm (Fin d)) :
    ∀ (α : List ℕ) (A : Finset (Fin d)), YA π (normPart α) A = YA π α A
  | [], A => rfl
  | a :: α, A => by
    unfold normPart
    split_ifs with ha
    · subst ha
      rw [YA_zero, YA_norm π α]
    · rw [YA_insert]
      show ∑ X ∈ A.powerset, cvv (trivChar a) π X * YA π (normPart α) (A \ X) = _
      simp only [YA_norm π α]
      rfl

theorem young_append (α β : List ℕ) (π : Perm (Fin (α ++ β).sum)) :
    indProd (youngChar α) (youngChar β) (Equiv.permCongr (finCongr List.sum_append) π) =
      youngChar (α ++ β) π := by
  rw [cvv_cast List.sum_append (indProd (youngChar α) (youngChar β)) π,
    cvv_indProd _ _ (young_class α) (young_class β), young_eq, YA_append]
  simp only [cvv_young]


theorem insertSorted_eq (a : ℕ) : ∀ l : List ℕ, insertSorted a l = l.orderedInsert (· ≤ ·) a
  | [] => rfl
  | b :: l => by
    unfold insertSorted
    rw [List.orderedInsert_cons]
    split_ifs
    · rfl
    · rw [insertSorted_eq a l]

theorem sum_insertSorted (a : ℕ) (l : List ℕ) : (insertSorted a l).sum = a + l.sum := by
  rw [insertSorted_eq, (List.perm_orderedInsert _ a l).sum_eq, List.sum_cons]

theorem mem_insertSorted {a x : ℕ} {l : List ℕ} : x ∈ insertSorted a l ↔ x = a ∨ x ∈ l := by
  rw [insertSorted_eq, List.mem_orderedInsert]

theorem normPart_props : ∀ α : List ℕ,
    List.Pairwise (· ≤ ·) (normPart α) ∧ (∀ x ∈ normPart α, 0 < x) ∧ (normPart α).sum = α.sum
  | [] => ⟨List.Pairwise.nil, by simp [normPart], rfl⟩
  | a :: α => by
    obtain ⟨h1, h2, h3⟩ := normPart_props α
    unfold normPart
    split_ifs with ha
    · subst ha
      exact ⟨h1, h2, by rw [h3, List.sum_cons, zero_add]⟩
    · refine ⟨?_, fun x hx => ?_, ?_⟩
      · rw [insertSorted_eq]
        exact h1.orderedInsert a _
      · rcases mem_insertSorted.1 hx with rfl | hx
        · omega
        · exact h2 x hx
      · rw [sum_insertSorted, h3, List.sum_cons]

theorem partsLe_sum : ∀ (m d : ℕ) (p : List ℕ), p ∈ partsLe m d → p.sum = d
  | m, 0, p, h => by
    rw [partsLe.eq_1] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    rfl
  | 0, d + 1, p, h => by
    rw [partsLe.eq_2] at h
    simp at h
  | m + 1, d + 1, p, h => by
    rw [partsLe.eq_3] at h
    rcases List.mem_append.1 h with h | h
    · exact partsLe_sum m (d + 1) p h
    · split_ifs at h with hle
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
        rw [sum_insertSorted, partsLe_sum (m + 1) (d + 1 - (m + 1)) q hq]
        omega
      · simp at h
termination_by m d => m + d

theorem partsLe_complete : ∀ (m d : ℕ) (p : List ℕ), List.Pairwise (· ≤ ·) p →
    (∀ x ∈ p, 0 < x ∧ x ≤ m) → p.sum = d → p ∈ partsLe m d
  | m, 0, p, _, hb, hs => by
    rw [partsLe.eq_1]
    cases p with
    | nil => simp
    | cons x l =>
      have := (hb x (List.mem_cons_self)).1
      rw [List.sum_cons] at hs
      omega
  | 0, d + 1, p, _, hb, hs => by
    cases p with
    | nil => simp at hs
    | cons x l =>
      have := hb x List.mem_cons_self
      omega
  | m + 1, d + 1, p, hp, hb, hs => by
    rw [partsLe.eq_3]
    by_cases hm : m + 1 ∈ p
    · apply List.mem_append_right
      have hle : m + 1 ≤ d + 1 := hs ▸ List.le_sum_of_mem hm
      rw [if_pos hle]
      have hperm := List.perm_cons_erase hm
      have hsum : (p.erase (m + 1)).sum = d + 1 - (m + 1) := by
        have := hperm.sum_eq
        rw [List.sum_cons] at this
        omega
      have hq := partsLe_complete (m + 1) (d + 1 - (m + 1)) (p.erase (m + 1))
        (hp.sublist (List.erase_sublist))
        (fun x hx => hb x (List.mem_of_mem_erase hx)) hsum
      refine List.mem_map.2 ⟨p.erase (m + 1), hq, ?_⟩
      rw [insertSorted_eq]
      exact List.orderedInsert_erase _ _ hm hp
    · apply List.mem_append_left
      refine partsLe_complete m (d + 1) p hp (fun x hx => ?_) hs
      have := hb x hx
      refine ⟨this.1, ?_⟩
      have hne : x ≠ m + 1 := fun h => hm (h ▸ hx)
      omega
termination_by m d => m + d

theorem partsOf_sum {d : ℕ} {p : List ℕ} (h : p ∈ partsOf d) : p.sum = d :=
  partsLe_sum d d p (List.mem_toFinset.1 h)

theorem normPart_mem (α : List ℕ) : normPart α ∈ partsOf α.sum := by
  obtain ⟨h1, h2, h3⟩ := normPart_props α
  apply List.mem_toFinset.2
  apply partsLe_complete _ _ _ h1 _ h3
  intro x hx
  exact ⟨h2 x hx, h3 ▸ List.le_sum_of_mem hx⟩

theorem evalChar_eq (d : ℕ) (f : List ℕ → Int) (π : Perm (Fin d)) :
    evalChar d f π = ∑ p ∈ partsOf d, f p * YA π p Finset.univ := by
  unfold evalChar
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [dif_pos (partsOf_sum hp), cvv_cast' (partsOf_sum hp) (youngChar p) π, cvv_young]

theorem cvv_sum {d k : ℕ} {ι : Type} (s : Finset ι) (c : ι → Int) (G : ι → Perm (Fin k) → Int)
    (π : Perm (Fin d)) (A : Finset (Fin d)) :
    cvv (fun ρ => ∑ i ∈ s, c i * G i ρ) π A = ∑ i ∈ s, c i * cvv (G i) π A := by
  unfold cvv
  split_ifs <;> simp

theorem cvv_YAu {d k : ℕ} (p : List ℕ) (hp : p.sum = k) (π : Perm (Fin d)) (A : Finset (Fin d)) :
    cvv (fun ρ : Perm (Fin k) => YA ρ p Finset.univ) π A = YA π p A := by
  subst hp
  have : (fun ρ : Perm (Fin p.sum) => YA ρ p Finset.univ) = youngChar p :=
    funext fun ρ => (young_eq p ρ).symm
  rw [this, cvv_young]

theorem cvv_evalChar {d k : ℕ} (f : List ℕ → Int) (π : Perm (Fin d)) (A : Finset (Fin d)) :
    cvv (evalChar k f) π A = ∑ p ∈ partsOf k, f p * YA π p A := by
  have : evalChar k f = fun ρ => ∑ p ∈ partsOf k, f p * YA ρ p Finset.univ :=
    funext fun ρ => evalChar_eq k f ρ
  rw [this, cvv_sum]
  exact Finset.sum_congr rfl fun p hp => by rw [cvv_YAu p (partsOf_sum hp)]

theorem part2 (d1 d2 : ℕ) (f g : List ℕ → Int) (π : Perm (Fin (d1 + d2))) :
    evalChar (d1 + d2) (symMul d1 d2 f g) π = indProd (evalChar d1 f) (evalChar d2 g) π := by
  rw [evalChar_eq, indProd_eq]
  simp only [cvv_evalChar]
  have hR : ∀ A : Finset (Fin (d1 + d2)),
      (∑ p ∈ partsOf d1, f p * YA π p A) * (∑ p ∈ partsOf d2, g p * YA π p Aᶜ) =
      ∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2, f p1 * g p2 * (YA π p1 A * YA π p2 Aᶜ) := by
    intro A
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hR]
  rw [Finset.sum_comm]
  simp only [symMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p1 hp1 => ?_
  rw [Finset.sum_comm (s := Finset.univ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p2 hp2 => ?_
  rw [← Finset.mul_sum]
  have happ : ∑ A : Finset (Fin (d1 + d2)), YA π p1 A * YA π p2 Aᶜ =
      YA π (normPart (p1 ++ p2)) Finset.univ := by
    rw [YA_norm, YA_append, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.compl_eq_univ_sdiff]
  rw [happ]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  rw [if_pos]
  have hs : (p1 ++ p2).sum = d1 + d2 := by
    rw [List.sum_append, partsOf_sum hp1, partsOf_sum hp2]
  have := normPart_mem (p1 ++ p2)
  rw [hs] at this
  exact this

theorem alpha_sum (lam : List ℕ) (σ : Perm (Fin lam.length))
    (hC : ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int)) :
    (List.ofFn (fun i : Fin lam.length =>
      ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)).sum = lam.sum := by
  have h1 : (((List.ofFn (fun i : Fin lam.length =>
      ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)).sum : ℕ) : ℤ) =
      ∑ i : Fin lam.length, ((lam.get i : Int) + (σ i : Int) - (i : Int)) := by
    rw [List.sum_ofFn, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (by linarith [hC i])
  have h2 : ∑ i : Fin lam.length, (σ i : Int) = ∑ i : Fin lam.length, (i : Int) :=
    Equiv.sum_comp σ (fun i : Fin lam.length => (i : Int))
  have h3 : ∑ i : Fin lam.length, (lam.get i : Int) = (lam.sum : Int) := by
    rw [← Nat.cast_sum, ← List.sum_ofFn, List.ofFn_get]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h2, h3] at h1
  omega

theorem part3a (lam : List ℕ) (π : Perm (Fin lam.sum)) :
    evalChar lam.sum (schur lam) π = jtChar lam π := by
  rw [evalChar_eq]
  unfold schur jtChar
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hC : ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int)
  · simp only [if_pos hC]
    have hs := alpha_sum lam σ hC
    rw [dif_pos hs, cvv_cast' hs (youngChar _) π, cvv_young, ← YA_norm]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos]
    have := normPart_mem (List.ofFn (fun i : Fin lam.length =>
      ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat))
    rw [hs] at this
    exact this
  · simp only [if_neg hC, zero_mul, Finset.sum_const_zero]

theorem part3b (lam mu : List ℕ) (π : Perm (Fin (lam.sum + mu.sum))) :
    indProd (jtChar lam) (jtChar mu) π =
      evalChar (lam.sum + mu.sum) (symMul lam.sum mu.sum (schur lam) (schur mu)) π := by
  have e1 : jtChar lam = evalChar lam.sum (schur lam) := funext fun ρ => (part3a lam ρ).symm
  have e2 : jtChar mu = evalChar mu.sum (schur mu) := funext fun ρ => (part3a mu ρ).symm
  rw [e1, e2, part2]

theorem sum_lr (s : Finset (List ℕ)) (lr : List (List ℕ × Int)) (F : List ℕ → List ℕ → Int)
    (Y : List ℕ → Int) :
    ∑ p ∈ s, (lr.map (fun nc => nc.2 * F nc.1 p)).sum * Y p =
      (lr.map (fun nc => nc.2 * ∑ p ∈ s, F nc.1 p * Y p)).sum := by
  induction lr with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih,
      Finset.mul_sum, mul_assoc]

theorem schur_eval (ν : List ℕ) {d : ℕ} (π : Perm (Fin d)) :
    ∑ p ∈ partsOf d, schur ν p * YA π p Finset.univ =
      if h : ν.sum = d then jtChar ν (Equiv.permCongr (finCongr h).symm π) else 0 := by
  by_cases h : ν.sum = d
  · subst h
    rw [dif_pos rfl, ← evalChar_eq, part3a]
    congr 1
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro p hp
    unfold schur
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro σ _
    split_ifs with hC hn
    · exfalso
      apply h
      rw [← partsOf_sum hp, ← hn, (normPart_props _).2.2, alpha_sum ν σ hC]
    · simp
    · simp

theorem part3c (lam mu : List ℕ) (lr : List (List ℕ × Int))
    (hlr : ∀ p ∈ partsOf (lam.sum + mu.sum),
      symMul lam.sum mu.sum (schur lam) (schur mu) p = (lr.map (fun nc => nc.2 * schur nc.1 p)).sum)
    (π : Perm (Fin (lam.sum + mu.sum))) :
    indProd (jtChar lam) (jtChar mu) π =
      (lr.map (fun nc =>
        if h : nc.1.sum = lam.sum + mu.sum then
          nc.2 * jtChar nc.1 (Equiv.permCongr (finCongr h).symm π)
        else 0)).sum := by
  rw [part3b, evalChar_eq, Finset.sum_congr rfl fun p hp => by rw [hlr p hp], sum_lr]
  congr 1
  apply List.map_congr_left
  intro nc _
  rw [schur_eval]
  split_ifs <;> simp

theorem partsOf2 : partsOf 2 = {[2], [1, 1]} := by
  simp [partsOf, partsLe, insertSorted]
  decide

/-- All partitions of four. -/
def Q4 : Finset (List ℕ) := {[4], [1, 3], [2, 2], [1, 1, 2], [1, 1, 1, 1]}

theorem schur_vanish (lam : List ℕ) (Q : Finset (List ℕ))
    (hQ : ∀ σ : Perm (Fin lam.length),
      (∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int)) →
      normPart (List.ofFn (fun i : Fin lam.length =>
        ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)) ∈ Q)
    (p : List ℕ) (hp : p ∉ Q) : schur lam p = 0 := by
  unfold schur
  apply Finset.sum_eq_zero
  intro σ _
  split_ifs with h1 h2
  · exact absurd (h2 ▸ hQ σ h1) hp
  · rfl
  · rfl

theorem part4a (p : List ℕ) :
    symMul 2 2 (schur [2]) (schur [1, 1]) p = schur [3, 1] p + schur [2, 1, 1] p := by
  by_cases hp : p ∈ Q4
  · simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> (unfold symMul; rw [partsOf2]; decide)
  · rw [schur_vanish [3, 1] Q4 (by decide) p hp, schur_vanish [2, 1, 1] Q4 (by decide) p hp]
    have hall : ∀ p1 ∈ ({[2], [1, 1]} : Finset (List ℕ)), ∀ p2 ∈ ({[2], [1, 1]} : Finset (List ℕ)),
        normPart (p1 ++ p2) ∈ Q4 := by decide
    unfold symMul
    rw [partsOf2]
    apply Finset.sum_eq_zero
    intro p1 hp1
    apply Finset.sum_eq_zero
    intro p2 hp2
    rw [if_neg]
    intro heq
    apply hp
    rw [← heq]
    exact hall p1 hp1 p2 hp2

theorem part4b (π : Perm (Fin 4)) :
    indProd (jtChar [2]) (jtChar [1, 1]) π = jtChar [3, 1] π + jtChar [2, 1, 1] π := by
  have := part3c [2] [1, 1] [([3, 1], 1), ([2, 1, 1], 1)]
    (fun p _ => by
      show symMul 2 2 (schur [2]) (schur [1, 1]) p = _
      rw [part4a]
      simp) π
  rw [this]
  show (if h : ([3, 1] : List ℕ).sum = [2].sum + [1, 1].sum then
      (1 : Int) * jtChar [3, 1] (Equiv.permCongr (finCongr h).symm π) else 0) +
    ((if h : ([2, 1, 1] : List ℕ).sum = [2].sum + [1, 1].sum then
      (1 : Int) * jtChar [2, 1, 1] (Equiv.permCongr (finCongr h).symm π) else 0) + 0) = _
  split_ifs with h1 h2
  · simp only [one_mul, add_zero]
    rfl
  · exact absurd rfl h2
  · exact absurd rfl h1
  · exact absurd rfl h1

theorem rp_one {d k : ℕ} (A : Finset (Fin d)) (h : A.card = k)
    (hinv : ∀ x, x ∈ A ↔ (1 : Perm (Fin d)) x ∈ A) :
    restrictPerm (1 : Perm (Fin d)) A h hinv = (1 : Perm (Fin k)) :=
  rp_eq _ _ _ _ 1 fun _ => rfl

theorem indProd_one {d1 d2 : ℕ} (χ1 : Perm (Fin d1) → Int) (χ2 : Perm (Fin d2) → Int) :
    indProd χ1 χ2 1 = ∑ A : Finset (Fin (d1 + d2)), if A.card = d1 then χ1 1 * χ2 1 else 0 := by
  unfold indProd
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : A.card = d1
  · rw [dif_pos ⟨h, fun x => Iff.rfl⟩, if_pos h, rp_one, rp_one]
  · rw [dif_neg (fun h' => h h'.1), if_neg h]

theorem young_cast (α : List ℕ) {d : ℕ} (h : α.sum = d) (π : Perm (Fin d)) :
    youngChar α (Equiv.permCongr (finCongr h).symm π) = YA π α Finset.univ := by
  rw [cvv_cast' h (youngChar α) π, cvv_young]

theorem jt2 : jtChar [2] 1 = 1 := by
  unfold jtChar
  simp only [young_cast]
  decide

theorem jt11 : jtChar [1, 1] 1 = 1 := by
  unfold jtChar
  simp only [young_cast]
  decide

theorem part4c : indProd (jtChar [2]) (jtChar [1, 1]) 1 = 6 := by
  rw [indProd_one, jt2, jt11]
  decide

end OMA.S_mo_439133

theorem OMA.solution : type_of% @OMA.S_mo_439133.main :=
  ⟨⟨fun χ1 χ2 h1 h2 => OMA.S_mo_439133.indProd_class χ1 χ2 h1 h2,
    fun χ1 χ2 h1 h2 π => OMA.S_mo_439133.indProd_comm' χ1 χ2 h1 h2 π,
    fun χ1 χ2 χ3 h1 h2 h3 π => OMA.S_mo_439133.indProd_assoc' χ1 χ2 χ3 h1 h2 h3 π,
    fun α β π => OMA.S_mo_439133.young_append α β π⟩,
   OMA.S_mo_439133.part2,
   ⟨OMA.S_mo_439133.part3a, OMA.S_mo_439133.part3b, OMA.S_mo_439133.part3c⟩,
   ⟨OMA.S_mo_439133.part4a, OMA.S_mo_439133.part4b, OMA.S_mo_439133.part4c⟩⟩
