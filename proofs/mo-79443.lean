import OMAStatements.S_mo_79443
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Problem: Higher K-theory of Orlik-Solomon algebras (MathOverflow 79443)
-- Proves ∂² = 0, the basis formula for ∂ e_S, and the graded Leibniz rule for ∂ on wedge products.

namespace OMA.P_mo_79443

open OMA.S_mo_79443

private lemma neg_one_pow_add_two {k : Type} [CommRing k] (m t : ℕ) :
    (-1 : k) ^ (m + 2 * t) = (-1 : k) ^ m := by
  rw [pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_add_one {k : Type} [CommRing k] (m : ℕ) :
    (-1 : k) ^ (m + 1) = -((-1 : k) ^ m) := by
  rw [pow_succ]
  ring

private lemma pos_insert_self {n : ℕ} (U : Finset (Fin n)) (a : Fin n) :
    pos (insert a U) a = pos U a := by
  unfold pos
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inr hx, hlt⟩

private lemma pos_insert_of_lt {n : ℕ} (U : Finset (Fin n)) {a b : Fin n}
    (ha : a ∉ U) (hab : a < b) :
    pos (insert a U) b = pos U b + 1 := by
  unfold pos
  have h : (insert a U).filter (· < b) = insert a (U.filter (· < b)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hlt⟩
    · rintro (rfl | ⟨hx, hlt⟩)
      · exact ⟨Or.inl rfl, hab⟩
      · exact ⟨Or.inr hx, hlt⟩
  rw [h, Finset.card_insert_of_notMem]
  simp [ha]

private lemma pos_insert_of_gt {n : ℕ} (U : Finset (Fin n)) {a b : Fin n}
    (hba : b < a) :
    pos (insert a U) b = pos U b := by
  unfold pos
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd (lt_trans hba hlt) (lt_irrefl _)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inr hx, hlt⟩

private lemma pos_erase_self {n : ℕ} (S : Finset (Fin n)) (a : Fin n) :
    pos (S.erase a) a = pos S a := by
  unfold pos
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩
    exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩

private lemma boundary_sq_zero {k : Type} [CommRing k] {n : ℕ}
    (x : Finset (Fin n) → k) : boundary (boundary x) = 0 := by
  funext U
  simp only [boundary, Pi.zero_apply]
  have hexpand :
      ∑ a ∈ Uᶜ, (-1 : k) ^ pos U a *
          ∑ b ∈ (insert a U)ᶜ, (-1 : k) ^ pos (insert a U) b * x (insert b (insert a U)) =
        ∑ p ∈ (Uᶜ ×ˢ Uᶜ).filter (fun p => p.1 ≠ p.2),
          (-1 : k) ^ (pos U p.1 + pos (insert p.1 U) p.2) * x (insert p.2 (insert p.1 U)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsub : (insert a U)ᶜ = Uᶜ.filter (fun b => a ≠ b) := by
      ext b
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_filter, not_or]
      tauto
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rw [pow_add, mul_assoc]
    · rfl
  rw [hexpand]
  let S := (Uᶜ ×ˢ Uᶜ).filter (fun p => p.1 ≠ p.2)
  let f : Fin n × Fin n → k := fun p =>
    (-1 : k) ^ (pos U p.1 + pos (insert p.1 U) p.2) * x (insert p.2 (insert p.1 U))
  change ∑ p ∈ S, f p = 0
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hne⟩
    have hins : insert p.1 (insert p.2 U) = insert p.2 (insert p.1 U) := Finset.insert_comm _ _ _
    simp only [f, hins]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [pos_insert_of_lt U hp1 hlt, pos_insert_of_gt U hlt, add_comm (pos U p.2) (pos U p.1)]
      rw [← add_assoc, neg_one_pow_add_one]
      ring
    · rw [pos_insert_of_gt U hgt, pos_insert_of_lt U hp2 hgt, ← add_assoc,
        add_comm (pos U p.2) (pos U p.1), neg_one_pow_add_one]
      ring
  · intro p hp _
    simp only [S, Finset.mem_filter] at hp
    intro heq
    exact hp.2 (congrArg Prod.fst heq).symm
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2⟩
  · intro p _
    rfl

private lemma boundary_basis_apply {k : Type} [CommRing k] {n : ℕ}
    (S U : Finset (Fin n)) :
    boundary (basis k S) U = ∑ a ∈ S, if U = S.erase a then (-1 : k) ^ pos S a else 0 := by
  simp only [boundary, basis]
  by_cases h : ∃ a ∈ S, U = S.erase a
  · rcases h with ⟨a, haS, rfl⟩
    have haU : a ∈ (S.erase a)ᶜ := by simp
    have hlhs :
        ∑ b ∈ (S.erase a)ᶜ, (-1 : k) ^ pos (S.erase a) b * (if insert b (S.erase a) = S then 1 else 0) =
          (-1 : k) ^ pos S a := by
      rw [Finset.sum_eq_single a]
      · simp [Finset.insert_erase haS, pos_erase_self]
      · intro b hb hba
        have hne : insert b (S.erase a) ≠ S := by
          intro heq
          have ha_in : a ∈ insert b (S.erase a) := heq.symm ▸ haS
          simp [hba.symm] at ha_in
        simp [hne]
      · intro hna
        exact absurd haU hna
    have hrhs :
        ∑ b ∈ S, (if S.erase a = S.erase b then (-1 : k) ^ pos S b else 0) =
          (-1 : k) ^ pos S a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b hb hba
        have hne : S.erase a ≠ S.erase b := by
          intro heq
          have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
          rw [heq] at hb_in
          exact (Finset.notMem_erase b S) hb_in
        simp [hne]
      · intro hna
        exact absurd haS hna
    rw [hlhs, hrhs]
  · push Not at h
    have hlhs :
        ∑ a ∈ Uᶜ, (-1 : k) ^ pos U a * (if insert a U = S then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : insert a U ≠ S := by
        intro heq
        have haS : a ∈ S := heq ▸ Finset.mem_insert_self a U
        have haU : a ∉ U := Finset.mem_compl.mp ha
        have hUeq : U = S.erase a := by
          rw [← heq, Finset.erase_insert haU]
        exact h a haS hUeq
      simp [hne]
    have hrhs : ∑ a ∈ S, (if U = S.erase a then (-1 : k) ^ pos S a else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      simp [h a ha]
    rw [hlhs, hrhs]

private lemma wedge_basis_apply {k : Type} [CommRing k] {n : ℕ}
    (S T U : Finset (Fin n)) :
    wedge (basis k S) (basis k T) U =
      if Disjoint S T ∧ S ∪ T = U then (-1 : k) ^ invCount S T else 0 := by
  simp only [wedge, basis]
  rw [Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single T]
    · simp
    · intro T' _ hT'
      simp [hT']
    · intro h; exact absurd (Finset.mem_univ T) h
  · intro S' _ hS'
    refine Finset.sum_eq_zero fun T' _ => ?_
    simp [hS']
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma invCount_erase_left {n : ℕ} (S T : Finset (Fin n)) {c : Fin n} (hc : c ∈ S) :
    invCount S T = invCount (S.erase c) T + (T.filter (· < c)).card := by
  unfold invCount
  rw [← Finset.add_sum_erase S (fun a => (T.filter (· < a)).card) hc, add_comm]

private lemma invCount_erase_right {n : ℕ} (S T : Finset (Fin n)) {c : Fin n} (hc : c ∈ T) :
    invCount S T = invCount S (T.erase c) + (S.filter (c < ·)).card := by
  unfold invCount
  have hterm : ∀ a ∈ S,
      (T.filter (· < a)).card = ((T.erase c).filter (· < a)).card + (if c < a then 1 else 0) := by
    intro a _
    by_cases hca : c < a
    · have h1 : T.filter (· < a) = insert c ((T.erase c).filter (· < a)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hxT, hxa⟩
          by_cases hxc : x = c
          · exact Or.inl hxc
          · exact Or.inr ⟨⟨hxc, hxT⟩, hxa⟩
        · rintro (rfl | ⟨⟨_, hxT⟩, hxa⟩)
          · exact ⟨hc, hca⟩
          · exact ⟨hxT, hxa⟩
      rw [h1, Finset.card_insert_of_notMem, if_pos hca]
      simp
    · have h1 : T.filter (· < a) = (T.erase c).filter (· < a) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxT, hxa⟩
          exact ⟨⟨fun hxc => hca (hxc ▸ hxa), hxT⟩, hxa⟩
        · rintro ⟨⟨_, hxT⟩, hxa⟩
          exact ⟨hxT, hxa⟩
      rw [h1, if_neg hca, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

private lemma pos_union_disjoint {n : ℕ} {S T : Finset (Fin n)} (hd : Disjoint S T) (c : Fin n) :
    pos (S ∪ T) c = pos S c + pos T c := by
  unfold pos
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hd

private lemma card_split_not_mem {n : ℕ} (S : Finset (Fin n)) {c : Fin n} (hc : c ∉ S) :
    (S.filter (· < c)).card + (S.filter (c < ·)).card = S.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hne : x ≠ c := fun h => hc (h ▸ hx)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact lt_asymm hx1.2 hx2.2

private lemma card_split_mem {n : ℕ} (S : Finset (Fin n)) {c : Fin n} (hc : c ∈ S) :
    (S.filter (· < c)).card + 1 + (S.filter (c < ·)).card = S.card := by
  have h1 := card_split_not_mem (S.erase c) (Finset.notMem_erase c S)
  have hlt : (S.erase c).filter (· < c) = S.filter (· < c) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨ne_of_lt h2, h1⟩, h2⟩⟩
  have hgt : (S.erase c).filter (c < ·) = S.filter (c < ·) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨ne_of_gt h2, h1⟩, h2⟩⟩
  rw [hlt, hgt, Finset.card_erase_of_mem hc] at h1
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨c, hc⟩
  omega

private lemma wedge_boundary_left_apply {k : Type} [CommRing k] {n : ℕ}
    (S T U : Finset (Fin n)) :
    wedge (boundary (basis k S)) (basis k T) U =
      ∑ a ∈ S,
        if Disjoint (S.erase a) T ∧ (S.erase a) ∪ T = U then
          (-1 : k) ^ (invCount (S.erase a) T + pos S a)
        else 0 := by
  simp only [wedge, basis]
  trans (∑ S' : Finset (Fin n),
      if Disjoint S' T ∧ S' ∪ T = U then
        (-1 : k) ^ invCount S' T * boundary (basis k S) S'
      else 0)
  · refine Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.sum_eq_single T]
    · simp
    · intro T' _ hT'; simp [hT']
    · intro h; exact absurd (Finset.mem_univ T) h
  · simp_rw [boundary_basis_apply, Finset.mul_sum]
    have hswap :
        ∑ S' : Finset (Fin n),
            (if Disjoint S' T ∧ S' ∪ T = U then
              ∑ a ∈ S, (-1 : k) ^ invCount S' T * (if S' = S.erase a then (-1 : k) ^ pos S a else 0)
            else 0) =
          ∑ a ∈ S, ∑ S' : Finset (Fin n),
            if Disjoint S' T ∧ S' ∪ T = U then
              (-1 : k) ^ invCount S' T * (if S' = S.erase a then (-1 : k) ^ pos S a else 0)
            else 0 := by
      trans (∑ S' : Finset (Fin n), ∑ a ∈ S,
          if Disjoint S' T ∧ S' ∪ T = U then
            (-1 : k) ^ invCount S' T * (if S' = S.erase a then (-1 : k) ^ pos S a else 0)
          else 0)
      · refine Finset.sum_congr rfl fun S' _ => ?_
        split_ifs <;> simp
      · exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (S.erase a)]
    · by_cases h : Disjoint (S.erase a) T ∧ (S.erase a) ∪ T = U
      · simp [h, ← pow_add]
      · simp [h]
    · intro S' _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ (S.erase a)) h

private lemma wedge_boundary_right_apply {k : Type} [CommRing k] {n : ℕ}
    (S T U : Finset (Fin n)) :
    wedge (basis k S) (boundary (basis k T)) U =
      ∑ b ∈ T,
        if Disjoint S (T.erase b) ∧ S ∪ (T.erase b) = U then
          (-1 : k) ^ (invCount S (T.erase b) + pos T b)
        else 0 := by
  simp only [wedge, basis]
  rw [Finset.sum_eq_single S]
  · simp only [if_true, mul_one]
    simp_rw [boundary_basis_apply, Finset.mul_sum]
    have hswap :
        ∑ T' : Finset (Fin n),
            (if Disjoint S T' ∧ S ∪ T' = U then
              ∑ b ∈ T, (-1 : k) ^ invCount S T' * (if T' = T.erase b then (-1 : k) ^ pos T b else 0)
            else 0) =
          ∑ b ∈ T, ∑ T' : Finset (Fin n),
            if Disjoint S T' ∧ S ∪ T' = U then
              (-1 : k) ^ invCount S T' * (if T' = T.erase b then (-1 : k) ^ pos T b else 0)
            else 0 := by
      trans (∑ T' : Finset (Fin n), ∑ b ∈ T,
          if Disjoint S T' ∧ S ∪ T' = U then
            (-1 : k) ^ invCount S T' * (if T' = T.erase b then (-1 : k) ^ pos T b else 0)
          else 0)
      · refine Finset.sum_congr rfl fun T' _ => ?_
        split_ifs <;> simp
      · exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (T.erase b)]
    · by_cases h : Disjoint S (T.erase b) ∧ S ∪ (T.erase b) = U
      · simp [h, ← pow_add]
      · simp [h]
    · intro T' _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ (T.erase b)) h
  · intro S' _ hS'
    refine Finset.sum_eq_zero fun T' _ => ?_
    simp [hS']
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma graded_leibniz {k : Type} [CommRing k] {n : ℕ}
    (S T : Finset (Fin n)) :
    boundary (wedge (basis k S) (basis k T)) =
      wedge (boundary (basis k S)) (basis k T) +
        (-1 : k) ^ S.card • wedge (basis k S) (boundary (basis k T)) := by
  funext U
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [wedge_boundary_left_apply, wedge_boundary_right_apply]
  by_cases hd : Disjoint S T
  · have hwedge_eq : wedge (basis k S) (basis k T) = (-1 : k) ^ invCount S T • basis k (S ∪ T) := by
      funext V
      rw [wedge_basis_apply]
      simp only [Pi.smul_apply, smul_eq_mul, basis, hd, true_and]
      by_cases h1 : S ∪ T = V
      · simp [h1]
      · have h2 : V ≠ S ∪ T := Ne.symm h1
        simp [h1, h2]
    have hlhs : boundary (wedge (basis k S) (basis k T)) U =
        ∑ c ∈ S ∪ T, if U = (S ∪ T).erase c then (-1 : k) ^ (invCount S T + pos (S ∪ T) c) else 0 := by
      rw [hwedge_eq]
      have hscale : boundary ((-1 : k) ^ invCount S T • basis k (S ∪ T)) U =
          (-1 : k) ^ invCount S T * boundary (basis k (S ∪ T)) U := by
        simp only [boundary, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [hscale, boundary_basis_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · rw [← pow_add]
      · rw [mul_zero]
    rw [hlhs, Finset.sum_union hd, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hcT : c ∉ T := Finset.disjoint_left.mp hd hc
      have hd' : Disjoint (S.erase c) T := hd.mono_left (Finset.erase_subset c S)
      have hunion : (S.erase c) ∪ T = (S ∪ T).erase c := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (⟨hxc, hxS⟩ | hxT)
          · exact ⟨hxc, Or.inl hxS⟩
          · exact ⟨fun h => hcT (h ▸ hxT), Or.inr hxT⟩
        · rintro ⟨hxc, hxS | hxT⟩
          · exact Or.inl ⟨hxc, hxS⟩
          · exact Or.inr hxT
      rw [hunion]
      simp only [hd', true_and]
      by_cases hU : U = (S ∪ T).erase c
      · rw [if_pos hU, if_pos hU.symm]
        rw [invCount_erase_left S T hc, pos_union_disjoint hd c]
        have hexp :
            invCount (S.erase c) T + (T.filter (· < c)).card + (pos S c + pos T c) =
              invCount (S.erase c) T + pos S c + 2 * (T.filter (· < c)).card := by
          unfold pos; omega
        rw [hexp, neg_one_pow_add_two]
      · rw [if_neg hU, if_neg (Ne.symm hU)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hcS : c ∉ S := Finset.disjoint_right.mp hd hc
      have hd' : Disjoint S (T.erase c) := hd.mono_right (Finset.erase_subset c T)
      have hunion : S ∪ (T.erase c) = (S ∪ T).erase c := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (hxS | ⟨hxc, hxT⟩)
          · exact ⟨fun h => hcS (h ▸ hxS), Or.inl hxS⟩
          · exact ⟨hxc, Or.inr hxT⟩
        · rintro ⟨hxc, hxS | hxT⟩
          · exact Or.inl hxS
          · exact Or.inr ⟨hxc, hxT⟩
      rw [hunion]
      simp only [hd', true_and]
      by_cases hU : U = (S ∪ T).erase c
      · rw [if_pos hU, if_pos hU.symm, ← pow_add]
        rw [invCount_erase_right S T hc, pos_union_disjoint hd c]
        have hsplit := card_split_not_mem S hcS
        have hexp :
            invCount S (T.erase c) + (S.filter (c < ·)).card + (pos S c + pos T c) =
              S.card + (invCount S (T.erase c) + pos T c) := by
          unfold pos at *; omega
        rw [hexp]
      · rw [if_neg hU, if_neg (Ne.symm hU), mul_zero]
  · have hwedge_zero : wedge (basis k S) (basis k T) = 0 := by
      funext V
      rw [wedge_basis_apply]
      simp [hd]
    rw [hwedge_zero]
    have hlhs0 : boundary (0 : Finset (Fin n) → k) U = 0 := by simp [boundary]
    rw [hlhs0]
    have hnonempty : (S ∩ T).Nonempty := Finset.not_disjoint_iff.mp hd |> fun ⟨c, hcS, hcT⟩ =>
      ⟨c, Finset.mem_inter.mpr ⟨hcS, hcT⟩⟩
    by_cases hcard : (S ∩ T).card = 1
    · rcases Finset.card_eq_one.mp hcard with ⟨c, hST⟩
      have hcS : c ∈ S := (Finset.mem_inter.mp (hST ▸ Finset.mem_singleton_self c)).1
      have hcT : c ∈ T := (Finset.mem_inter.mp (hST ▸ Finset.mem_singleton_self c)).2
      have hdisj_left : ∀ a ∈ S, Disjoint (S.erase a) T ↔ a = c := by
        intro a haS
        constructor
        · intro hda
          by_contra hac
          have hc_er : c ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hac, hcS⟩
          exact Finset.disjoint_left.mp hda hc_er hcT
        · rintro rfl
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hx_inter : x ∈ S ∩ T := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1).2, hx2⟩
          rw [hST, Finset.mem_singleton] at hx_inter
          exact (Finset.mem_erase.mp hx1).1 hx_inter
      have hdisj_right : ∀ b ∈ T, Disjoint S (T.erase b) ↔ b = c := by
        intro b hbT
        constructor
        · intro hdb
          by_contra hbc
          have hc_er : c ∈ T.erase b := Finset.mem_erase.mpr ⟨Ne.symm hbc, hcT⟩
          exact Finset.disjoint_right.mp hdb hc_er hcS
        · rintro rfl
          rw [Finset.disjoint_right]
          intro x hx1 hx2
          have hx_inter : x ∈ S ∩ T := Finset.mem_inter.mpr ⟨hx2, (Finset.mem_erase.mp hx1).2⟩
          rw [hST, Finset.mem_singleton] at hx_inter
          exact (Finset.mem_erase.mp hx1).1 hx_inter
      have hsum1 :
          (∑ a ∈ S, if Disjoint (S.erase a) T ∧ (S.erase a) ∪ T = U then
              (-1 : k) ^ (invCount (S.erase a) T + pos S a) else 0) =
            if S ∪ T = U then (-1 : k) ^ (invCount (S.erase c) T + pos S c) else 0 := by
        rw [Finset.sum_eq_single c]
        · have hunion : (S.erase c) ∪ T = S ∪ T := by
            ext x; simp only [Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (⟨_, hxS⟩ | hxT); exact Or.inl hxS; exact Or.inr hxT
            · rintro (hxS | hxT)
              · by_cases hxc : x = c
                · exact Or.inr (hxc ▸ hcT)
                · exact Or.inl ⟨hxc, hxS⟩
              · exact Or.inr hxT
          rw [hunion]
          simp [(hdisj_left c hcS).mpr rfl]
        · intro a haS hac
          have hnd : ¬ Disjoint (S.erase a) T := fun h => hac ((hdisj_left a haS).mp h)
          simp [hnd]
        · intro h; exact absurd hcS h
      have hsum2 :
          (∑ b ∈ T, if Disjoint S (T.erase b) ∧ S ∪ (T.erase b) = U then
              (-1 : k) ^ (invCount S (T.erase b) + pos T b) else 0) =
            if S ∪ T = U then (-1 : k) ^ (invCount S (T.erase c) + pos T c) else 0 := by
        rw [Finset.sum_eq_single c]
        · have hunion : S ∪ (T.erase c) = S ∪ T := by
            ext x; simp only [Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (hxS | ⟨_, hxT⟩); exact Or.inl hxS; exact Or.inr hxT
            · rintro (hxS | hxT)
              · exact Or.inl hxS
              · by_cases hxc : x = c
                · exact Or.inl (hxc ▸ hcS)
                · exact Or.inr ⟨hxc, hxT⟩
          rw [hunion]
          simp [(hdisj_right c hcT).mpr rfl]
        · intro b hbT hbc
          have hnd : ¬ Disjoint S (T.erase b) := fun h => hbc ((hdisj_right b hbT).mp h)
          simp [hnd]
        · intro h; exact absurd hcT h
      rw [hsum1, hsum2]
      by_cases hU : S ∪ T = U
      · rw [if_pos hU, if_pos hU, ← pow_add]
        have hi1 := invCount_erase_right (S.erase c) T hcT
        have hi2 := invCount_erase_left S (T.erase c) hcS
        have hgt : ((S.erase c).filter (c < ·)).card = (S.filter (c < ·)).card := by
          congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨ne_of_gt h2, h1⟩, h2⟩⟩
        have hlt : ((T.erase c).filter (· < c)).card = pos T c := pos_erase_self T c
        have hsplit := card_split_mem S hcS
        have hexp :
            S.card + (invCount S (T.erase c) + pos T c) =
              (invCount (S.erase c) T + pos S c + 1) + 2 * pos T c := by
          rw [hi1, hi2, hgt, hlt]
          unfold pos at *; omega
        rw [hexp, neg_one_pow_add_two, neg_one_pow_add_one]
        ring
      · rw [if_neg hU, if_neg hU, mul_zero, add_zero]
    · have hge2 : 2 ≤ (S ∩ T).card := by
        have hpos : 1 ≤ (S ∩ T).card := Finset.one_le_card.mpr hnonempty
        omega
      have hsum1 :
          (∑ a ∈ S, if Disjoint (S.erase a) T ∧ (S.erase a) ∪ T = U then
              (-1 : k) ^ (invCount (S.erase a) T + pos S a) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hnd : ¬ Disjoint (S.erase a) T := by
          intro hda
          have hsub : S ∩ T ⊆ {a} := by
            intro x hx
            rw [Finset.mem_inter] at hx
            rw [Finset.mem_singleton]
            by_contra hxa
            exact Finset.disjoint_left.mp hda (Finset.mem_erase.mpr ⟨hxa, hx.1⟩) hx.2
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        simp [hnd]
      have hsum2 :
          (∑ b ∈ T, if Disjoint S (T.erase b) ∧ S ∪ (T.erase b) = U then
              (-1 : k) ^ (invCount S (T.erase b) + pos T b) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnd : ¬ Disjoint S (T.erase b) := by
          intro hdb
          have hsub : S ∩ T ⊆ {b} := by
            intro x hx
            rw [Finset.mem_inter] at hx
            rw [Finset.mem_singleton]
            by_contra hxb
            exact Finset.disjoint_right.mp hdb (Finset.mem_erase.mpr ⟨hxb, hx.2⟩) hx.1
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        simp [hnd]
      rw [hsum1, hsum2, mul_zero, add_zero]

end OMA.P_mo_79443

open OMA.S_mo_79443 OMA.P_mo_79443 in
theorem OMA.solution : type_of% @OMA.S_mo_79443.main := by
  intro k _ n x S T
  exact ⟨boundary_sq_zero x, boundary_basis_apply S, graded_leibniz S T⟩
