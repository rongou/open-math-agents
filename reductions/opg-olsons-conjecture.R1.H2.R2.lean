import OMAReductions.R_opg_olsons_conjecture_R1
import Mathlib

-- Reduction opg-olsons-conjecture.R1.H2.R2
-- of step opg-olsons-conjecture.R1.H2

open scoped List

namespace OMA.R_opg_olsons_conjecture_R1_H2_R2

private theorem identity_infix {G : Type*} [Group G] [Fintype G] (l : List G)
    (hl : Fintype.card G ≤ l.length) :
    ∃ A B C : List G, l = A ++ B ++ C ∧ 0 < B.length ∧
      B.length ≤ Fintype.card G ∧ B.prod = 1 := by
  let prefixes : Fin (Fintype.card G + 1) → G := fun i => (l.take i).prod
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp
    (Fintype.not_injective_of_card_lt prefixes (by simp))
  have build (i j : ℕ) (hij : i < j) (hj : j ≤ Fintype.card G)
      (he : (l.take i).prod = (l.take j).prod) :
      ∃ A B C : List G, l = A ++ B ++ C ∧ 0 < B.length ∧
        B.length ≤ Fintype.card G ∧ B.prod = 1 := by
    let B := (l.drop i).take (j-i)
    have hsplit : l.take i ++ B = l.take j := by
      simpa [B, List.take_take, Nat.min_eq_left hij.le, List.drop_take]
        using List.take_append_drop i (l.take j)
    have hlen : B.length = j-i := by
      simp [B, Nat.min_eq_left (show j-i ≤ l.length-i by omega)]
    refine ⟨l.take i, B, l.drop j, ?_, ?_, ?_, ?_⟩
    · rw [hsplit, List.take_append_drop]
    · omega
    · omega
    · apply mul_left_cancel (a := (l.take i).prod)
      rw [← List.prod_append, hsplit, mul_one]
      exact he.symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact build i j h (by omega) he
  · exact build j i h (by omega) he.symm

private theorem reinsert {G : Type*} [Group G] {A B C w : List G}
    (h : w <+ A ++ C) (hB : B.prod = 1) :
    ∃ v : List G, v <+ A ++ B ++ C ∧ v.length = w.length + B.length ∧ v.prod = w.prod := by
  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp h
  exact ⟨w₁ ++ B ++ w₂, (h₁.append (List.Sublist.refl _)).append h₂,
    by simp; omega, by simp [hB]⟩

/-- Select a product-one sublist whose length lies between a target and the group order. -/
private theorem identity_interval {G : Type*} [Group G] [Fintype G]
    (t : ℕ) (ht : t ≤ Fintype.card G) (hu : 2*t-2 ≤ Fintype.card G)
    (l : List G) (hl : Fintype.card G + t - 1 ≤ l.length) :
    ∃ w : List G, w <+ l ∧ t ≤ w.length ∧ w.length ≤ Fintype.card G ∧ w.prod = 1 := by
  by_cases ht0 : t = 0
  · subst t
    exact ⟨[], List.nil_sublist _, by simp, by simp, by simp⟩
  by_cases ht1 : t = 1
  · subst t
    obtain ⟨A,B,C,rfl,hBn,hBl,hBp⟩ := identity_infix l (by omega)
    exact ⟨B, by simpa using ((List.nil_sublist A).append (List.Sublist.refl B)).append (List.nil_sublist C),
      hBn, hBl, hBp⟩
  have loop : ∀ (s : ℕ) (l : List G), s ≤ t → Fintype.card G + s - 1 ≤ l.length →
      ∃ w : List G, w <+ l ∧ w.prod = 1 ∧
        ((t ≤ w.length ∧ w.length ≤ Fintype.card G) ∨
         (s ≤ w.length ∧ w.length ≤ s + (t - 2))) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro l hs hl
      by_cases hz : s = 0
      · subst s
        exact ⟨[], List.nil_sublist _, rfl, Or.inr ⟨by simp, by simp⟩⟩
      obtain ⟨A,B,C,rfl,hBn,hBl,hBp⟩ := identity_infix l (by omega)
      have hbsub : B <+ A ++ B ++ C :=
        by simpa using ((List.nil_sublist A).append (List.Sublist.refl B)).append (List.nil_sublist C)
      by_cases hbig : t ≤ B.length
      · exact ⟨B, hbsub, hBp, Or.inl ⟨hbig,hBl⟩⟩
      by_cases hmediate : s ≤ B.length
      · exact ⟨B, hbsub, hBp, Or.inr ⟨hmediate, by omega⟩⟩
      have hlen : Fintype.card G + (s-B.length) - 1 ≤ (A++C).length := by
        simp only [List.length_append] at hl ⊢
        omega
      obtain ⟨w,hw,hwprod,hwlen⟩ := ih (s-B.length) (by omega) (A++C) (by omega) hlen
      rcases hwlen with hlarge | ⟨hwlo,hwhi⟩
      · have hsub : A ++ C <+ A ++ B ++ C :=
          by simpa using ((List.Sublist.refl A).append (List.nil_sublist B)).append (List.Sublist.refl C)
        exact ⟨w, hw.trans hsub, hwprod, Or.inl hlarge⟩
      · obtain ⟨v,hv,hvl,hvp⟩ := reinsert hw hBp
        exact ⟨v,hv,hvp.trans hwprod,Or.inr ⟨by omega,by omega⟩⟩
  obtain ⟨w, hsub, hprod, hw⟩ := loop t l le_rfl hl
  exact ⟨w, hsub, hw.elim And.left And.left, hw.elim And.right (fun h => by omega), hprod⟩

private theorem pad {G : Type*} [Group G] [DecidableEq G] (l : List G) :
    ∀ (w : List G) (k : ℕ), w <+ l.filter (fun g => !(g == 1)) → k ≤ l.count 1 →
      ∃ v : List G, v <+ l ∧ v.length = w.length + k ∧ v.prod = w.prod := by
  induction l with
  | nil =>
    intro w k hw hk
    have h : w = [] := List.sublist_nil.mp (by simpa using hw)
    have hk0 : k = 0 := by simpa using hk
    subst w
    subst k
    exact ⟨[], List.nil_sublist _, rfl, rfl⟩
  | cons a l ih =>
    intro w k hw hk
    by_cases ha : a = 1
    · subst a
      have hw' : w <+ l.filter (fun g => !(g == 1)) := by simpa using hw
      cases k with
      | zero =>
        obtain ⟨v,hv,hvl,hvp⟩ := ih w 0 hw' (Nat.zero_le _)
        exact ⟨v,hv.cons _,hvl,hvp⟩
      | succ k =>
        have hk' : k ≤ l.count 1 := by simpa [List.count_cons] using hk
        obtain ⟨v,hv,hvl,hvp⟩ := ih w k hw' hk'
        exact ⟨1::v,hv.cons_cons _,by simp [hvl]; omega,by simp [hvp]⟩
    · have hw' : w <+ a :: l.filter (fun g => !(g == 1)) := by simpa [ha] using hw
      have hk' : k ≤ l.count 1 := by simpa [List.count_cons, ha] using hk
      rcases List.sublist_cons_iff.mp hw' with hskip | ⟨tail, he, htail⟩
      · obtain ⟨v,hv,hvl,hvp⟩ := ih w k hskip hk'
        exact ⟨v,hv.cons _,hvl,hvp⟩
      · subst w
        obtain ⟨v,hv,hvl,hvp⟩ := ih tail k htail hk'
        exact ⟨a::v,hv.cons_cons _,by simp [hvl]; omega,by simp [hvp]⟩

/-- Exact Olson length when the identity occurs at least half the group order minus one. -/
private theorem of_many_identities {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (l : List G) (hl : 2 * Fintype.card G - 1 ≤ l.length)
    (hr : Fintype.card G ≤ 2 * l.count 1 + 2) :
    ∃ w : List G, w <+ l ∧ w.length = Fintype.card G ∧ w.prod = 1 := by
  let n := Fintype.card G
  let r := l.count 1
  by_cases h : n ≤ r
  · obtain ⟨w, hw, hwl, hwp⟩ := pad l [] n (List.nil_sublist _) h
    exact ⟨w,hw,by simpa using hwl,hwp⟩
  · let l' := l.filter (fun g => !(g == 1))
    have hlen : l.length = r + l'.length := by
      simpa [r, l', List.count_eq_length_filter] using
        (l.length_eq_length_filter_add (fun g => g == 1))
    have hr' : n ≤ 2*r+2 := hr
    have hl' : 2*n-1 ≤ l.length := hl
    obtain ⟨u,hu,hulo,huhi,hup⟩ :=
      identity_interval (n-r) (by omega) (by omega) l' (by omega)
    obtain ⟨w,hw,hwl,hwp⟩ := pad l u (n-u.length) hu (by omega)
    exact ⟨w,hw,by omega,hwp.trans hup⟩

private theorem translated_prod {G : Type*} [Group G] (c : G)
    (hc : ∀ x : G, c * x = x * c) (l : List G) :
    (l.map (fun x => c⁻¹ * x)).prod = (c⁻¹) ^ l.length * l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hcomm : Commute (c⁻¹) a := (show Commute c a from hc a).inv_left
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ']
    calc
      c⁻¹ * a * ((c⁻¹) ^ l.length * l.prod) =
          c⁻¹ * (a * (c⁻¹) ^ l.length) * l.prod := by simp [mul_assoc]
      _ = c⁻¹ * (c⁻¹) ^ l.length * (a * l.prod) := by
        rw [(hcomm.pow_left l.length).eq.symm]
        simp [mul_assoc]

/-- Frequency at least half the group order minus one suffices for any central element. -/
private theorem of_central_multiplicity {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (l : List G) (hl : 2 * Fintype.card G - 1 ≤ l.length) (c : G)
    (hc : ∀ x : G, c * x = x * c) (hr : Fintype.card G ≤ 2 * l.count c + 2) :
    ∃ w : List G, w <+ l ∧ w.length = Fintype.card G ∧ w.prod = 1 := by
  let l' := l.map (fun x => c⁻¹ * x)
  have hpred : (fun x : G => (c⁻¹ * x == 1)) = (· == c) := by
    funext x
    simp [inv_mul_eq_one, eq_comm]
  have hcount : l'.count 1 = l.count c := by
    simp [l', List.count_eq_length_filter, List.filter_map, Function.comp_def, hpred]
  obtain ⟨w, hw, hwl, hwp⟩ := of_many_identities l'
    (by simpa [l'] using hl) (by rwa [hcount])
  obtain ⟨v, hv, rfl⟩ := List.sublist_map_iff.mp hw
  have hlen : v.length = Fintype.card G := by simpa using hwl
  have hp := translated_prod c hc v
  rw [hwp, hlen, inv_pow, pow_card_eq_one, inv_one, one_mul] at hp
  exact ⟨v, hv, hlen, hp.symm⟩

/-- Central-frequency criterion in the registered increasing-index formulation. -/
private theorem of_central_multiplicity_fin {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 2 * Fintype.card G - 1 ≤ m) (a : Fin m → G) (c : G)
    (hc : ∀ x : G, c * x = x * c) (hr : Fintype.card G ≤ 2 * (List.ofFn a).count c + 2) :
    ∃ j : Fin (Fintype.card G) → Fin m, StrictMono j ∧
      (List.ofFn (fun i => a (j i))).prod = 1 := by
  obtain ⟨w, hw, hn, hp⟩ := of_central_multiplicity (List.ofFn a) (by simpa using hm) c hc hr
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hw
  have hl : (List.ofFn a).length = m := by simp
  let j : Fin (Fintype.card G) ↪o Fin m := ((Fin.castOrderIso hn.symm).toOrderEmbedding.trans e).trans
    (Fin.castOrderIso hl).toOrderEmbedding
  refine ⟨j, j.strictMono, ?_⟩
  have heq : List.ofFn (fun i => a (j i)) = w := calc
    List.ofFn (fun i => a (j i)) =
        List.ofFn (fun i : Fin w.length => a (j (Fin.cast hn i))) :=
      List.ofFn_congr hn.symm _
    _ = List.ofFn w.get := by
      congr 1
      funext i
      simpa [j, List.get_ofFn, Fin.castOrderIso, Fin.cast] using (he i).symm
    _ = w := List.ofFn_get w
  simpa only [heq] using hp

/-- Centerless groups with low identity multiplicity. -/
def H1 : Prop := by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (m : ℕ), Fintype.card G = m →
    (¬ ∀ x y : G, x * y = y * x) →
    (∀ c : G, (∀ x : G, c * x = x * c) → c = 1) →
    ∀ a : Fin (2 * m - 1) → G, 2 * (List.ofFn a).count 1 + 2 < m →
      ∃ j : Fin m → Fin (2 * m - 1), StrictMono j ∧
        (List.ofFn (fun i => a (j i))).prod = 1

/-- Groups with nontrivial center and low multiplicity for every central element. -/
def H2 : Prop := by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (m : ℕ), Fintype.card G = m →
    (¬ ∀ x y : G, x * y = y * x) →
    (∃ c : G, c ≠ 1 ∧ ∀ x : G, c * x = x * c) →
    ∀ a : Fin (2 * m - 1) → G,
      (∀ c : G, (∀ x : G, c * x = x * c) → 2 * (List.ofFn a).count c + 2 < m) →
      ∃ j : Fin m → Fin (2 * m - 1), StrictMono j ∧
        (List.ofFn (fun i => a (j i))).prod = 1

theorem main : H1 → H2 → OMA.R_opg_olsons_conjecture_R1.H2 := by
  classical
  intro centerless central G _ _ m hm hnoncomm a
  subst m
  by_cases hlarge : ∃ c : G, (∀ x : G, c * x = x * c) ∧
      Fintype.card G ≤ 2 * (List.ofFn a).count c + 2
  · obtain ⟨c, hc, hr⟩ := hlarge
    exact of_central_multiplicity_fin le_rfl a c hc hr
  have hsmall (c : G) (hc : ∀ x : G, c * x = x * c) :
      2 * (List.ofFn a).count c + 2 < Fintype.card G :=
    lt_of_not_ge (fun hr => hlarge ⟨c, hc, hr⟩)
  by_cases hcenter : ∃ c : G, c ≠ 1 ∧ ∀ x : G, c * x = x * c
  · exact central G _ rfl hnoncomm hcenter a hsmall
  · exact centerless G _ rfl hnoncomm
      (fun c hc => by simpa using fun hne => hcenter ⟨c, hne, hc⟩)
      a (hsmall 1 (by simp))

end OMA.R_opg_olsons_conjecture_R1_H2_R2
