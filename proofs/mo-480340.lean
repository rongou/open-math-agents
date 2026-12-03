import OMAStatements.S_mo_480340
import Mathlib

open Finset SimpleGraph Function
open scoped Classical

namespace OMA.S_mo_480340

private abbrev Decor (A : Type*) (L : ℕ) := Fin L ⊕ (Fin L ⊕ A)

private abbrev row {A : Type*} {L : ℕ} (r : Fin L) : Decor A L := Sum.inl r
private abbrev col {A : Type*} {L : ℕ} (c : Fin L) : Decor A L := Sum.inr (Sum.inl c)
private abbrev point {A : Type*} {L : ℕ} (x : A) : Decor A L := Sum.inr (Sum.inr x)

private def attached {A : Type*} {L : ℕ} (label : A → ℕ) (P : ℕ)
    (r : Fin L) (x : A) : Prop :=
  r.val = 0 ∨ P + label x + 1 ≤ r.val

private def decorated {A : Type*} [Fintype A] {L : ℕ} (G : SimpleGraph A)
    (label : A → ℕ) : SimpleGraph (Decor A L) where
  Adj
    | .inl r, .inl s => r ≠ s
    | .inl r, .inr (.inl c) => c ≤ r
    | .inr (.inl c), .inl r => c ≤ r
    | .inl r, .inr (.inr x) => attached label (Fintype.card A) r x
    | .inr (.inr x), .inl r => attached label (Fintype.card A) r x
    | .inr (.inr x), .inr (.inr y) => G.Adj x y
    | _, _ => False
  symm := ⟨by
    rintro (r | c | x) (s | d | y) h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (r | c | x) h
    · exact h rfl
    · exact h
    · exact G.loopless.irrefl x h⟩

private theorem degree_sum {A : Type*} [Fintype A] {L : ℕ}
    (G : SimpleGraph (Decor A L)) (x : Decor A L) :
    G.degree x =
      (univ.filter fun r : Fin L => G.Adj x (row r)).card +
      (univ.filter fun c : Fin L => G.Adj x (col c)).card +
      (univ.filter fun y : A => G.Adj x (point y)).card := by
  let R := (univ.filter fun r : Fin L => G.Adj x (row r)).image (row (A := A))
  let C := (univ.filter fun c : Fin L => G.Adj x (col c)).image (col (A := A))
  let P := (univ.filter fun y : A => G.Adj x (point y)).image (point (L := L))
  have he : G.neighborFinset x = R ∪ C ∪ P := by
    ext v
    rw [mem_neighborFinset]
    rcases v with r | c | y <;> simp [R, C, P, row, col, point]
  have hRC : Disjoint R C := Finset.disjoint_left.mpr fun v hv hw => by
    obtain ⟨r, -, rfl⟩ := mem_image.mp hv
    obtain ⟨c, -, he⟩ := mem_image.mp hw
    cases he
  have hRCP : Disjoint (R ∪ C) P := Finset.disjoint_left.mpr fun v hv hw => by
    obtain ⟨y, -, rfl⟩ := mem_image.mp hw
    rcases mem_union.mp hv with hr | hc
    · obtain ⟨r, -, he⟩ := mem_image.mp hr
      cases he
    · obtain ⟨c, -, he⟩ := mem_image.mp hc
      cases he
  rw [← card_neighborFinset_eq_degree, he, card_union_of_disjoint hRCP,
    card_union_of_disjoint hRC]
  dsimp [R, C, P]
  rw [card_image_of_injective _ (show Injective (row (A := A) (L := L)) from Sum.inl_injective),
    card_image_of_injective _ (show Injective (col (A := A) (L := L)) from Sum.inr_injective.comp Sum.inl_injective),
    card_image_of_injective _ (show Injective (point (A := A) (L := L)) from Sum.inr_injective.comp Sum.inr_injective)]

private theorem row_col_count {A : Type*} [Fintype A] {L : ℕ}
    (G : SimpleGraph A) (label : A → ℕ) (r : Fin L) :
    (univ.filter fun c : Fin L => (decorated G label).Adj (row r) (col c)).card =
      r.val + 1 := by
  have he : (univ.filter fun c : Fin L => (decorated G label).Adj (row r) (col c)) = Iic r := by
    ext c
    rw [mem_filter]
    simp [decorated]
  rw [he, Fin.card_Iic]

private theorem degree_row_gt {A : Type*} [Fintype A] [Nonempty A] {L : ℕ}
    (G : SimpleGraph A) (label : A → ℕ) (r : Fin L) :
    L < (decorated G label).degree (row r) := by
  rw [degree_sum, row_col_count]
  have hRow : (univ.filter fun s : Fin L => (decorated G label).Adj (row r) (row s)).card = L - 1 := by
    have he : (univ.filter fun s : Fin L => (decorated G label).Adj (row r) (row s)) =
        univ.erase r := by
      ext s
      rw [mem_filter]
      simp [decorated, ne_comm]
    simp [he]
  rw [hRow]
  by_cases hr : r.val = 0
  · have he : (univ.filter fun y : A => (decorated G label).Adj (row r) (point y)) = univ := by
      ext y
      rw [mem_filter]
      simp [decorated, attached, hr]
    rw [he, card_univ]
    have hp : 0 < Fintype.card A := Fintype.card_pos
    omega
  · omega

private theorem degree_col_le {A : Type*} [Fintype A] {L : ℕ}
    (G : SimpleGraph A) (label : A → ℕ) (c : Fin L) :
    (decorated G label).degree (col c) ≤ L := by
  rw [degree_sum]
  have h := card_filter_le (s := (univ : Finset (Fin L)))
    (fun r => (decorated G label).Adj (col c) (row r))
  have hc : (univ.filter fun d : Fin L => (decorated G label).Adj (col c) (col d)) = ∅ := by
    ext d; rw [mem_filter]; simp [decorated]
  have hp : (univ.filter fun y : A => (decorated G label).Adj (col c) (point y)) = ∅ := by
    ext y; rw [mem_filter]; simp [decorated]
  simp only [hc, hp, card_empty, add_zero]
  simpa only [card_univ, Fintype.card_fin] using h

private theorem degree_point_le {A : Type*} [Fintype A] {L : ℕ}
    (G : SimpleGraph A) (label : A → ℕ) (hL : ∀ x, Fintype.card A + label x + 1 < L) (x : A) :
    (decorated (L := L) G label).degree (point x) ≤ L := by
  rw [degree_sum]
  let t : Fin L := ⟨Fintype.card A + label x + 1, hL x⟩
  let z : Fin L := ⟨0, by have := hL x; omega⟩
  have hr : (univ.filter fun r : Fin L => (decorated G label).Adj (point x) (row r)) =
      insert z (Ici t) := by
    ext r
    rw [mem_filter]
    simp only [decorated, attached, mem_univ, true_and, mem_insert, mem_Ici]
    change r.val = 0 ∨ t.val ≤ r.val ↔ r = z ∨ t.val ≤ r.val
    simp [Fin.ext_iff, z]
  have hn : z ∉ Finset.Ici t := by
    rw [mem_Ici]
    change ¬ (Fintype.card A + label x + 1 ≤ 0)
    omega
  have hc : (univ.filter fun c : Fin L => (decorated G label).Adj (point x) (col c)) = ∅ := by
    ext c; rw [mem_filter]; simp [decorated]
  have hp := card_filter_le (s := (univ : Finset A)) (fun y => (decorated (L := L) G label).Adj (point x) (point y))
  simp only [card_univ] at hp
  rw [hr, hc, card_empty, add_zero, card_insert_of_notMem hn, Fin.card_Ici]
  change L - (Fintype.card A + label x + 1) + 1 + _ ≤ L
  have := hL x
  omega

private theorem decorated_aut {A : Type*} [Fintype A] [Nonempty A] {L : ℕ}
    (G : SimpleGraph A) (label : A → ℕ)
    (hL : ∀ x, Fintype.card A + label x + 1 < L) (hNbr : ∀ x, ∃ y, G.Adj x y)
    (e : decorated (L := L) G label ≃g decorated (L := L) G label) :
    (∀ r, e (row r) = row r) ∧ (∀ c, e (col c) = col c) ∧
      ∃ f : G ≃g G, (∀ x, label (f x) = label x) ∧ ∀ x, e (point x) = point (f x) := by
  let D := decorated (L := L) G label
  let isRow (x : Decor A L) := ∃ r, x = row r
  let isPoint (x : Decor A L) := ∃ a, x = point a
  let isCol (x : Decor A L) := ∃ c, x = col c
  have hR (x : Decor A L) : isRow x ↔ L < D.degree x := by
    rcases x with r | c | a
    · exact iff_of_true ⟨r, rfl⟩ (degree_row_gt G label r)
    · apply iff_of_false _ (not_lt_of_ge (degree_col_le G label c))
      rintro ⟨r, h⟩
      cases h
    · apply iff_of_false _ (not_lt_of_ge (degree_point_le G label hL a))
      rintro ⟨r, h⟩
      cases h
  have hP (x : Decor A L) : isPoint x ↔
      ¬ isRow x ∧ ∃ y, ¬ isRow y ∧ D.Adj x y := by
    rcases x with r | c | a
    · apply iff_of_false
      · rintro ⟨u, h⟩
        cases h
      · exact fun h => h.1 ⟨r, rfl⟩
    · apply iff_of_false
      · rintro ⟨u, h⟩
        cases h
      · rintro ⟨_, (r | d | y), hn, ha⟩
        · exact hn ⟨r, rfl⟩
        · exact ha
        · exact ha
    · apply iff_of_true ⟨a, rfl⟩
      obtain ⟨b, hab⟩ := hNbr a
      refine ⟨?_, point b, ?_, hab⟩ <;> rintro ⟨r, h⟩ <;> cases h
  have hC (x : Decor A L) : isCol x ↔ ¬ isRow x ∧ ¬ isPoint x := by
    cases x with
    | inl r => simp [isCol, isRow, row, col]
    | inr u =>
      cases u with
      | inl c => simp [isCol, isRow, isPoint, row, col, point]
      | inr a => simp [isCol, isPoint, col, point]
  have hr (x : Decor A L) : isRow (e x) ↔ isRow x := by
    rw [hR, hR]
    exact Iff.of_eq (congrArg (fun a => L < a) (e.degree_eq x))
  have hp (x : Decor A L) : isPoint (e x) ↔ isPoint x := by
    rw [hP, hP, hr]
    constructor
    · rintro ⟨hn, y, hny, hy⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      exact ⟨hn, z, fun hz => hny ((hr z).mpr hz), e.map_adj_iff.mp hy⟩
    · rintro ⟨hn, y, hny, hy⟩
      exact ⟨hn, e y, fun hz => hny ((hr y).mp hz), e.map_adj_iff.mpr hy⟩
  have hc (x : Decor A L) : isCol (e x) ↔ isCol x := by simp only [hC, hp, hr]
  let cols (x : Decor A L) := univ.filter fun v => isCol v ∧ D.Adj x v
  have hCols (r : Fin L) : (cols (row r)).card = r.val + 1 := by
    let T := univ.filter fun c : Fin L => D.Adj (row r) (col c)
    have he : cols (row r) = T.image col := by
      ext v
      rw [show v ∈ cols (row r) ↔ isCol v ∧ D.Adj (row r) v by
        unfold cols; rw [mem_filter]; simp, mem_image]
      constructor
      · rintro ⟨⟨c, rfl⟩, h⟩
        exact ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
      · rintro ⟨c, h, rfl⟩
        exact ⟨⟨c, rfl⟩, (mem_filter.mp h).2⟩
    rw [he, card_image_of_injective _ (show Injective (col (A := A) (L := L)) from
      Sum.inr_injective.comp Sum.inl_injective)]
    exact row_col_count G label r
  have hcount (x : Decor A L) : (cols (e x)).card = (cols x).card := by
    have he : (cols x).image e = cols (e x) := by
      ext v
      obtain ⟨u, rfl⟩ := e.surjective v
      unfold cols
      simp only [mem_image]
      rw [mem_filter]
      constructor
      · rintro ⟨y, hy, hyu⟩
        have hyu' := e.injective hyu
        subst y
        obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hy
        exact ⟨mem_univ _, (hc u).mpr h₁, e.map_adj_iff.mpr h₂⟩
      · rintro ⟨_, h₁, h₂⟩
        exact ⟨u, mem_filter.mpr ⟨mem_univ _, (hc u).mp h₁, e.map_adj_iff.mp h₂⟩, rfl⟩
    rw [← he, card_image_of_injective _ e.injective]
  have rowFix (r : Fin L) : e (row r) = row r := by
    obtain ⟨s, he⟩ := (hr (row r)).mpr ⟨r, rfl⟩
    have h := hcount (row r)
    rw [he, hCols, hCols] at h
    rw [he, Fin.ext (Nat.add_right_cancel h)]
  have colFix (c : Fin L) : e (col c) = col c := by
    obtain ⟨d, he⟩ := (hc (col c)).mpr ⟨c, rfl⟩
    have h (r : Fin L) : d ≤ r ↔ c ≤ r := by
      have h := e.map_adj_iff (v := row r) (w := col c)
      rw [rowFix, he] at h
      exact h
    rw [he, le_antisymm ((h c).mpr le_rfl) ((h d).mp le_rfl)]
  let f (x : A) := ((hp (point x)).mpr ⟨x, rfl⟩).choose
  have hf (x : A) : e (point x) = point (f x) := ((hp (point x)).mpr ⟨x, rfl⟩).choose_spec
  have hfbij : Bijective f := by
    constructor
    · intro x y h
      have hxy : point (L := L) x = point y := e.injective (by rw [hf, hf, h])
      exact Sum.inr_injective (Sum.inr_injective hxy)
    · intro y
      obtain ⟨u, hu⟩ := e.surjective (point y)
      have hpu : isPoint u := (hp u).mp ⟨y, hu⟩
      obtain ⟨x, rfl⟩ := hpu
      rw [hf] at hu
      exact ⟨x, Sum.inr_injective (Sum.inr_injective hu)⟩
  let F : G ≃g G :=
    { toEquiv := Equiv.ofBijective f hfbij
      map_rel_iff' := by
        intro x y
        have h := e.map_adj_iff (v := point x) (w := point y)
        rw [hf, hf] at h
        exact h }
  refine ⟨rowFix, colFix, F, ?_, hf⟩
  intro x
  have he (r : Fin L) : attached label (Fintype.card A) r (f x) ↔
      attached label (Fintype.card A) r x := by
    have h := e.map_adj_iff (v := row r) (w := point x)
    rw [rowFix, hf] at h
    exact h
  have h₁ := he ⟨Fintype.card A + label x + 1, hL x⟩
  have h₂ := he ⟨Fintype.card A + label (f x) + 1, hL (f x)⟩
  simp only [attached] at h₁ h₂
  change label (f x) = label x
  omega

private abbrev Payload (H : Type*) := H ⊕ ((H × H) ⊕ (H × H))
private abbrev core {H : Type*} (g : H) : Payload H := .inl g
private abbrev start {H : Type*} (g s : H) : Payload H := .inr (.inl (g,s))
private abbrev finish {H : Type*} (g s : H) : Payload H := .inr (.inr (g,s))

private def payload {H : Type*} [Group H] : SimpleGraph (Payload H) where
  Adj
    | .inl g, .inr (.inl (a,s)) => g = a
    | .inr (.inl (a,s)), .inl g => g = a
    | .inl g, .inr (.inr (a,s)) => g = a*s
    | .inr (.inr (a,s)), .inl g => g = a*s
    | .inr (.inl p), .inr (.inr q) => p = q
    | .inr (.inr p), .inr (.inl q) => q = p
    | _, _ => False
  symm := ⟨by
    rintro (g | ⟨a,s⟩ | ⟨a,s⟩) (h | ⟨b,t⟩ | ⟨b,t⟩) <;> exact id⟩
  loopless := ⟨by rintro (g | ⟨a,s⟩ | ⟨a,s⟩) <;> exact id⟩

private noncomputable def payloadLabel {H : Type*} [Fintype H] : Payload H → ℕ
  | .inl _ => 0
  | .inr (.inl (_,s)) => 1 + (Fintype.equivFin H s).val
  | .inr (.inr (_,s)) => 1 + Fintype.card H + (Fintype.equivFin H s).val

private theorem payload_label_lt {H : Type*} [Fintype H] [Group H] (x : Payload H) :
    payloadLabel x < 2 * Fintype.card H + 1 := by
  rcases x with g | ⟨g,s⟩ | ⟨g,s⟩ <;> simp only [payloadLabel]
  · omega
  · have := (Fintype.equivFin H s).isLt; omega
  · have := (Fintype.equivFin H s).isLt; omega

private theorem payload_nbr {H : Type*} [Group H] (x : Payload H) :
    ∃ y, payload.Adj x y := by
  rcases x with g | ⟨g,s⟩ | ⟨g,s⟩
  · exact ⟨start g 1, rfl⟩
  · exact ⟨finish g s, rfl⟩
  · exact ⟨start g s, rfl⟩

private def translate {H : Type*} [Group H] (h : H) : Payload H → Payload H
  | .inl g => core (h*g)
  | .inr (.inl (g,s)) => start (h*g) s
  | .inr (.inr (g,s)) => finish (h*g) s

private theorem translate_assoc {H : Type*} [Group H] (a b : H) (x : Payload H) :
    translate a (translate b x) = translate (a*b) x := by
  rcases x with g | ⟨g,s⟩ | ⟨g,s⟩ <;> simp [translate, mul_assoc]

private theorem translate_one {H : Type*} [Group H] (x : Payload H) :
    translate 1 x = x := by
  rcases x with g | ⟨g,s⟩ | ⟨g,s⟩ <;> simp [translate]

private theorem translate_adj {H : Type*} [Group H] (a : H) (x y : Payload H) :
    payload.Adj (translate a x) (translate a y) ↔ payload.Adj x y := by
  rcases x with g | ⟨g,s⟩ | ⟨g,s⟩ <;> rcases y with h | ⟨h,t⟩ | ⟨h,t⟩ <;>
    simp [translate, payload, mul_assoc]

private theorem translate_label {H : Type*} [Group H] [Fintype H] (a : H) (x : Payload H) :
    payloadLabel (translate a x) = payloadLabel x := by
  rcases x with g | ⟨g,s⟩ | ⟨g,s⟩ <;> rfl

private theorem payload_aut {H : Type*} [Group H] [Fintype H]
    (f : (payload (H := H)) ≃g payload)
    (hf : ∀ x, payloadLabel (f x) = payloadLabel x) :
    ∃ a, ∀ x, f x = translate a x := by
  have hCore (g : H) : ∃ h, f (core g) = core h := by
    have h := hf (core g)
    rcases he : f (core g) with a | ⟨a,s⟩ | ⟨a,s⟩
    · exact ⟨a, rfl⟩
    all_goals rw [he] at h; simp [payloadLabel] at h
  let m (g : H) := (hCore g).choose
  have hm (g : H) : f (core g) = core (m g) := (hCore g).choose_spec
  have hStart (g s : H) : f (start g s) = start (m g) s := by
    have h := hf (start g s)
    have ha := f.map_adj_iff.mpr (show payload.Adj (core g) (start g s) from rfl)
    rw [hm] at ha
    rcases he : f (start g s) with a | ⟨a,t⟩ | ⟨a,t⟩
    · rw [he] at h
      simp [payloadLabel] at h
      omega
    · rw [he] at h ha
      change m g = a at ha
      change 1 + (Fintype.equivFin H t).val = 1 + (Fintype.equivFin H s).val at h
      have hts : t = s := (Fintype.equivFin H).injective (Fin.ext (by omega))
      rw [ha, hts]
    · rw [he] at h
      change 1 + Fintype.card H + (Fintype.equivFin H t).val =
        1 + (Fintype.equivFin H s).val at h
      have := (Fintype.equivFin H s).isLt
      omega
  have hFinish (g s : H) : f (finish g s) = finish (m g) s := by
    have h := hf (finish g s)
    have ha := f.map_adj_iff.mpr (show payload.Adj (start g s) (finish g s) from rfl)
    rw [hStart] at ha
    rcases he : f (finish g s) with a | ⟨a,t⟩ | ⟨a,t⟩
    · rw [he] at h
      simp [payloadLabel] at h
      omega
    · rw [he] at ha
      exact False.elim ha
    · rw [he] at ha
      change (m g,s) = (a,t) at ha
      cases ha
      rfl
  have hm_mul (g s : H) : m (g*s) = m g*s := by
    have h := f.map_adj_iff.mpr (show payload.Adj (core (g*s)) (finish g s) from rfl)
    rw [hm, hFinish] at h
    exact h
  have hm_eq (g : H) : m g = m 1*g := by simpa using hm_mul 1 g
  refine ⟨m 1, ?_⟩
  rintro (g | ⟨g,s⟩ | ⟨g,s⟩)
  · rw [show Sum.inl g = core g from rfl, hm, hm_eq]; rfl
  · rw [show Sum.inr (Sum.inl (g,s)) = start g s from rfl, hStart, hm_eq]; rfl
  · rw [show Sum.inr (Sum.inr (g,s)) = finish g s from rfl, hFinish, hm_eq]; rfl

private def extendDecor {H : Type*} [Group H] {L : ℕ} (h : H) : Decor (Payload H) L → Decor (Payload H) L
  | .inl r => row r
  | .inr (.inl c) => col c
  | .inr (.inr p) => point (translate h p)

private theorem extendDecor_mul {H : Type*} [Group H] {L : ℕ} (h k : H)
    (x : Decor (Payload H) L) : extendDecor h (extendDecor k x) = extendDecor (h*k) x := by
  rcases x with r | c | a
  · rfl
  · rfl
  · simp [extendDecor, translate_assoc]

private theorem extendDecor_one {H : Type*} [Group H] {L : ℕ} (x : Decor (Payload H) L) :
    extendDecor 1 x = x := by
  rcases x with r | c | a
  · rfl
  · rfl
  · simp [extendDecor, translate_one]

private theorem extendDecor_adj {H : Type*} [Group H] [Fintype H] {L : ℕ} (h : H)
    (x y : Decor (Payload H) L) :
    (decorated payload payloadLabel).Adj (extendDecor h x) (extendDecor h y) ↔
      (decorated payload payloadLabel).Adj x y := by
  rcases x with r | c | a <;> rcases y with s | d | b <;>
    simp [extendDecor, decorated, attached, translate_adj, translate_label]

private def isolatedExtension {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | _, _ => False
  symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | x) h; exact h; exact G.loopless.irrefl x h⟩

private theorem isolatedExtension_automorphism {V : Type*} (G : SimpleGraph V)
    (hNbr : ∀ v, ∃ w, G.Adj v w) (e : isolatedExtension G ≃g isolatedExtension G) :
    e none = none ∧ ∃ f : G ≃g G, ∀ v, e (some v) = some (f v) := by
  have hnone : e none = none := by
    cases he : e none with
    | none => rfl
    | some v =>
      obtain ⟨w, hw⟩ := hNbr v
      obtain ⟨z, hz⟩ := e.surjective (some w)
      have h : (isolatedExtension G).Adj (e none) (e z) := by rw [he, hz]; exact hw
      exact False.elim (by cases z <;> exact e.map_adj_iff.mp h)
  have hs (v : V) : ∃ w, e (some v) = some w := by
    cases he : e (some v) with
    | none =>
      have h := e.injective (he.trans hnone.symm)
      cases h
    | some w => exact ⟨w,rfl⟩
  let f (v : V) := (hs v).choose
  have hf (v : V) : e (some v) = some (f v) := (hs v).choose_spec
  have hbij : Bijective f := by
    constructor
    · intro v w h
      exact Option.some.inj (e.injective (by rw [hf, hf, h]))
    · intro w
      obtain ⟨v,hv⟩ := e.surjective (some w)
      cases v with
      | none => rw [hnone] at hv; cases hv
      | some v => rw [hf] at hv; exact ⟨v, Option.some.inj hv⟩
  refine ⟨hnone, ⟨Equiv.ofBijective f hbij, ?_⟩, hf⟩
  intro v w
  have h := e.map_adj_iff (v := some v) (w := some w)
  rw [hf, hf] at h
  exact h

private theorem universal_realization (H : Type) [Group H] [Fintype H] :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (∃ v, ∀ w ≠ v, G.Adj v w) ∧
      ∃ φ : H →* Equiv.Perm (Fin n), Injective φ ∧
      ∀ σ, (∃ h, φ h = σ) ↔ ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
  let L := Fintype.card (Payload H) + 2 * Fintype.card H + 2
  let V := Decor (Payload H) L
  let D : SimpleGraph V := decorated payload payloadLabel
  let I := isolatedExtension D
  let C := Iᶜ
  have hL (x : Payload H) : Fintype.card (Payload H) + payloadLabel x + 1 < L := by
    have := payload_label_lt x
    dsimp [L]
    omega
  have hNbr (v : V) : ∃ w, D.Adj v w := by
    rcases v with r | c | p
    · exact ⟨col r, le_rfl⟩
    · exact ⟨row c, le_rfl⟩
    · exact ⟨row ⟨0, by dsimp [L]; omega⟩, Or.inl rfl⟩
  let act (h : H) : Option V → Option V := Option.map (extendDecor h)
  have ha_one (v : Option V) : act 1 v = v := by
    cases v <;> simp [act, extendDecor_one]
  have ha_mul (h k : H) (v : Option V) : act h (act k v) = act (h*k) v := by
    cases v <;> simp [act, extendDecor_mul]
  have haI (h : H) (x y : Option V) : I.Adj (act h x) (act h y) ↔ I.Adj x y := by
    cases x <;> cases y <;> simp [act, I, isolatedExtension, D, extendDecor_adj]
  let aperm (h : H) : Equiv.Perm (Option V) :=
    { toFun := act h
      invFun := act h⁻¹
      left_inv := fun v => by rw [ha_mul, inv_mul_cancel, ha_one]
      right_inv := fun v => by rw [ha_mul, mul_inv_cancel, ha_one] }
  let n := Fintype.card (Option V)
  let e : Option V ≃ Fin n := Fintype.equivFin (Option V)
  let G := C.comap e.symm
  let φ : H →* Equiv.Perm (Fin n) :=
    { toFun := fun h => (e.symm.trans (aperm h)).trans e
      map_one' := by
        apply Equiv.ext
        intro x
        change e (act 1 (e.symm x)) = x
        rw [ha_one, e.apply_symm_apply]
      map_mul' := by
        intro h k
        apply Equiv.ext
        intro x
        change e (act (h*k) (e.symm x)) = e (act h (e.symm (e (act k (e.symm x)))))
        rw [e.symm_apply_apply, ha_mul] }
  refine ⟨n, G, ⟨e none, ?_⟩, φ, ?_, ?_⟩
  · intro w hw
    change C.Adj (e.symm (e none)) (e.symm w)
    rw [e.symm_apply_apply]
    change none ≠ e.symm w ∧ ¬ I.Adj none (e.symm w)
    refine ⟨?_, ?_⟩
    · intro he
      apply hw
      rw [he, e.apply_symm_apply]
    · cases e.symm w <;> exact id
  · intro h k heq
    have he := congrArg (fun σ : Equiv.Perm (Fin n) => σ (e (some (point (core 1))))) heq
    change e (act h (e.symm (e (some (point (core 1)))))) =
      e (act k (e.symm (e (some (point (core 1)))))) at he
    simp only [e.symm_apply_apply] at he
    have he := e.injective he
    change some (point (core (h*1))) = some (point (core (k*1))) at he
    simpa using Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (Option.some.inj he)))
  · intro σ
    let τ : Equiv.Perm (Option V) := (e.trans σ).trans e.symm
    have hconj (x : Option V) : e (τ x) = σ (e x) := e.apply_symm_apply _
    have hφ (h : H) (x : Option V) : φ h (e x) = e (act h x) := by
      change e (act h (e.symm (e x))) = _
      rw [e.symm_apply_apply]
    have hcompl (p : Equiv.Perm (Option V)) :
        (∀ x y, C.Adj (p x) (p y) ↔ C.Adj x y) ↔
          ∀ x y, I.Adj (p x) (p y) ↔ I.Adj x y := by
      constructor <;> intro h x y
      · by_cases hxy : x = y
        · subst y
          simp
        · have hp : p x ≠ p y := fun hh => hxy (p.injective hh)
          have hh := h x y
          change (p x ≠ p y ∧ ¬ I.Adj (p x) (p y)) ↔ x ≠ y ∧ ¬ I.Adj x y at hh
          exact not_iff_not.mp (by simpa [hp, hxy] using hh)
      · change (p x ≠ p y ∧ ¬ I.Adj (p x) (p y)) ↔ x ≠ y ∧ ¬ I.Adj x y
        rw [p.injective.ne_iff, h]
    constructor
    · rintro ⟨h,rfl⟩ x y
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      change C.Adj (e.symm (φ h (e x))) (e.symm (φ h (e y))) ↔
        C.Adj (e.symm (e x)) (e.symm (e y))
      simp only [hφ, e.symm_apply_apply]
      exact (hcompl (aperm h)).mpr (haI h) x y
    · intro h
      have hC (x y : Option V) : C.Adj (τ x) (τ y) ↔ C.Adj x y := by
        have hh := h (e x) (e y)
        change C.Adj (e.symm (σ (e x))) (e.symm (σ (e y))) ↔
          C.Adj (e.symm (e x)) (e.symm (e y)) at hh
        change C.Adj (e.symm (σ (e x))) (e.symm (σ (e y))) ↔ C.Adj x y
        simpa only [e.symm_apply_apply] using hh
      let E : I ≃g I := ⟨τ, fun {x y} => (hcompl τ).mp hC x y⟩
      obtain ⟨hNone, F, hF⟩ := isolatedExtension_automorphism D hNbr E
      obtain ⟨hRow, hCol, P, hLabel, hPoint⟩ := decorated_aut payload payloadLabel hL payload_nbr F
      obtain ⟨a, ha⟩ := payload_aut P hLabel
      have hact (v : V) : F v = extendDecor a v := by
        rcases v with r | c | x
        · exact hRow r
        · exact hCol c
        · rw [show Sum.inr (Sum.inr x) = point x from rfl, hPoint, ha]; rfl
      have heq (x : Option V) : τ x = act a x := by
        cases x with
        | none => exact hNone
        | some v =>
          change E (some v) = some (extendDecor a v)
          rw [hF, hact]
      refine ⟨a, ?_⟩
      apply Equiv.ext
      intro x
      obtain ⟨x,rfl⟩ := e.surjective x
      rw [hφ, ← heq, hconj]

end OMA.S_mo_480340

open OMA.S_mo_480340

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480340.main) := by
  intro h
  refine h (fun n G => ∃ v, ∀ w ≠ v, G.Adj v w) ?_ ?_ 0 ?_
  · intro n m G G' hG hc
    obtain ⟨v,hv⟩ := hG
    obtain ⟨a,b,hab,q,hq,_,ha⟩ := hc
    refine ⟨q v, ?_⟩
    intro w hw
    obtain ⟨x,rfl⟩ := hq w
    exact (ha _ _).mpr ⟨Ne.symm hw, v, x, rfl, rfl, hv x (fun hx => hw (congrArg q hx))⟩
  · intro H _ _
    let := Fintype.ofFinite H
    exact universal_realization H
  · intro r hr
    refine ⟨2, ?_⟩
    intro n G hG
    obtain ⟨v,hv⟩ := hG
    refine ⟨{Set.univ}, ?_, ?_, ?_⟩
    · exact fun x => ⟨Set.univ, by simp, by simp⟩
    · intro U hU x hx y hy
      have hdist (w : Fin n) : G.edist v w ≤ 1 :=
        edist_le_one_iff_adj_or_eq.mpr
          (if h : w = v then Or.inr h.symm else Or.inl (hv w h))
      have hleft : G.edist x v ≤ 1 := by rw [G.edist_comm]; exact hdist x
      calc
        G.edist x y ≤ G.edist x v + G.edist v y := G.edist_triangle
        _ ≤ 1 + 1 := add_le_add hleft (hdist y)
        _ = 2 := by norm_num
    · intro x
      have h := Set.ncard_le_ncard
        (t := ({Set.univ} : Set (Set (Fin n))))
        (s := {U | U ∈ ({Set.univ} : Finset (Set (Fin n))) ∧
          ∃ y ∈ U, G.edist x y ≤ (r : ℕ∞)})
        (fun U hU => by simpa using hU.1)
      simpa using h
