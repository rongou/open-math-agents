import OMAStatements.S_mo_393256
import Mathlib
-- Credit: @pankajarm

namespace OMA.X188w6B

open OMA.S_mo_393256

def gtS {V : Type} (a b : V → Bool) : Prop := sStrict b a

lemma sub_refl {V : Type} (a : V → Bool) : sSubset a a := fun _ h => h

lemma sub_trans {V : Type} {a b c : V → Bool} (h1 : sSubset a b) (h2 : sSubset b c) :
    sSubset a c := fun v h => h2 v (h1 v h)

lemma strict_sub {V : Type} {a b : V → Bool} (h : sStrict a b) : sSubset a b := h.1

lemma strict_irrefl {V : Type} (a : V → Bool) : ¬ sStrict a a := by
  rintro ⟨_, v, h1, h2⟩
  rw [h1] at h2; cases h2

lemma strict_sub_trans {V : Type} {a b c : V → Bool} (h1 : sStrict a b) (h2 : sSubset b c) :
    sStrict a c := by
  obtain ⟨hs, v, hv1, hv2⟩ := h1
  exact ⟨sub_trans hs h2, v, h2 v hv1, hv2⟩

lemma sub_strict_trans {V : Type} {a b c : V → Bool} (h1 : sSubset a b) (h2 : sStrict b c) :
    sStrict a c := by
  obtain ⟨hs, v, hv1, hv2⟩ := h2
  refine ⟨sub_trans h1 hs, v, hv1, ?_⟩
  cases ha : a v with
  | false => rfl
  | true => have := h1 v ha; rw [this] at hv2; cases hv2

lemma strict_trans {V : Type} {a b c : V → Bool} (h1 : sStrict a b) (h2 : sStrict b c) :
    sStrict a c := strict_sub_trans h1 h2.1

lemma sub_antisymm {V : Type} {a b : V → Bool} (h1 : sSubset a b) (h2 : sSubset b a) :
    a = b := by
  funext v
  cases ha : a v <;> cases hb : b v
  · rfl
  · have := h2 v hb; rw [ha] at this; cases this
  · have := h1 v ha; rw [hb] at this; cases this
  · rfl

lemma eq_of_sub_not_strict {V : Type} {a b : V → Bool} (h1 : sSubset a b) (h2 : ¬ sStrict a b) :
    a = b := by
  refine sub_antisymm h1 ?_
  intro v hv
  cases ha : a v with
  | true => rfl
  | false => exact absurd ⟨h1, v, hv, ha⟩ h2

lemma desc_iff {V : Type} : ∀ l : List (V → Bool), IsStrictDesc l ↔ l.Pairwise gtS
  | [] => by simp [IsStrictDesc]
  | [a] => by simp [IsStrictDesc]
  | a :: b :: rest => by
    have ih := desc_iff (b :: rest)
    show (sStrict b a ∧ IsStrictDesc (b :: rest)) ↔ _
    rw [ih, List.pairwise_cons (l := b :: rest)]
    constructor
    · rintro ⟨hab, hpw⟩
      refine ⟨?_, hpw⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · exact strict_trans ((List.pairwise_cons.mp hpw).1 x hx) hab
    · rintro ⟨h1, h2⟩
      exact ⟨h1 b List.mem_cons_self, h2⟩

lemma sd_iff {V : Type} (K : SimpComplex V) (c : List (V → Bool)) :
    IsSdSimplex K c ↔ c ≠ [] ∧ (∀ σ ∈ c, K.mem σ) ∧ c.Pairwise gtS := by
  unfold IsSdSimplex; rw [desc_iff]

lemma chainLast_eq {V : Type} : ∀ l : List (V → Bool), chainLast l = l.getLast?
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [List.getLast?_cons_cons, ← chainLast_eq (b :: rest)]
    rfl

lemma last_decomp {V : Type} {l : List (V → Bool)} {x : V → Bool} (h : chainLast l = some x) :
    ∃ ys, l = ys ++ [x] := by
  rw [chainLast_eq] at h
  exact List.getLast?_eq_some_iff.mp h

lemma last_exists {V : Type} {l : List (V → Bool)} (h : l ≠ []) : ∃ x, chainLast l = some x := by
  rw [chainLast_eq]
  exact ⟨l.getLast h, List.getLast?_eq_some_getLast h⟩

lemma last_rel {V : Type} {l : List (V → Bool)} {x : V → Bool} (hp : l.Pairwise gtS)
    (h : chainLast l = some x) : x ∈ l ∧ ∀ τ ∈ l, τ = x ∨ sStrict x τ := by
  obtain ⟨ys, rfl⟩ := last_decomp h
  refine ⟨by simp, ?_⟩
  rw [List.pairwise_append] at hp
  intro τ hτ
  rcases List.mem_append.mp hτ with h1 | h1
  · exact Or.inr (hp.2.2 τ h1 x (by simp))
  · left; simpa using h1

lemma last_sub {V : Type} {l : List (V → Bool)} {x : V → Bool} (hp : l.Pairwise gtS)
    (h : chainLast l = some x) : ∀ τ ∈ l, sSubset x τ := by
  intro τ hτ
  rcases (last_rel hp h).2 τ hτ with rfl | h'
  · exact sub_refl _
  · exact h'.1

lemma map_eq_self {α : Type} {f : α → α} : ∀ l : List α, (∀ a ∈ l, f a = a) → l.map f = l
  | [] => fun _ => rfl
  | a :: l => fun h => by
    simp only [List.map_cons]
    rw [h a List.mem_cons_self, map_eq_self l (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem part1 (V : Type) (K : SimpComplex V) :
      (∀ σ c, InOpenDual K σ c → InClosedDual K σ c) ∧
      (∀ σ c, InDualBdry K σ c → InClosedDual K σ c) ∧
      (∀ σ c, ¬ (InOpenDual K σ c ∧ InDualBdry K σ c)) ∧
      (∀ σ c, InClosedDual K σ c → ¬ InDualBdry K σ c → InOpenDual K σ c) ∧
      (∀ c, IsSdSimplex K c →
        ∃ σ, K.mem σ ∧ InOpenDual K σ c ∧ ∀ σ', InOpenDual K σ' c → σ' = σ) ∧
      (∀ σ c, InDualBdry K σ c ↔ ∃ τ, K.mem τ ∧ sStrict σ τ ∧ InClosedDual K τ c) ∧
      (∀ (eqb : V → V → Bool), (∀ x y, eqb x y = true ↔ x = y) →
        ∀ σ c, IsSdSimplex K c →
          (InClosedDual K σ c ↔ ∀ v, σ v = true → InClosedDual K (eqb v) c)) ∧
      (∀ σ, K.mem σ →
        (∀ c, InDualBdry K σ c → InOpenDual K σ (c ++ [σ])) ∧
        (∀ c, InOpenDual K σ c → c = [σ] ∨ ∃ c', InDualBdry K σ c' ∧ c = c' ++ [σ])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro σ c ⟨hs, hl⟩
    refine ⟨hs, last_sub ((sd_iff K c).mp hs).2.2 hl⟩
  · rintro σ c ⟨hs, hb⟩
    exact ⟨hs, fun τ hτ => (hb τ hτ).1⟩
  · rintro σ c ⟨⟨hs, hl⟩, ⟨_, hb⟩⟩
    exact strict_irrefl σ (hb σ (last_rel ((sd_iff K c).mp hs).2.2 hl).1)
  · rintro σ c ⟨hs, hc⟩ hnb
    refine ⟨hs, ?_⟩
    have hs' := (sd_iff K c).mp hs
    have : ∃ τ ∈ c, ¬ sStrict σ τ := by
      by_contra hcon
      push Not at hcon
      exact hnb ⟨hs, hcon⟩
    obtain ⟨τ, hτ, hns⟩ := this
    have hτσ := eq_of_sub_not_strict (hc τ hτ) hns
    obtain ⟨x, hx⟩ := last_exists hs'.1
    rcases (last_rel hs'.2.2 hx).2 τ hτ with h | h
    · rw [hx, ← h, hτσ]
    · exfalso
      rw [← hτσ] at h
      exact strict_irrefl _ (strict_sub_trans h (hc x (last_rel hs'.2.2 hx).1))
  · intro c hs
    have hs' := (sd_iff K c).mp hs
    obtain ⟨x, hx⟩ := last_exists hs'.1
    refine ⟨x, hs'.2.1 x (last_rel hs'.2.2 hx).1, ⟨hs, hx⟩, ?_⟩
    rintro σ' ⟨_, h'⟩
    rw [hx] at h'
    exact (Option.some.inj h').symm
  · intro σ c
    constructor
    · rintro ⟨hs, hb⟩
      have hs' := (sd_iff K c).mp hs
      obtain ⟨x, hx⟩ := last_exists hs'.1
      have hxc := (last_rel hs'.2.2 hx).1
      exact ⟨x, hs'.2.1 x hxc, hb x hxc, hs, last_sub hs'.2.2 hx⟩
    · rintro ⟨τ, _, hst, hs, hc⟩
      exact ⟨hs, fun t ht => strict_sub_trans hst (hc t ht)⟩
  · intro eqb heqb σ c hs
    constructor
    · rintro ⟨_, hc⟩ v hv
      refine ⟨hs, fun τ hτ w hw => ?_⟩
      rw [(heqb v w).mp hw] at hv
      exact hc τ hτ w hv
    · intro h
      refine ⟨hs, fun τ hτ v hv => ?_⟩
      exact (h v hv).2 τ hτ v ((heqb v v).mpr rfl)
  · intro σ hσ
    constructor
    · rintro c ⟨hs, hb⟩
      have hs' := (sd_iff K c).mp hs
      refine ⟨(sd_iff K _).mpr ⟨by simp, ?_, ?_⟩, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact hs'.2.1 t h
        · rw [List.mem_singleton.mp h]; exact hσ
      · rw [List.pairwise_append]
        refine ⟨hs'.2.2, by simp, ?_⟩
        intro a ha b hb'
        rw [List.mem_singleton.mp hb']
        exact hb a ha
      · rw [chainLast_eq]; simp
    · rintro c ⟨hs, hl⟩
      have hs' := (sd_iff K c).mp hs
      obtain ⟨ys, rfl⟩ := last_decomp hl
      rcases ys with _ | ⟨y, ys⟩
      · left; rfl
      · right
        refine ⟨y :: ys, ⟨(sd_iff K _).mpr ⟨by simp, ?_, ?_⟩, ?_⟩, rfl⟩
        · intro t ht; exact hs'.2.1 t (List.mem_append_left _ ht)
        · exact (List.pairwise_append.mp hs'.2.2).1
        · intro t ht
          exact (List.pairwise_append.mp hs'.2.2).2.2 t ht σ (by simp)

lemma union_diff {V : Type} {σ τ : V → Bool} (h : sSubset σ τ) : sUnion σ (sDiff τ σ) = τ := by
  funext v
  unfold sUnion sDiff
  cases hs : σ v <;> cases ht : τ v <;> simp
  have := h v hs; rw [ht] at this; cases this

lemma diff_union {V : Type} {σ η : V → Bool} (h : sDisjoint σ η) : sDiff (sUnion σ η) σ = η := by
  funext v
  unfold sUnion sDiff
  by_cases hs : σ v = true
  · have := h v hs; simp [hs, this]
  · simp at hs; simp [hs]

lemma hi_facts {V : Type} {K : SimpComplex V} {σ : V → Bool} {hi : List (V → Bool)}
    (h : hi = [] ∨ InDualBdry K σ hi) :
    (∀ τ ∈ hi, K.mem τ ∧ sStrict σ τ) ∧ hi.Pairwise gtS := by
  rcases h with rfl | ⟨hs, hb⟩
  · simp
  · have hs' := (sd_iff K _).mp hs
    exact ⟨fun τ hτ => ⟨hs'.2.1 τ hτ, hb τ hτ⟩, hs'.2.2⟩

lemma lo_facts {V : Type} {K : SimpComplex V} {σ : V → Bool} {lo : List (V → Bool)}
    (h : lo = [] ∨ InSdBdry K σ lo) :
    (∀ τ ∈ lo, K.mem τ ∧ sStrict τ σ) ∧ lo.Pairwise gtS := by
  rcases h with rfl | ⟨hs, hb⟩
  · simp
  · have hs' := (sd_iff K _).mp hs
    exact ⟨fun τ hτ => ⟨hs'.2.1 τ hτ, hb τ hτ⟩, hs'.2.2⟩

theorem part2 (V : Type) (K : SimpComplex V) (σ : V → Bool) (hσ : K.mem σ) :
      (∀ c, InDualBdry K σ c → IsSdSimplex (linkComplex K σ) (dualToLink σ c)) ∧
      (∀ c, IsSdSimplex (linkComplex K σ) c → InDualBdry K σ (linkToDual σ c)) ∧
      (∀ c, InDualBdry K σ c → linkToDual σ (dualToLink σ c) = c) ∧
      (∀ c, IsSdSimplex (linkComplex K σ) c → dualToLink σ (linkToDual σ c) = c) ∧
      (∀ c,
        (IsSdSimplex K c ∧ (∀ τ, τ ∈ c → τ ≠ σ) ∧
          ∃ c_hi c_lo, c = c_hi ++ c_lo ∧ IsSdSimplex K (c_hi ++ σ :: c_lo)) ↔
        (∃ c_hi c_lo, c = c_hi ++ c_lo ∧ (c_hi ≠ [] ∨ c_lo ≠ []) ∧
          (c_hi = [] ∨ InDualBdry K σ c_hi) ∧
          (c_lo = [] ∨ InSdBdry K σ c_lo))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro c ⟨hs, hb⟩
    have hs' := (sd_iff K c).mp hs
    refine (sd_iff _ _).mpr ⟨by simpa [dualToLink] using hs'.1, ?_, ?_⟩
    · intro η hη
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hη
      obtain ⟨hsub, v, hv1, hv2⟩ := hb τ hτ
      refine ⟨K.down_closed (hs'.2.1 τ hτ) ⟨v, by simp [sDiff, hv1, hv2]⟩ ?_, ?_, ?_⟩
      · intro w hw; simp [sDiff] at hw; exact hw.1
      · intro w hw; simp [sDiff, hw]
      · rw [union_diff hsub]; exact hs'.2.1 τ hτ
    · unfold dualToLink
      rw [List.pairwise_map]
      refine hs'.2.2.imp_of_mem ?_
      intro a b _ hb' hab
      obtain ⟨hsub, v, hv1, hv2⟩ := hab
      have hσb := (hb b hb').1
      have hσv : σ v = false := by
        cases h : σ v with
        | false => rfl
        | true => have := hσb v h; rw [hv2] at this; cases this
      refine ⟨?_, v, by simp [sDiff, hv1, hσv], by simp [sDiff, hv2]⟩
      intro w hw; simp [sDiff] at hw ⊢; exact ⟨hsub w hw.1, hw.2⟩
  · intro c hs
    have hs' := (sd_iff _ c).mp hs
    refine ⟨(sd_iff K _).mpr ⟨by simpa [linkToDual] using hs'.1, ?_, ?_⟩, ?_⟩
    · intro τ hτ
      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hτ
      exact (hs'.2.1 η hη).2.2
    · unfold linkToDual
      rw [List.pairwise_map]
      refine hs'.2.2.imp_of_mem ?_
      intro a b ha _ hab
      obtain ⟨hsub, v, hv1, hv2⟩ := hab
      have hσv : σ v = false := by
        cases h : σ v with
        | false => rfl
        | true => have := (hs'.2.1 a ha).2.1 v h; rw [hv1] at this; cases this
      refine ⟨?_, v, by simp [sUnion, hv1], by simp [sUnion, hv2, hσv]⟩
      intro w hw; simp [sUnion] at hw ⊢
      rcases hw with h | h
      · exact Or.inl h
      · exact Or.inr (hsub w h)
    · intro τ hτ
      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨v, hv⟩ := (linkComplex K σ).nonempty η (hs'.2.1 η hη)
      have hσv : σ v = false := by
        cases h : σ v with
        | false => rfl
        | true => have := (hs'.2.1 η hη).2.1 v h; rw [hv] at this; cases this
      refine ⟨?_, v, by simp [sUnion, hv], hσv⟩
      intro w hw; simp [sUnion, hw]
  · rintro c ⟨_, hb⟩
    unfold linkToDual dualToLink
    rw [List.map_map]
    exact map_eq_self c (fun τ hτ => union_diff (hb τ hτ).1)
  · intro c hs
    have hs' := (sd_iff _ c).mp hs
    unfold linkToDual dualToLink
    rw [List.map_map]
    exact map_eq_self c (fun η hη => diff_union (hs'.2.1 η hη).2.1)
  · intro c
    constructor
    · rintro ⟨hs, _, hi, lo, rfl, hs2⟩
      have hs2' := (sd_iff K _).mp hs2
      have hpw := hs2'.2.2
      rw [List.pairwise_append, List.pairwise_cons] at hpw
      refine ⟨hi, lo, rfl, ?_, ?_, ?_⟩
      · by_contra hcon
        push Not at hcon
        exact (sd_iff K _).mp hs |>.1 (by rw [hcon.1, hcon.2]; rfl)
      · rcases hi with _ | ⟨y, ys⟩
        · left; rfl
        · right
          refine ⟨(sd_iff K _).mpr ⟨by simp, fun t ht => hs2'.2.1 t (List.mem_append_left _ ht), hpw.1⟩, ?_⟩
          intro t ht
          exact hpw.2.2 t ht σ List.mem_cons_self
      · rcases lo with _ | ⟨y, ys⟩
        · left; rfl
        · right
          refine ⟨(sd_iff K _).mpr ⟨by simp, fun t ht => hs2'.2.1 t (List.mem_append_right _ (List.mem_cons_of_mem _ ht)), hpw.2.1.2⟩, ?_⟩
          intro t ht
          exact hpw.2.1.1 t ht
    · rintro ⟨hi, lo, rfl, hne, hhi, hlo⟩
      obtain ⟨hiM, hiP⟩ := hi_facts hhi
      obtain ⟨loM, loP⟩ := lo_facts hlo
      have cross : ∀ a ∈ hi, ∀ b ∈ lo, gtS a b := fun a ha b hb =>
        strict_trans (loM b hb).2 (hiM a ha).2
      refine ⟨(sd_iff K _).mpr ⟨?_, ?_, ?_⟩, ?_, hi, lo, rfl, (sd_iff K _).mpr ⟨by simp, ?_, ?_⟩⟩
      · rcases hne with h | h <;> simp [h]
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact (hiM t h).1
        · exact (loM t h).1
      · rw [List.pairwise_append]; exact ⟨hiP, loP, cross⟩
      · intro t ht heq
        subst heq
        rcases List.mem_append.mp ht with h | h
        · exact strict_irrefl _ (hiM _ h).2
        · exact strict_irrefl _ (loM _ h).2
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact (hiM t h).1
        · rcases List.mem_cons.mp h with h | h
          · rw [h]; exact hσ
          · exact (loM t h).1
      · rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨hiP, ⟨fun b hb => (loM b hb).2, loP⟩, ?_⟩
        intro a ha b hb
        rcases List.mem_cons.mp hb with h | h
        · rw [h]; exact (hiM a ha).2
        · exact cross a ha b h

lemma edge_mem {V : Type} (L : SimpComplex V) : (doubleSuspComplex L).mem doubleSuspEdge := by
  refine ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, h⟩; cases h
  · intro _
    refine ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨v, hv⟩; cases hv

lemma link_poles {V : Type} {L : SimpComplex V} {τ : Sum Bool (Sum Bool V) → Bool}
    (h : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ) :
    τ (Sum.inl false) = false ∧ τ (Sum.inl true) = false ∧
    τ (Sum.inr (Sum.inl false)) = false ∧ τ (Sum.inr (Sum.inl true)) = false := by
  obtain ⟨_, hd, hu⟩ := h
  obtain ⟨_, hu2, hu3⟩ := hu
  refine ⟨hd _ rfl, ?_, hd _ rfl, ?_⟩
  · cases ht : τ (Sum.inl true) with
    | false => rfl
    | true => exact absurd ⟨rfl, by simp [sUnion, ht]⟩ hu2
  · cases ht : τ (Sum.inr (Sum.inl true)) with
    | false => rfl
    | true =>
      have := hu3 ⟨Sum.inl false, rfl⟩
      exact absurd ⟨rfl, by simp [sUnion, ht]⟩ this.2.1

lemma embed_proj {V : Type} {L : SimpComplex V} {τ : Sum Bool (Sum Bool V) → Bool}
    (h : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ) :
    embedInDoubleSusp (projFromDoubleSusp τ) = τ := by
  obtain ⟨h1, h2, h3, h4⟩ := link_poles h
  funext x
  rcases x with (_ | _) | ((_ | _) | v)
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl
  · rw [h4]; rfl
  · rfl

lemma link_to_L {V : Type} (L : SimpComplex V) (τ : Sum Bool (Sum Bool V) → Bool)
    (h : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ) : L.mem (projFromDoubleSusp τ) := by
  have he := embed_proj h
  obtain ⟨v, hv⟩ := (linkComplex (doubleSuspComplex L) doubleSuspEdge).nonempty τ h
  rw [← he] at hv
  rcases v with (_ | _) | ((_ | _) | v)
  · cases hv
  · cases hv
  · cases hv
  · cases hv
  · obtain ⟨⟨_, _, h3⟩, _⟩ := h
    have hs := h3 ⟨Sum.inr v, hv⟩
    exact hs.2.2 ⟨v, hv⟩

lemma L_to_link {V : Type} (L : SimpComplex V) (η : V → Bool) (h : L.mem η) :
    (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem (embedInDoubleSusp η) := by
  obtain ⟨v, hv⟩ := L.nonempty η h
  refine ⟨⟨⟨Sum.inr (Sum.inr v), hv⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨h1, _⟩; cases h1
  · intro _
    refine ⟨⟨Sum.inr v, hv⟩, ?_, fun _ => h⟩
    rintro ⟨h1, _⟩; cases h1
  · intro x hx
    rcases x with (_ | _) | ((_ | _) | x) <;> first | rfl | cases hx
  · refine ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩
    · rintro ⟨_, h1⟩; cases h1
    · intro _
      refine ⟨⟨Sum.inl false, rfl⟩, ?_, fun _ => h⟩
      rintro ⟨_, h1⟩; cases h1

lemma strict_embed {V : Type} {a b : V → Bool} (h : sStrict a b) :
    sStrict (embedInDoubleSusp a) (embedInDoubleSusp b) := by
  obtain ⟨hs, v, h1, h2⟩ := h
  refine ⟨?_, Sum.inr (Sum.inr v), h1, h2⟩
  intro x hx
  rcases x with (_ | _) | ((_ | _) | x)
  · cases hx
  · cases hx
  · cases hx
  · cases hx
  · exact hs x hx

lemma strict_of_embed {V : Type} {a b : V → Bool}
    (h : sStrict (embedInDoubleSusp a) (embedInDoubleSusp b)) : sStrict a b := by
  obtain ⟨hs, v, h1, h2⟩ := h
  refine ⟨fun x hx => hs (Sum.inr (Sum.inr x)) hx, ?_⟩
  rcases v with (_ | _) | ((_ | _) | v)
  · cases h1
  · cases h1
  · cases h1
  · cases h1
  · exact ⟨v, h1, h2⟩

lemma diff_union_embed {V : Type} (η : V → Bool) :
    sDiff (sUnion doubleSuspEdge (embedInDoubleSusp η)) doubleSuspEdge = embedInDoubleSusp η := by
  funext x
  rcases x with (_ | _) | ((_ | _) | x) <;> simp [sDiff, sUnion, doubleSuspEdge, embedInDoubleSusp]

theorem part3 (V : Type) (L : SimpComplex V) :
      (doubleSuspComplex L).mem doubleSuspEdge ∧
      (∀ η, L.mem η → (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem (embedInDoubleSusp η)) ∧
      (∀ τ, (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ → L.mem (projFromDoubleSusp τ)) ∧
      (∀ η : V → Bool, projFromDoubleSusp (embedInDoubleSusp η) = η) ∧
      (∀ τ, (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ →
        embedInDoubleSusp (projFromDoubleSusp τ) = τ) ∧
      (∀ c, InDualBdry (doubleSuspComplex L) doubleSuspEdge c →
        IsSdSimplex L ((dualToLink doubleSuspEdge c).map projFromDoubleSusp)) ∧
      (∀ c, IsSdSimplex L c →
        InDualBdry (doubleSuspComplex L) doubleSuspEdge
          (linkToDual doubleSuspEdge (c.map embedInDoubleSusp))) ∧
      (∀ c, IsSdSimplex L c →
        ((dualToLink doubleSuspEdge
          (linkToDual doubleSuspEdge (c.map embedInDoubleSusp))).map projFromDoubleSusp) = c) ∧
      (∀ c, InDualBdry (doubleSuspComplex L) doubleSuspEdge c →
        linkToDual doubleSuspEdge
          (((dualToLink doubleSuspEdge c).map projFromDoubleSusp).map embedInDoubleSusp) = c) := by
  have P2 := part2 _ (doubleSuspComplex L) doubleSuspEdge (edge_mem L)
  refine ⟨edge_mem L, L_to_link L, link_to_L L, fun _ => rfl, fun _ h => embed_proj h, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have h1 := (sd_iff _ _).mp (P2.1 c hc)
    refine (sd_iff _ _).mpr ⟨by simpa using h1.1, ?_, ?_⟩
    · intro η hη
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hη
      exact link_to_L L τ (h1.2.1 τ hτ)
    · rw [List.pairwise_map]
      refine h1.2.2.imp_of_mem ?_
      intro a b ha hb hab
      apply strict_of_embed
      rw [embed_proj (h1.2.1 a ha), embed_proj (h1.2.1 b hb)]
      exact hab
  · intro c hc
    apply P2.2.1
    have h1 := (sd_iff _ _).mp hc
    refine (sd_iff _ _).mpr ⟨by simpa using h1.1, ?_, ?_⟩
    · intro η hη
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hη
      exact L_to_link L τ (h1.2.1 τ hτ)
    · rw [List.pairwise_map]
      exact h1.2.2.imp (fun hab => strict_embed hab)
  · intro c _
    unfold dualToLink linkToDual
    rw [List.map_map, List.map_map, List.map_map]
    exact map_eq_self c (fun η _ => by
      show projFromDoubleSusp (sDiff (sUnion doubleSuspEdge (embedInDoubleSusp η)) doubleSuspEdge) = η
      rw [diff_union_embed]; rfl)
  · intro c hc
    have h1 := (sd_iff _ _).mp (P2.1 c hc)
    have h2 := P2.2.2.1 c hc
    conv_rhs => rw [← h2]
    congr 1
    rw [List.map_map]
    exact map_eq_self _ (fun τ hτ => embed_proj (h1.2.1 τ hτ))

lemma p4a : (∀ (v : Fin 3),
        ((∃ v_1, decide (v_1 = v) = true) ∧ ∃ v_1, decide (v_1 = v) = false) ∧
          ∀ (η : Fin 3 → Bool),
            (((∃ v, η v = true) ∧ ∃ v, η v = false) ∧
                (∀ (v_1 : Fin 3), decide (v_1 = v) = true → η v_1 = false) ∧
                  (∃ v_1, (decide (v_1 = v) || η v_1) = true) ∧ ∃ v_1, (decide (v_1 = v) || η v_1) = false) ↔
              ∃ w, w ≠ v ∧ η = fin3Single w) := by decide

lemma p4b : ∀ (e : Fin 3 → Bool),
        ((∃ v, e v = true) ∧ ∃ v, e v = false) →
          (∃ u v, u ≠ v ∧ e u = true ∧ e v = true) →
            ∀ (η : Fin 3 → Bool),
              ¬(((∃ v, η v = true) ∧ ∃ v, η v = false) ∧
                  (∀ (v : Fin 3), e v = true → η v = false) ∧ (∃ v, (e v || η v) = true) ∧
                  ∃ v, (e v || η v) = false) := by decide

theorem part4 :
    ((∀ v : Fin 3,
        bdDelta2.mem (fin3Single v) ∧
        ∀ η, (linkComplex bdDelta2 (fin3Single v)).mem η ↔
          ∃ w : Fin 3, w ≠ v ∧ η = fin3Single w) ∧
     (∀ e : Fin 3 → Bool, bdDelta2.mem e → (∃ u v : Fin 3, u ≠ v ∧ e u = true ∧ e v = true) →
        ∀ η, ¬ (linkComplex bdDelta2 e).mem η)) := by
  exact ⟨p4a, p4b⟩

end OMA.X188w6B

open OMA.X188w6B in
theorem OMA.solution : type_of% @OMA.S_mo_393256.main :=
  ⟨part1, part2, part3, part4⟩
