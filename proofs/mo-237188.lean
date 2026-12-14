import OMAStatements.S_mo_237188

/-!
# MathOverflow 237188, Comment 1 (statement by @AlexxRussell)

Neither the length generating function nor the maximal subword order type of a regular
language determines the other. Over the alphabet `Bool`:

* `a*` and `(aa)* ∪ {b^n : n odd}` have one word of each length, but maximal types
  `ω` and `> ω` (the second is two incomparable infinite chains).
* `a*` and `(aa)*` both have maximal type `ω` but different length profiles.
-/

namespace OMA.P237188
open OMA.S_mo_237188 Ordinal Cardinal

def allEq (c : Bool) : Language Bool := {w | ∀ x ∈ w, x = c}
def evenL : Language Bool := {w | Even w.length}

theorem foldl_and (c : Bool) (w : List Bool) (s : Bool) :
    w.foldl (fun s x => s && (x == c)) s = (s && w.all (· == c)) := by
  induction w generalizing s with
  | nil => simp
  | cons a t ih => simp [ih, Bool.and_assoc]

theorem allEq_regular (c : Bool) : (allEq c).IsRegular := by
  refine ⟨Bool, inferInstance, ⟨fun s x => s && (x == c), true, {true}⟩, ?_⟩
  ext w
  show _ ↔ ∀ x ∈ w, x = c
  simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom, foldl_and]

theorem foldl_not (w : List Bool) (s : Bool) :
    w.foldl (fun s _ => !s) s = (if Even w.length then s else !s) := by
  induction w generalizing s with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    by_cases h : Even t.length <;> simp [h, Nat.even_add_one]

theorem evenL_regular : evenL.IsRegular := by
  refine ⟨Bool, inferInstance, ⟨fun s _ => !s, true, {true}⟩, ?_⟩
  ext w
  show _ ↔ Even w.length
  by_cases h : Even w.length <;> simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom, foldl_not, h]

theorem ext_bdd {α : Type} (L : Language α) : BddAbove (extensionTypes L) := by
  refine (Ordinal.bddAbove_range.{0, 0}
    (fun r : {r : Words L → Words L → Prop // IsWellOrder _ r} => @Ordinal.type _ r.1 r.2)).mono ?_
  rintro o ⟨r, hr, -, rfl⟩
  exact ⟨⟨r, hr⟩, rfl⟩

theorem maximalType_chain {α : Type} (L : Language α) (f : Words L ≃ ℕ)
    (hf : ∀ a b : Words L, (a.val.Sublist b.val ∧ a ≠ b) ↔ f a < f b) :
    maximalType L = ω := by
  have key : extensionTypes L = {ω} := by
    ext o
    simp only [extensionTypes, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, hext, rfl⟩
      have hiff : ∀ a b, r a b ↔ f a < f b := by
        intro a b
        constructor
        · intro hab
          rcases lt_trichotomy (f a) (f b) with h | h | h
          · exact h
          · have : a = b := f.injective h
            subst this
            exact absurd hab (irrefl a)
          · have hba := hext b a ((hf b a).2 h).1 ((hf b a).2 h).2
            exact absurd hab (asymm hba)
        · intro h
          exact hext a b ((hf a b).2 h).1 ((hf a b).2 h).2
      have e : r ≃r ((· < ·) : ℕ → ℕ → Prop) := ⟨f, fun {a b} => (hiff a b).symm⟩
      rw [← type_nat_lt]
      exact type_eq.2 ⟨e⟩
    · rintro rfl
      let e : (fun a b : Words L => f a < f b) ≃r ((· < ·) : ℕ → ℕ → Prop) := ⟨f, Iff.rfl⟩
      have hw : IsWellOrder (Words L) (fun a b => f a < f b) := e.toRelEmbedding.isWellOrder
      refine ⟨_, hw, fun a b h1 h2 => (hf a b).1 ⟨h1, h2⟩, ?_⟩
      rw [← type_nat_lt]
      exact type_eq.2 ⟨e⟩
  rw [maximalType, key, csSup_singleton]

theorem maximalType_rep (L : Language Bool) (d : ℕ) (hd : 0 < d)
    (hL : ∀ w, w ∈ L ↔ ∃ n, w = List.replicate (d * n) true) : maximalType L = ω := by
  have hex : ∀ a : Words L, ∃ n, a.val = List.replicate (d * n) true :=
    fun a => (hL a.val).1 a.property
  choose g hg using hex
  let f : Words L ≃ ℕ :=
    { toFun := g
      invFun := fun n => ⟨List.replicate (d * n) true, (hL _).2 ⟨n, rfl⟩⟩
      left_inv := fun a => Subtype.ext (hg a).symm
      right_inv := fun n => by
        have h2 := congrArg List.length (hg ⟨List.replicate (d * n) true, (hL _).2 ⟨n, rfl⟩⟩)
        simp only [List.length_replicate] at h2
        exact (Nat.eq_of_mul_eq_mul_left hd h2).symm }
  apply maximalType_chain L f
  intro a b
  show _ ↔ g a < g b
  have ha := hg a
  have hb := hg b
  constructor
  · rintro ⟨hs, hne⟩
    rw [ha, hb, List.replicate_sublist_replicate] at hs
    refine lt_of_le_of_ne (Nat.le_of_mul_le_mul_left hs hd) ?_
    intro heq
    apply hne
    apply Subtype.ext
    rw [ha, hb, heq]
  · intro h
    refine ⟨?_, ?_⟩
    · rw [ha, hb, List.replicate_sublist_replicate]
      exact Nat.mul_le_mul_left d h.le
    · rintro rfl
      exact lt_irrefl _ h

theorem mem_allEq (c : Bool) (w : List Bool) : w ∈ allEq c ↔ w = List.replicate w.length c := by
  show (∀ x ∈ w, x = c) ↔ _
  rw [List.eq_replicate_iff]
  simp

def La : Language Bool := allEq true
def Laa : Language Bool := allEq true ⊓ evenL
def Lm : Language Bool := (allEq true ⊓ evenL) + (allEq false ⊓ evenLᶜ)

theorem mem_Laa (w : List Bool) : w ∈ Laa ↔ w ∈ allEq true ∧ Even w.length := Iff.rfl
theorem mem_Lm (w : List Bool) :
    w ∈ Lm ↔ (w ∈ allEq true ∧ Even w.length) ∨ (w ∈ allEq false ∧ ¬ Even w.length) := Iff.rfl

theorem La_reg : La.IsRegular := allEq_regular true
theorem Laa_reg : Laa.IsRegular := (allEq_regular true).inf evenL_regular
theorem Lm_reg : Lm.IsRegular :=
  ((allEq_regular true).inf evenL_regular).add ((allEq_regular false).inf evenL_regular.compl)

theorem mt_La : maximalType La = ω := by
  apply maximalType_rep La 1 one_pos
  intro w
  rw [La, mem_allEq]
  constructor
  · intro h; exact ⟨w.length, by rw [one_mul]; exact h⟩
  · rintro ⟨n, rfl⟩; simp

theorem mt_Laa : maximalType Laa = ω := by
  apply maximalType_rep Laa 2 two_pos
  intro w
  rw [mem_Laa, mem_allEq]
  constructor
  · rintro ⟨h, k, hk⟩
    exact ⟨k, by rw [h, hk]; congr 1; omega⟩
  · rintro ⟨n, rfl⟩
    simp

theorem profile_one {L : Language Bool} {n : ℕ} (w0 : List Bool) (h0 : w0 ∈ L ∧ w0.length = n)
    (hu : ∀ a b : List Bool, a ∈ L → b ∈ L → a.length = b.length → a = b) :
    lengthProfile L n = 1 := by
  unfold lengthProfile
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (hu a.1 b.1 a.2.1 b.2.1 (a.2.2.trans b.2.2.symm))⟩, ⟨⟨w0, h0⟩⟩⟩

theorem La_uniq (a b : List Bool) (ha : a ∈ La) (hb : b ∈ La) (h : a.length = b.length) :
    a = b := by
  rw [La, mem_allEq] at ha hb
  rw [ha, hb, h]

theorem Lm_uniq (a b : List Bool) (ha : a ∈ Lm) (hb : b ∈ Lm) (h : a.length = b.length) :
    a = b := by
  rw [mem_Lm, mem_allEq, mem_allEq] at ha hb
  rcases ha with ⟨ha, ea⟩ | ⟨ha, ea⟩ <;> rcases hb with ⟨hb, eb⟩ | ⟨hb, eb⟩
  · rw [ha, hb, h]
  · exact absurd (h ▸ ea) eb
  · exact absurd (h ▸ eb) ea
  · rw [ha, hb, h]

theorem profile_La (n : ℕ) : lengthProfile La n = 1 :=
  profile_one (List.replicate n true) ⟨by rw [La, mem_allEq]; simp, by simp⟩ La_uniq

theorem profile_Lm (n : ℕ) : lengthProfile Lm n = 1 := by
  by_cases hn : Even n
  · exact profile_one (List.replicate n true)
      ⟨by rw [mem_Lm, mem_allEq]; left; simp [hn], by simp⟩ Lm_uniq
  · exact profile_one (List.replicate n false)
      ⟨by rw [mem_Lm, mem_allEq, mem_allEq]; right; simp [hn], by simp⟩ Lm_uniq

theorem profile_Laa_one : lengthProfile Laa 1 = 0 := by
  unfold lengthProfile
  haveI : IsEmpty {w : List Bool // w ∈ Laa ∧ w.length = 1} :=
    ⟨fun w => by
      have h := ((mem_Laa w.1).1 w.2.1).2
      rw [w.2.2] at h
      exact absurd h (by decide)⟩
  exact Nat.card_of_isEmpty

noncomputable def key (w : Words Lm) : ℕ ×ₗ ℕ :=
  toLex (if Even w.val.length then 0 else 1, w.val.length)

theorem key_inj : Function.Injective key := by
  intro a b h
  have h2 : a.val.length = b.val.length := congrArg (fun p => (ofLex p).2) h
  exact Subtype.ext (Lm_uniq _ _ a.2 b.2 h2)

theorem lt_mt_Lm : ω < maximalType Lm := by
  let e : (fun a b : Words Lm => key a < key b) ↪r ((· < ·) : ℕ ×ₗ ℕ → ℕ ×ₗ ℕ → Prop) :=
    ⟨⟨key, key_inj⟩, Iff.rfl⟩
  have hw : IsWellOrder (Words Lm) (fun a b => key a < key b) := e.isWellOrder
  have hmem : @Ordinal.type _ _ hw ∈ extensionTypes Lm := by
    refine ⟨_, hw, ?_, rfl⟩
    intro a b hs hne
    have hlen : a.val.length < b.val.length := by
      refine lt_of_le_of_ne hs.length_le ?_
      intro heq
      exact hne (Subtype.ext (Lm_uniq _ _ a.2 b.2 heq))
    show key a < key b
    unfold key
    rw [Prod.Lex.toLex_lt_toLex]
    by_cases ea : Even a.val.length <;> by_cases eb : Even b.val.length
    · right; simp [ea, eb, hlen]
    · left; simp [ea, eb]
    · exfalso
      have ha := a.2
      have hb := b.2
      rw [mem_Lm] at ha hb
      have ha' : ∀ x ∈ a.val, x = false := by
        rcases ha with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h ea
        · exact h
      have hb' : ∀ x ∈ b.val, x = true := by
        rcases hb with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · exact absurd eb h
      have hne' : a.val ≠ [] := by
        intro h0
        apply ea
        rw [h0]
        exact ⟨0, rfl⟩
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne'
      have h1 := ha' x hx
      have h2 := hb' x (hs.subset hx)
      rw [h1] at h2
      exact absurd h2 (by decide)
    · right; simp [ea, eb, hlen]
  have hF : ([false] : List Bool) ∈ Lm := by
    rw [mem_Lm]; right
    exact ⟨by rw [mem_allEq]; rfl, by decide⟩
  let top : Words Lm := ⟨[false], hF⟩
  have hinf : Infinite {y : Words Lm // key y < key top} := by
    have hE : ∀ n : ℕ, List.replicate (2 * n) true ∈ Lm := by
      intro n
      rw [mem_Lm, mem_allEq]; left
      simp
    refine Infinite.of_injective
      (fun n : ℕ => (⟨⟨List.replicate (2 * n) true, hE n⟩, ?_⟩ :
        {y : Words Lm // key y < key top})) ?_
    · unfold key
      rw [Prod.Lex.toLex_lt_toLex]
      left
      simp [top]
    · intro m n h
      have h2 := congrArg (fun y : {y : Words Lm // key y < key top} => y.1.1.length) h
      simp only [List.length_replicate] at h2
      omega
  have h1 : ω ≤ @Ordinal.typein _ (fun a b : Words Lm => key a < key b) hw top := by
    rw [← ord_aleph0, ord_le, @card_typein _ _ hw]
    exact aleph0_le_mk _
  have h2 := @typein_lt_type _ (fun a b : Words Lm => key a < key b) hw top
  exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) (le_csSup (ext_bdd Lm) hmem)

end OMA.P237188

theorem OMA.solution : type_of% @OMA.S_mo_237188.main := by
  open OMA.P237188 in
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h Bool La Lm La_reg Lm_reg (funext fun n => by rw [profile_La, profile_Lm])
    rw [mt_La] at h1
    exact absurd h1 (ne_of_lt lt_mt_Lm)
  · have h1 := h Bool La Laa La_reg Laa_reg (by rw [mt_La, mt_Laa])
    have h2 := congrFun h1 1
    rw [profile_La, profile_Laa_one] at h2
    exact one_ne_zero h2
