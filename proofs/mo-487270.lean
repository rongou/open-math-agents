import OMAStatements.S_mo_487270
import Mathlib.Tactic

open OMA.S_mo_487270

namespace OMA.P_mo_487270

lemma bound (M : SetModel) (R : HasReplacement M) (U : HasOrdinalUnion M)
    (X : M.U) (f : M.U → M.U) (hf : ∀ x, IsOrdinal M (f x)) :
    ∃ b, IsOrdinal M b ∧ ∀ x, M.mem x X → Subset M (f x) b := by
  obtain ⟨A, hA⟩ := R X f
  obtain ⟨b, hb, hu⟩ := U A (by
    intro a ha
    obtain ⟨x, _, rfl⟩ := (hA a).mp ha
    exact hf x)
  exact ⟨b, hb, fun x hx z hz => (hu z).mpr ⟨f x, (hA _).mpr ⟨x, hx, rfl⟩, hz⟩⟩

lemma liftAcc (M : SetModel) (a u : M.U) (ha : IsTransitive M a) {x : M.U}
    (hx : M.mem x a) (h : Acc (fun p q => M.mem p q ∧ M.mem p a ∧ M.mem q a) x) :
    Acc (fun p q => M.mem p q ∧ M.mem p u ∧ M.mem q u) x := by
  induction h with
  | intro x _ ih =>
    constructor
    intro y hy
    exact ih y ⟨hy.1, ha x y hy.1 hx, hx⟩ (ha x y hy.1 hx)

lemma converse (M : SetModel) (C : OrdComparable M) (U : HasUnion M) :
    HasOrdinalUnion M := by
  intro A hA
  obtain ⟨b, hb⟩ := U A
  have trans : IsTransitive M b := by
    intro y z hzy hy
    obtain ⟨a, ha, hya⟩ := (hb y).mp hy
    exact (hb z).mpr ⟨a, ha, (hA a ha).1 y z hzy hya⟩
  refine ⟨b, ⟨trans, ?_, ?_, ?_⟩, hb⟩
  · intro x y z _ _ hz hxy hyz
    obtain ⟨a, ha, hza⟩ := (hb z).mp hz
    have hya := (hA a ha).1 z y hyz hza
    have hxa := (hA a ha).1 y x hxy hya
    exact (hA a ha).2.1 x y z hxa hya hza hxy hyz
  · intro x y hx hy
    obtain ⟨a, ha, hxa⟩ := (hb x).mp hx
    obtain ⟨c, hc, hyc⟩ := (hb y).mp hy
    rcases C a c (hA a ha) (hA c hc) with rfl | hac | hca
    · exact (hA a ha).2.2.1 x y hxa hyc
    · exact (hA c hc).2.2.1 x y ((hA c hc).1 a x hxa hac) hyc
    · exact (hA a ha).2.2.1 x y hxa ((hA a ha).1 c y hyc hca)
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := (hb x).mp hx
    exact liftAcc M a b (hA a ha).1 hxa ((hA a ha).2.2.2 x hxa)

def positive : SetModel := ⟨Bool, fun x y => x = false ∧ y = true⟩

lemma posOrd (x : positive.U) : IsOrdinal positive x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y z h1 h2
    change z = false ∧ y = true at h1
    change y = false ∧ x = true at h2
    simp_all
  · intro a b c ha hb hc hab hbc
    change a = false ∧ x = true at ha
    change b = false ∧ x = true at hb
    change a = false ∧ b = true at hab
    simp_all
  · intro a b ha hb
    change a = false ∧ x = true at ha
    change b = false ∧ x = true at hb
    exact Or.inl (ha.1.trans hb.1.symm)
  · intro a ha
    change a = false ∧ x = true at ha
    constructor
    intro b hb
    change (b = false ∧ a = true) ∧ _ at hb
    simp_all

def negMem : Nat ⊕ Unit → Nat ⊕ Unit → Prop
  | .inl a, .inl b => a < b
  | .inl a, .inr _ => a % 2 = 0
  | .inr _, _ => False

def negative : SetModel := ⟨Nat ⊕ Unit, negMem⟩

lemma negAcc (a : negative.U) (n : Nat) :
    Acc (fun p q => negative.mem p q ∧ negative.mem p a ∧ negative.mem q a) (.inl n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    constructor
    intro y hy
    cases y with
    | inl m => exact ih m hy.1
    | inr u => exact False.elim hy.1

lemma negOrd (n : Nat) : IsOrdinal negative (.inl n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y z hzy hy
    cases y <;> cases z <;> simp [negative, negMem] at * <;> omega
  · intro x y z hx hy hz hxy hyz
    cases x <;> cases y <;> cases z <;> simp [negative, negMem] at * <;> omega
  · intro x y hx hy
    cases x <;> cases y <;> simp [negative, negMem] at * <;> omega
  · intro x hx
    cases x with
    | inl k => exact negAcc (.inl n) k
    | inr u => exact False.elim hx

lemma negNotOrd (u : Unit) : ¬ IsOrdinal negative (.inr u) := by
  intro h
  have f := h.1 (.inl 2) (.inl 1) (by change 1 < 2; decide) (by change 2 % 2 = 0; decide)
  exact (by decide : ¬ 1 % 2 = 0) f

lemma negNoUnion : ¬ HasUnion negative := by
  intro h
  obtain ⟨b, hb⟩ := h (.inr ())
  have all (n : Nat) : negative.mem (.inl n) b :=
    (hb _).mpr ⟨.inl (2 * (n+1)), by change 2 * (n+1) % 2 = 0; omega,
      by change n < 2 * (n+1); omega⟩
  cases b with
  | inl m => exact (Nat.lt_irrefl m) (all m)
  | inr u => exact (by decide : ¬ 1 % 2 = 0) (all 1)

end OMA.P_mo_487270

open OMA.P_mo_487270

theorem OMA.solution : type_of% @OMA.S_mo_487270.main := by
  refine ⟨?_, ?_, converse, ?_, ?_⟩
  · intro M S R U H X
    obtain ⟨b, hb, h⟩ := bound M R U X H.rank H.rank_isOrd
    obtain ⟨v, hv⟩ := S (H.stage b) (fun z => ∃ y, M.mem y X ∧ M.mem z y)
    refine ⟨v, fun z => ⟨fun hz => ((hv z).mp hz).2, ?_⟩⟩
    rintro ⟨y, hy, hz⟩
    exact (hv z).mpr ⟨H.stage_mono (H.rank y) b (H.rank_isOrd y) hb (h y hy) z
      (H.sub_stage y z hz), y, hy, hz⟩
  · intro M S R U P I X
    obtain ⟨b, _, h⟩ := bound M R U X I.domOrd I.domOrd_isOrd
    obtain ⟨T, ht⟩ := S (P.prod X b) (fun p => M.mem (P.snd p) (I.domOrd (P.fst p)))
    obtain ⟨V, hv⟩ := R T (fun p => I.enum (P.fst p) (P.snd p))
    refine ⟨V, fun z => ⟨?_, ?_⟩⟩
    · intro hz
      obtain ⟨p, hp, he⟩ := (hv z).mp hz
      obtain ⟨hp', hi⟩ := (ht p).mp hp
      exact ⟨P.fst p, (P.prod_mem X b p hp').1, (I.enum_iff _ _).mpr ⟨P.snd p, hi, he⟩⟩
    · rintro ⟨y, hy, hz⟩
      obtain ⟨g, hg, he⟩ := (I.enum_iff y z).mp hz
      obtain ⟨p, hp, hf, hs⟩ := P.prod_mk X b y g hy (h y hy g hg)
      exact (hv z).mpr ⟨p, (ht p).mpr ⟨hp, by rw [hf, hs]; exact hg⟩, by rw [hf, hs]; exact he⟩
  · have U : HasUnion positive := by
      intro X
      refine ⟨false, ?_⟩
      intro z
      constructor
      · intro h
        change z = false ∧ false = true at h
        simp at h
      · rintro ⟨y, hy, hz⟩
        change y = false ∧ X = true at hy
        change z = false ∧ y = true at hz
        simp_all
    have C : OrdComparable positive := by
      intro a b _ _
      cases a <;> cases b <;> simp [positive]
    refine ⟨positive, false, true, ?_, C, U, converse positive C U, posOrd false, posOrd true, by simp [positive]⟩
    intro x y h
    have h' := h false
    cases x <;> cases y <;> simp [positive] at *
  · refine ⟨negative, .inr (), ?_, ?_, ?_, ?_, negNoUnion⟩
    · intro x y h
      cases x with
      | inl n =>
        cases y with
        | inl m =>
          have h1 := h (.inl n)
          have h2 := h (.inl m)
          simp [negative, negMem] at h1 h2
          congr
          omega
        | inr u =>
          have h1 := h (.inl (2*n))
          simp [negative, negMem] at h1
          omega
      | inr u =>
        cases y with
        | inl n =>
          have h1 := h (.inl (2*n))
          simp [negative, negMem] at h1
          omega
        | inr v => cases u; cases v; rfl
    · intro x y hx hy
      cases x with
      | inr u => exact False.elim (negNotOrd u hx)
      | inl n =>
        cases y with
        | inr u => exact False.elim (negNotOrd u hy)
        | inl m => simp [negative, negMem]; omega
    · intro a ha
      cases a with
      | inl n => exact negOrd n
      | inr u => exact False.elim ha
    · intro U
      obtain ⟨b, _, hb⟩ := U (.inr ()) (by
        intro a ha
        cases a with
        | inl n => exact negOrd n
        | inr u => exact False.elim ha)
      have all (n : Nat) : negative.mem (.inl n) b :=
        (hb _).mpr ⟨.inl (2 * (n+1)), by change 2 * (n+1) % 2 = 0; omega,
          by change n < 2 * (n+1); omega⟩
      cases b with
      | inl m => exact (Nat.lt_irrefl m) (all m)
      | inr u => exact (by decide : ¬ 1 % 2 = 0) (all 1)
