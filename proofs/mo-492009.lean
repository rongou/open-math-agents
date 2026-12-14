import OMAStatements.S_mo_492009

/- The question is due to Zuhair Al-Johar (2025-05-03).
The source had no answer or comment. We use an ultraproduct of finite
initial segments of the binary coding of hereditarily finite sets. -/

open OMA.S_mo_492009 FirstOrder FirstOrder.Language Filter

noncomputable section

namespace FiniteSetModel

abbrev D (i : ℕ) := Fin (i + 1)
abbrev U := hyperfilter ℕ
abbrev M := U.toFilter.Product D
abbrev Seq := ∀ i, D i
abbrev mk (f : Seq) : M := (f : M)
abbrev bits := Finset.equivBitIndices

def rel {i : ℕ} (a b : D i) : Prop := a.val ∈ bits b.val

noncomputable def model : lang.Structure M := by
  letI : ∀ i, lang.Structure (D i) := fun _ => membershipStructure rel
  exact Ultraproduct.«structure» (M := D) (u := U)

noncomputable def E (x y : M) := model.RelMap MemRel.mem ![x, y]

theorem mem_mk (a b : Seq) : E (mk a) (mk b) ↔ ∀ᶠ i in U, rel (a i) (b i) := by
  letI : ∀ i, lang.Structure (D i) := fun _ => membershipStructure rel
  let v : Fin 2 → Seq := ![a, b]
  have heq : ![mk a, mk b] = fun j => mk (v j) := by funext j; fin_cases j <;> rfl
  unfold E
  rw [heq]
  exact relMap_quotient_mk' (L := lang) (U.toFilter.productSetoid D) MemRel.mem v

theorem mk_eq (a b : Seq) : mk a = mk b ↔ ∀ᶠ i in U, a i = b i := Quotient.eq''

theorem model_eq : membershipStructure E = model := by
  apply Structure.ext
  · funext n f
    nomatch f
  · funext n r
    cases r with
    | mem =>
      funext v
      change model.RelMap MemRel.mem ![v 0, v 1] = model.RelMap MemRel.mem v
      congr 1
      funext j
      fin_cases j <;> rfl

theorem transfer {β : Type} (φ : lang.Formula β) (v : β → Seq) :
    @Formula.Realize lang M (membershipStructure E) _ φ (fun j => mk (v j)) ↔
      ∀ᶠ i in U, @Formula.Realize lang (D i) (membershipStructure rel) _ φ (fun j => v j i) := by
  rw [model_eq]
  letI : ∀ i, lang.Structure (D i) := fun _ => membershipStructure rel
  exact Ultraproduct.realize_formula_cast (M := D) (u := U) φ v

theorem all_event (P : (i : ℕ) → D i → Prop) :
    (∀ x : Seq, ∀ᶠ i in U, P i (x i)) ↔ ∀ᶠ i in U, ∀ a, P i a := by
  classical
  constructor
  · intro h
    let f : Seq := fun i => Classical.epsilon (fun a => ¬ P i a)
    filter_upwards [h f] with i hi
    by_contra! hex
    exact Classical.epsilon_spec hex hi
  · intro h x
    exact h.mono fun i hi => hi (x i)

theorem coord_ext (i : ℕ) (a b : D i) (h : ∀ z, rel z a ↔ rel z b) : a = b := by
  apply Fin.ext
  apply bits.injective
  apply Finset.ext
  intro k
  by_cases hk : k < i + 1
  · exact h ⟨k, hk⟩
  · have hn (z : D i) : k ∉ bits z.val := by
      intro hz
      have hb : k ∈ z.val.bitIndices := List.mem_toFinset.mp hz
      have hpow := Nat.two_pow_le_of_mem_bitIndices hb
      have := Nat.lt_two_pow_self (n := k)
      have := z.isLt
      omega
    exact iff_of_false (hn a) (hn b)

theorem model_ext (a b : M) (h : ∀ z, E z a ↔ E z b) : a = b := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  apply (mk_eq a b).2
  apply Filter.Eventually.mono _ (fun i hi => coord_ext i (a i) (b i) hi)
  apply (all_event _).1
  intro f
  have hf := h (mk f)
  change E (mk f) (mk a) ↔ E (mk f) (mk b) at hf
  simp only [mem_mk] at hf
  have h1 := Ultrafilter.eventually_imp.mpr hf.mp
  have h2 := Ultrafilter.eventually_imp.mpr hf.mpr
  exact h1.and h2 |>.mono fun _ hh => ⟨hh.1, hh.2⟩

def trunc (n : ℕ) : Seq := fun i => ⟨min n i, by omega⟩
def std (n : ℕ) : M := mk (trunc n)

theorem trunc_lim (n : ℕ) : ∀ᶠ i in U, (trunc n i).val = n :=
  (show ∀ᶠ i in U, n ≤ i from Nat.hyperfilter_le_atTop (eventually_ge_atTop n)).mono
    fun _ hi => min_eq_left hi

theorem mem_std (x : M) (n : ℕ) : E x (std n) ↔ ∃ k ∈ bits n, x = std k := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  change E (mk a) (mk (trunc n)) ↔ _
  rw [mem_mk]
  constructor
  · intro h
    have hev : ∀ᶠ i in U, ∃ k ∈ (bits n : Set ℕ), (a i).val = k := by
      filter_upwards [h, trunc_lim n] with i hi hn
      refine ⟨(a i).val, ?_, rfl⟩
      change (a i).val ∈ bits n
      simpa only [rel, hn] using hi
    obtain ⟨k, hk, hval⟩ := (Ultrafilter.eventually_exists_mem_iff (bits n).finite_toSet).mp hev
    refine ⟨k, hk, (mk_eq _ _).2 ?_⟩
    filter_upwards [hval, trunc_lim k] with i ha hb
    exact Fin.ext (ha.trans hb.symm)
  · rintro ⟨k, hk, he⟩
    have hv := (mk_eq a (trunc k)).1 he
    filter_upwards [hv, trunc_lim k, trunc_lim n] with i hi hki hni
    simpa only [rel, hi, hki, hni] using hk

theorem mem_code (x : M) (s : Finset ℕ) :
    E x (std (bits.symm s)) ↔ ∃ k ∈ s, x = std k := by
  rw [mem_std, Equiv.apply_symm_apply]


/- A subset of a standard finite set is coded by the bits satisfying
its membership predicate. Extensionality identifies this code with any
existing object having exactly those members. -/
theorem separation (c : ℕ) (P : M → Prop) :
    ∃ k : ℕ, (∀ y, E y (std k) ↔ E y (std c) ∧ P y) ∧
      bits k ⊆ bits c := by
  classical
  let s := (bits c).filter (fun j => P (std j))
  refine ⟨bits.symm s, ?_, by simpa [s] using Finset.filter_subset (fun j => P (std j)) (bits c)⟩
  intro y
  rw [mem_code, mem_std]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨j, h1, rfl⟩, h2⟩
  · rintro ⟨⟨j, hj, rfl⟩, hp⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hp⟩, rfl⟩

theorem levels (n : ℕ) : ∃ c, atLevel E n (std c) := by
  classical
  induction n with
  | zero =>
    refine ⟨bits.symm ∅, fun y hy => ?_⟩
    simpa using (mem_code y ∅).mp hy
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    let subs := (bits c).powerset.image bits.symm
    refine ⟨bits.symm subs, std c, hc, ?_⟩
    intro y
    rw [mem_code]
    constructor
    · rintro ⟨j, hj, rfl⟩ z hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨k, hk, rfl⟩ := (mem_code z s).mp hz
      exact (mem_std _ c).mpr ⟨k, Finset.mem_powerset.mp hs hk, rfl⟩
    · intro h
      obtain ⟨j, hj, hsub⟩ := separation c (fun z => E z y)
      have hEq : y = std j := model_ext _ _ fun z => by
        rw [hj]
        exact ⟨fun hz => ⟨h z hz, hz⟩, And.right⟩
      refine ⟨j, ?_, hEq⟩
      exact Finset.mem_image.mpr ⟨bits j, Finset.mem_powerset.mpr hsub, bits.symm_apply_apply j⟩

theorem empty_std (x : M) : ¬ E x (std (bits.symm ∅)) := by
  rw [mem_code]
  simp

theorem finite_no_chain {A : Type} [Finite A] (P : A → Prop) (R : A → A → Prop)
    (irr : ∀ a, ¬ R a a) (tr : ∀ a b c, R a b → R b c → R a c)
    (step : ∀ a, P a → ∃ b, P b ∧ R a b) (x : A) : ¬ P x := by
  letI : IsTrans A (Function.swap R) := ⟨fun a b c h1 h2 => tr c b a h2 h1⟩
  letI : Std.Irrefl (Function.swap R) := ⟨irr⟩
  apply (Finite.wellFounded_of_trans_of_irrefl (Function.swap R)).induction x
  intro a ih ha
  obtain ⟨b, hb, hab⟩ := step a ha
  exact ih b hab hb

/- Transfer the three order assumptions to the finite factors. On almost
every factor, a definable subset with a strict successor everywhere is empty. -/
theorem no_chain (P : M → Prop) (R : M → M → Prop)
    (p : (i : ℕ) → D i → Prop) (r : (i : ℕ) → D i → D i → Prop)
    (hp : ∀ f : Seq, P (mk f) ↔ ∀ᶠ i in U, p i (f i))
    (hr : ∀ f g : Seq, R (mk f) (mk g) ↔ ∀ᶠ i in U, r i (f i) (g i))
    (irr : ∀ a, ¬ R a a) (tr : ∀ a b c, R a b → R b c → R a c)
    (step : ∀ a, P a → ∃ b, P b ∧ R a b) (y : M) : ¬ P y := by
  have hirr : ∀ᶠ i in U, ∀ a, ¬ r i a a := (all_event _).mp fun f =>
    Ultrafilter.eventually_not.mpr fun h => irr _ ((hr f f).mpr h)
  have htr : ∀ᶠ i in U, ∀ a b c, r i a b → r i b c → r i a c := by
    apply (all_event _).mp
    intro a
    apply (all_event _).mp
    intro b
    apply (all_event _).mp
    intro c
    apply Ultrafilter.eventually_imp.mpr
    intro hab
    apply Ultrafilter.eventually_imp.mpr
    exact fun hbc => (hr a c).mp (tr _ _ _ ((hr a b).mpr hab) ((hr b c).mpr hbc))
  have hstep : ∀ᶠ i in U, ∀ a, p i a → ∃ b, p i b ∧ r i a b := by
    apply (all_event _).mp
    intro a
    apply Ultrafilter.eventually_imp.mpr
    intro ha
    obtain ⟨b, hb, hab⟩ := step _ ((hp a).mpr ha)
    obtain ⟨g, rfl⟩ := Quotient.exists_rep b
    filter_upwards [(hp g).mp hb, (hr a g).mp hab] with i h1 h2
    exact ⟨g i, h1, h2⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep y
  intro hy
  obtain ⟨i, h1, h2, h3, h4⟩ := (hirr.and (htr.and (hstep.and ((hp f).mp hy)))).exists
  exact finite_no_chain _ _ h1 h2 h3 _ h4

theorem infinite_schema (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) (v : ℕ → M) :
    letI : lang.Structure M := membershipStructure E
    let P : M → Prop := fun y => φ.Realize (fun _ => y)
    let R : M → M → Prop := fun a b => ψ.Realize (args a b v)
    (∀ a, ¬ R a a) → (∀ a b c, R a b → R b c → R a c) →
      (∀ a, P a → ∃ b, P b ∧ R a b) → ∃ x, ∀ y, E y x ↔ P y ∧ y ≠ x := by
  classical
  letI : lang.Structure M := membershipStructure E
  let P (y : M) := φ.Realize fun _ => y
  let R (a b : M) := ψ.Realize (args a b v)
  let w : ℕ → Seq := fun n => Quotient.out (v n)
  have hw (n : ℕ) : mk (w n) = v n := Quotient.out_eq _
  let p (i : ℕ) (a : D i) := @Formula.Realize lang (D i) (membershipStructure rel) _ φ (fun _ => a)
  let r (i : ℕ) (a b : D i) := @Formula.Realize lang (D i) (membershipStructure rel) _ ψ
    (args a b (fun n => w n i))
  have hp (a : Seq) : P (mk a) ↔ ∀ᶠ i in U, p i (a i) := transfer φ (fun _ => a)
  have hr (a b : Seq) : R (mk a) (mk b) ↔ ∀ᶠ i in U, r i (a i) (b i) := by
    let val := args a b w
    have h1 : (fun j => mk (val j)) = args (mk a) (mk b) v := by
      funext j
      cases j with
      | zero => rfl
      | succ j => cases j with
        | zero => rfl
        | succ j => exact hw j
    have h2 (i : ℕ) : (fun j => val j i) = args (a i) (b i) (fun n => w n i) := by
      funext j
      cases j with
      | zero => rfl
      | succ j => cases j <;> rfl
    simpa only [h1, h2, R, r] using transfer ψ val
  change (∀ a, ¬ R a a) → (∀ a b c, R a b → R b c → R a c) →
    (∀ a, P a → ∃ b, P b ∧ R a b) → ∃ x, ∀ y, E y x ↔ P y ∧ y ≠ x
  intro hi ht hstep
  refine ⟨std (bits.symm ∅), fun y => iff_of_false (empty_std y) ?_⟩
  exact fun h => no_chain P R p r hp hr hi ht hstep y h.1

end FiniteSetModel

open FiniteSetModel

theorem OMA.solution : type_of% @OMA.S_mo_492009.main := by
  intro h
  apply h
  refine ⟨M, E, inferInstance, model_ext, ?_, infinite_schema⟩
  intro n φ v
  obtain ⟨c, hc⟩ := levels n
  letI : lang.Structure M := membershipStructure E
  obtain ⟨s, hs, _⟩ := separation c (fun y => φ.Realize (args y (std c) v))
  exact ⟨std c, std s, hc, hs⟩

end
