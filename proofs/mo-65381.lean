import OMAStatements.S_mo_65381
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Arithmetic

open OMA.S_mo_65381 Cardinal

private lemma part1_self (kap : Cardinal.{0}) : HasAlmostDisjointFamily kap kap := by
  refine ⟨fun α _ => α, fun α β hne => ?_⟩
  have hempty : {x : kap.out | α = β} = ∅ := by
    ext x; simp [hne]
  rw [hempty]
  exact Set.finite_empty

private lemma part1_mono (mu lam kap : Cardinal.{0}) (hle : mu ≤ lam)
    (h : HasAlmostDisjointFamily lam kap) : HasAlmostDisjointFamily mu kap := by
  rcases h with ⟨f, hf⟩
  have hle' : #mu.out ≤ #lam.out := by simpa [Cardinal.mk_out] using hle
  rcases (Cardinal.le_def _ _).mp hle' with ⟨e⟩
  refine ⟨fun α x => f (e α) (e x), fun α β hne => ?_⟩
  have hfin : {y : lam.out | f (e α) y = f (e β) y}.Finite :=
    hf (e α) (e β) (fun heq => hne (e.injective heq))
  exact hfin.preimage e.injective.injOn

private lemma part2_succ_succ (kap : Cardinal.{0}) (hinf : ℵ₀ ≤ kap) :
    ¬ HasAlmostDisjointFamily (Order.succ (Order.succ kap)) kap := by
  rintro ⟨f, hf⟩
  let L := (Order.succ (Order.succ kap)).out
  let A := (Order.succ kap).out
  let K := kap.out
  have hAL : #A ≤ #L := by
    simp only [A, L, Cardinal.mk_out]
    exact Order.le_succ (Order.succ kap)
  rcases (Cardinal.le_def _ _).mp hAL with ⟨i⟩
  have hcov : ∀ x : L, ∃ p : {p : A × A // p.1 ≠ p.2}, f (i p.1.1) x = f (i p.1.2) x := by
    intro x
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun a : A => f (i a) x) := by
      intro a b hab
      by_contra hne
      exact hall ⟨(a, b), hne⟩ hab
    have hle : #A ≤ #K := Cardinal.mk_le_of_injective hinj
    simp only [A, K, Cardinal.mk_out] at hle
    exact not_lt_of_ge hle (Order.lt_succ kap)
  let E : {p : A × A // p.1 ≠ p.2} → Set L :=
    fun p => {x : L | f (i p.1.1) x = f (i p.1.2) x}
  have huniv : (Set.univ : Set L) = ⋃ p : {p : A × A // p.1 ≠ p.2}, E p := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]; exact hcov x
  have hL_le : #L ≤ Cardinal.sum (fun p : {p : A × A // p.1 ≠ p.2} => #(E p)) := by
    calc #L = #(Set.univ : Set L) := (Cardinal.mk_univ (α := L)).symm
      _ = #(⋃ p, E p) := by rw [huniv]
      _ ≤ Cardinal.sum (fun p => #(E p)) := Cardinal.mk_iUnion_le_sum_mk
  have hE_le : ∀ p : {p : A × A // p.1 ≠ p.2}, #(E p) ≤ ℵ₀ := by
    intro p
    have hfin : (E p).Finite := hf (i p.1.1) (i p.1.2) (fun heq => p.2 (i.injective heq))
    exact le_of_lt (Cardinal.lt_aleph0_iff_set_finite.mpr hfin)
  have hsum_le : Cardinal.sum (fun p : {p : A × A // p.1 ≠ p.2} => #(E p)) ≤
      #{p : A × A // p.1 ≠ p.2} * ℵ₀ := by
    calc Cardinal.sum (fun p => #(E p))
        ≤ Cardinal.sum (fun _ : {p : A × A // p.1 ≠ p.2} => ℵ₀) := Cardinal.sum_le_sum _ _ hE_le
      _ = #{p : A × A // p.1 ≠ p.2} * ℵ₀ := by
          rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, mul_comm]
  have hidx_le : #{p : A × A // p.1 ≠ p.2} ≤ Order.succ kap := by
    calc #{p : A × A // p.1 ≠ p.2}
        ≤ #(A × A) := Cardinal.mk_subtype_le _
      _ = #A * #A := by rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ = Order.succ kap * Order.succ kap := by simp only [A, Cardinal.mk_out]
      _ = Order.succ kap := Cardinal.mul_eq_self (le_trans hinf (Order.le_succ kap))
  have hfinal : Order.succ (Order.succ kap) ≤ Order.succ kap := by
    calc Order.succ (Order.succ kap)
        = #L := (Cardinal.mk_out _).symm
      _ ≤ #{p : A × A // p.1 ≠ p.2} * ℵ₀ := le_trans hL_le hsum_le
      _ ≤ Order.succ kap * ℵ₀ := mul_le_mul' hidx_le le_rfl
      _ ≤ Order.succ kap * Order.succ kap :=
          mul_le_mul' le_rfl (le_trans hinf (Order.le_succ kap))
      _ = Order.succ kap := Cardinal.mul_eq_self (le_trans hinf (Order.le_succ kap))
  exact not_lt_of_ge hfinal (Order.lt_succ (Order.succ kap))

private lemma part3_pow_aleph0 (kap lam : Cardinal.{0}) (hinf : ℵ₀ ≤ kap)
    (hlt : kap ^ ℵ₀ < lam) : ¬ HasAlmostDisjointFamily lam kap := by
  rintro ⟨f, hf⟩
  have hale_le_lam : ℵ₀ ≤ lam := by
    have h1 : kap ≤ kap ^ ℵ₀ := by
      calc kap = kap ^ (1 : Cardinal.{0}) := (Cardinal.power_one kap).symm
        _ ≤ kap ^ ℵ₀ := Cardinal.power_le_power_left
            (ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hinf))
            (le_of_lt Cardinal.one_lt_aleph0)
    exact le_trans hinf (le_trans h1 (le_of_lt hlt))
  have hnat_le : #ℕ ≤ #lam.out := by
    simpa [Cardinal.mk_denumerable, Cardinal.mk_out] using hale_le_lam
  rcases (Cardinal.le_def _ _).mp hnat_le with ⟨e⟩
  let Φ : lam.out → (ℕ → kap.out) := fun α n => f α (e n)
  have hnotinj : ¬ Function.Injective Φ := by
    intro hinj
    have hle : #lam.out ≤ #(ℕ → kap.out) := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_out, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_out, Cardinal.mk_denumerable] at hle
    exact not_lt_of_ge hle hlt
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨α, β, hΦ, hne⟩
  have hsub : Set.range e ⊆ {x : lam.out | f α x = f β x} := by
    rintro _ ⟨n, rfl⟩
    exact congr_fun hΦ n
  have hinf_range : (Set.range e).Infinite := Set.infinite_range_of_injective e.injective
  exact hinf_range ((hf α β hne).subset hsub)

private lemma part4_aleph1_aleph0 : HasAlmostDisjointFamily (Order.succ ℵ₀) ℵ₀ := by
  let L : Type := (Order.succ ℵ₀).out
  have hLcard : #L = Order.succ ℵ₀ := Cardinal.mk_out _
  rcases Cardinal.exists_ord_eq L with ⟨r, hr, htype⟩
  have : IsWellOrder L r := hr
  have hpred_countable : ∀ β : L, Countable {γ : L // r γ β ∨ γ = β} := by
    intro β
    classical
    have hlt_ord : Ordinal.typein r β < (Order.succ ℵ₀).ord := by
      have htype' : Ordinal.type r = (Order.succ ℵ₀).ord := by
        rw [← htype, hLcard]
      rw [← htype']
      exact Ordinal.typein_lt_type r β
    have hlt_card : (Ordinal.typein r β).card < Order.succ ℵ₀ :=
      Cardinal.lt_ord.mp hlt_ord
    have hle_aleph0 : (Ordinal.typein r β).card ≤ ℵ₀ :=
      Order.le_of_lt_succ hlt_card
    have hmk_lt : #{γ : L // r γ β} ≤ ℵ₀ := by
      have heq : #{γ : L // r γ β} = (Ordinal.typein r β).card := by
        change #{x : L // r x β} = ((Ordinal.typein r).toRelEmbedding β).card
        rw [← Ordinal.type_subrel r β, Ordinal.card_type]
      rwa [heq]
    have hcnt_lt : Countable {γ : L // r γ β} := Cardinal.mk_le_aleph0_iff.mp hmk_lt
    let split : {γ : L // r γ β ∨ γ = β} → Option {γ : L // r γ β} := fun γ =>
      if h : r γ.1 β then some ⟨γ.1, h⟩ else none
    have hsplit_inj : Function.Injective split := by
      intro x y hxy
      dsimp only [split] at hxy
      by_cases hx : r x.1 β <;> by_cases hy : r y.1 β <;> simp only [hx, hy, ↓reduceDIte] at hxy
      · injection hxy with h'
        exact Subtype.ext (congr_arg (Subtype.val : {γ : L // r γ β} → L) h')
      · cases hxy
      · cases hxy
      · have hx' : x.1 = β := x.2.resolve_left hx
        have hy' : y.1 = β := y.2.resolve_left hy
        exact Subtype.ext (hx'.trans hy'.symm)
    exact Function.Injective.countable hsplit_inj
  choose enum henum_inj using fun β : L =>
    (hpred_countable β).exists_injective_nat
  -- Define g β x for x ≤ β by well-founded recursion on β
  classical
  have hfin_below : ∀ (β : L) (n : ℕ),
      {α : {γ : L // r γ β ∨ γ = β} | enum β α < n}.Finite := by
    intro β n
    have hsub : {α : {γ : L // r γ β ∨ γ = β} | enum β α < n} ⊆
        enum β ⁻¹' (Finset.range n : Set ℕ) := by
      intro α hα; simpa [Finset.mem_range] using hα
    exact ((Finset.range n).finite_toSet.preimage (henum_inj β).injOn).subset hsub
  let step : ∀ (β : L), (∀ α : L, r α β → {x : L // r x α ∨ x = α} → ℕ) →
      {x : L // r x β ∨ x = β} → ℕ := fun β prev x =>
    let S : Finset {γ : L // r γ β ∨ γ = β} := (hfin_below β (enum β x)).toFinset
    1 + ∑ α ∈ S,
      if hα : r α.1 β then
        if hxα : r x.1 α.1 ∨ x.1 = α.1 then prev α.1 hα ⟨x.1, hxα⟩ else 0
      else 0
  let g : ∀ (β : L), {x : L // r x β ∨ x = β} → ℕ := hr.wf.fix step
  have hg_eq : ∀ (β : L) (x : {x : L // r x β ∨ x = β}),
      g β x =
        1 + ∑ α ∈ (hfin_below β (enum β x)).toFinset,
          if hα : r α.1 β then
            if hxα : r x.1 α.1 ∨ x.1 = α.1 then g α.1 ⟨x.1, hxα⟩ else 0
          else 0 := fun β x => by
    exact congr_fun (WellFounded.fix_eq hr.wf step β) x
  have hg_ne : ∀ (α β : L) (hαβ : r α β) (x : L) (hxα : r x α ∨ x = α),
      enum β ⟨α, Or.inl hαβ⟩ < enum β ⟨x, Or.inl (hxα.elim (fun h => IsTrans.trans _ _ _ h hαβ) (fun h => h ▸ hαβ))⟩ →
      g α ⟨x, hxα⟩ ≠ g β ⟨x, Or.inl (hxα.elim (fun h => IsTrans.trans _ _ _ h hαβ) (fun h => h ▸ hαβ))⟩ := by
    intro α β hαβ x hxα hlt
    let hxβ : r x β ∨ x = β := Or.inl (hxα.elim (fun h => IsTrans.trans _ _ _ h hαβ) (fun h => h ▸ hαβ))
    rw [hg_eq β ⟨x, hxβ⟩]
    let S := (hfin_below β (enum β ⟨x, hxβ⟩)).toFinset
    have hmem : (⟨α, Or.inl hαβ⟩ : {γ : L // r γ β ∨ γ = β}) ∈ S := by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact hlt
    have hle : g α ⟨x, hxα⟩ ≤
        ∑ γ ∈ S,
          if hγ : r γ.1 β then
            if hxγ : r x γ.1 ∨ x = γ.1 then g γ.1 ⟨x, hxγ⟩ else 0
          else 0 := by
      have hterm : (if hγ : r α β then if hxγ : r x α ∨ x = α then g α ⟨x, hxγ⟩ else 0 else 0) =
          g α ⟨x, hxα⟩ := by
        rw [dif_pos hαβ, dif_pos hxα]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun γ : {γ : L // r γ β ∨ γ = β} =>
        if hγ : r γ.1 β then if hxγ : r x γ.1 ∨ x = γ.1 then g γ.1 ⟨x, hxγ⟩ else 0 else 0)
        (fun _ _ => Nat.zero_le _) hmem
    dsimp only [S] at hle
    dsimp only at *
    omega
  -- Combine odd (x ≤ α) and even (α < x) branches into f : L → L → ℕ
  let fNat : L → L → ℕ := fun α x =>
    if hx : r x α ∨ x = α then
      2 * g α ⟨x, hx⟩ + 1
    else
      have hαx : r α x := by
        rcases trichotomous_of r x α with h1 | h2 | h3
        · exact (hx (Or.inl h1)).elim
        · exact (hx (Or.inr h2)).elim
        · exact h3
      2 * enum x ⟨α, Or.inl hαx⟩
  have hfNat_fin : ∀ α β : L, α ≠ β → {x : L | fNat α x = fNat β x}.Finite := by
    have hlt_case : ∀ α β : L, r α β → {x : L | fNat α x = fNat β x}.Finite := by
      intro α β hαβ
      let bound := enum β ⟨α, Or.inl hαβ⟩ + 1
      have hsub : {x : L | fNat α x = fNat β x} ⊆
          Subtype.val '' {y : {γ : L // r γ β ∨ γ = β} | enum β y < bound} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, fNat] at hx
        by_cases hxα : r x α ∨ x = α
        · have hxβ : r x β ∨ x = β :=
            Or.inl (hxα.elim (fun h => IsTrans.trans _ _ _ h hαβ) (fun h => h ▸ hαβ))
          rw [dif_pos hxα, dif_pos hxβ] at hx
          have hgeq : g α ⟨x, hxα⟩ = g β ⟨x, hxβ⟩ := by omega
          have hle : enum β ⟨x, hxβ⟩ ≤ enum β ⟨α, Or.inl hαβ⟩ := by
            by_contra hgt
            push Not at hgt
            exact hg_ne α β hαβ x hxα hgt hgeq
          exact ⟨⟨x, hxβ⟩, by simp only [Set.mem_ofPred_eq, bound]; omega, rfl⟩
        · by_cases hxβ : r x β ∨ x = β
          · rw [dif_neg hxα, dif_pos hxβ] at hx
            omega
          · rw [dif_neg hxα, dif_neg hxβ] at hx
            have hαx : r α x := by
              rcases trichotomous_of r x α with h1 | h2 | h3
              · exact (hxα (Or.inl h1)).elim
              · exact (hxα (Or.inr h2)).elim
              · exact h3
            have hβx : r β x := by
              rcases trichotomous_of r x β with h1 | h2 | h3
              · exact (hxβ (Or.inl h1)).elim
              · exact (hxβ (Or.inr h2)).elim
              · exact h3
            have henum_eq : enum x ⟨α, Or.inl hαx⟩ = enum x ⟨β, Or.inl hβx⟩ := by omega
            have hαβ_eq : (⟨α, Or.inl hαx⟩ : {γ : L // r γ x ∨ γ = x}) = ⟨β, Or.inl hβx⟩ :=
              henum_inj x henum_eq
            have heq : α = β := congr_arg Subtype.val hαβ_eq
            exact (irrefl_of r β (heq ▸ hαβ)).elim
      exact ((hfin_below β bound).image Subtype.val).subset hsub
    intro α β hne
    rcases trichotomous_of r α β with h1 | h2 | h3
    · exact hlt_case α β h1
    · exact (hne h2).elim
    · have hswap : {x : L | fNat α x = fNat β x} = {x : L | fNat β x = fNat α x} := by
        ext x; exact eq_comm
      rw [hswap]
      exact hlt_case β α h3
  have heqK : #ℕ = #((ℵ₀ : Cardinal.{0}).out) := by
    rw [Cardinal.mk_denumerable, Cardinal.mk_out]
  rcases Cardinal.eq.mp heqK with ⟨eK⟩
  refine ⟨fun α x => eK (fNat α x), fun α β hne => ?_⟩
  have hsame : {x : L | eK (fNat α x) = eK (fNat β x)} = {x : L | fNat α x = fNat β x} := by
    ext x; exact eK.injective.eq_iff
  rw [hsame]
  exact hfNat_fin α β hne

theorem OMA.solution : type_of% @OMA.S_mo_65381.main :=
  ⟨part1_self, part1_mono, part2_succ_succ, part3_pow_aleph0, part4_aleph1_aleph0⟩
