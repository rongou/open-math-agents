import FormalConjectures.ErdosProblems.«724»
import Mathlib

/-!
# Proof of Chowla-Erdos-Straus (1960): `maxMOLS n >> n ^ (1 / 91)`

Credit: @liuweid95-hash.
Section 1 adapts MOLS constructions from merged proofs by @ivillar, @ptc-prover-bot, @green-notes.
Section 1 builds MOLS via orthogonal arrays (Galois fields, MacNeish product, Wilson recursion).
Sections 2-4 give an elementary Brun combinatorial sieve via Chebyshev's theta bound.
Section 5 deduces the Chowla-Erdos-Straus lower bound.
-/

namespace OMAChowla724

open Finset Filter Real Erdos724
open scoped Classical

section MOLS

private def IsOA {α : Type*} (k : ℕ) (S : Set (Fin k → α)) : Prop :=
  ∀ a b : Fin k, a ≠ b → Set.BijOn (fun r => (r a, r b)) S Set.univ

private def HasOA (d n : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (S : Set (Fin d → α)), Fintype.card α = n ∧ IsOA d S

private lemma oa_inj {α : Type*} {k : ℕ} {S : Set (Fin k → α)} (h : IsOA k S)
    {a b : Fin k} (hab : a ≠ b) {r r' : Fin k → α} (hr : r ∈ S) (hr' : r' ∈ S)
    (h1 : r a = r' a) (h2 : r b = r' b) : r = r' :=
  (h a b hab).injOn hr hr' (Prod.ext h1 h2)

private lemma oa_ex {α : Type*} {k : ℕ} {S : Set (Fin k → α)} (h : IsOA k S)
    {a b : Fin k} (hab : a ≠ b) (x y : α) : ∃ r ∈ S, r a = x ∧ r b = y := by
  obtain ⟨r, hr, he⟩ := (h a b hab).surjOn (Set.mem_univ (x, y))
  exact ⟨r, hr, (Prod.ext_iff.mp he).1, (Prod.ext_iff.mp he).2⟩

private lemma oa_of_range {ι α : Type*} [Fintype ι] [Fintype α] {k : ℕ} (f : ι → Fin k → α)
    (hcard : Fintype.card ι = Fintype.card α * Fintype.card α)
    (h : ∀ a b : Fin k, a ≠ b → Function.Injective fun i => (f i a, f i b)) :
    IsOA k (Set.range f) := by
  intro a b hab
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; rw [h a b hab hij]
  · intro xy _
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨h a b hab, by rw [hcard, Fintype.card_prod]⟩).2 xy
    exact ⟨f i, ⟨i, rfl⟩, hi⟩

private lemma oa_relabel {α β : Type*} {d : ℕ} {S : Set (Fin d → α)} (hS : IsOA d S)
    (e : Fin d → α ≃ β) : IsOA d ((fun (r : Fin d → α) i => e i (r i)) '' S) := by
  intro a b hab
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ eq
    rw [oa_inj hS hab hr hs ((e a).injective (Prod.mk.inj eq).1) ((e b).injective (Prod.mk.inj eq).2)]
  · rintro ⟨x, y⟩ -
    obtain ⟨r, hr, hx, hy⟩ := oa_ex hS hab ((e a).symm x) ((e b).symm y)
    exact ⟨_, ⟨r, hr, rfl⟩, by simp [hx, hy]⟩

private lemma hasOA_one (d : ℕ) : HasOA d 1 := by
  refine ⟨Unit, inferInstance, {fun _ => ()}, by simp, fun a b _ => ⟨fun _ _ => trivial, ?_, ?_⟩⟩
  · intro _ h1 _ h2 _; rw [h1, h2]
  · rintro ⟨⟨⟩, ⟨⟩⟩ -; exact ⟨fun _ => (), rfl, rfl⟩

private lemma hasOA_mul {d a b : ℕ} (ha : HasOA d a) (hb : HasOA d b) : HasOA d (a * b) := by
  obtain ⟨α, _, S1, hc1, h1⟩ := ha
  obtain ⟨β, _, S2, hc2, h2⟩ := hb
  refine ⟨α × β, inferInstance, {r | (Prod.fst ∘ r) ∈ S1 ∧ (Prod.snd ∘ r) ∈ S2},
    by simp [hc1, hc2], fun i j hij => ⟨fun _ _ => trivial, ?_, ?_⟩⟩
  · intro r hr s hs eq
    simp only [Prod.ext_iff] at eq
    have e1 := oa_inj h1 hij hr.1 hs.1 eq.1.1 eq.2.1
    have e2 := oa_inj h2 hij hr.2 hs.2 eq.1.2 eq.2.2
    funext k; exact Prod.ext (congrFun e1 k) (congrFun e2 k)
  · rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ -
    obtain ⟨r1, hr1, hx1, hy1⟩ := oa_ex h1 hij x1 y1
    obtain ⟨r2, hr2, hx2, hy2⟩ := oa_ex h2 hij x2 y2
    exact ⟨fun k => (r1 k, r2 k), ⟨hr1, hr2⟩, by simp [hx1, hx2, hy1, hy2]⟩

private lemma hasOA_prime_pow {d p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hd : d ≤ p ^ k) :
    HasOA (d + 1) (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p k (by omega)
  let e : Fin (p ^ k) ≃ GaloisField p k := (Fintype.equivFinOfCardEq hcard).symm
  let c : Fin d → GaloisField p k := fun i => e ⟨i.val, by omega⟩
  have hc_inj : Function.Injective c := fun i j h =>
    Fin.ext (by simpa using congrArg Fin.val (e.injective h))
  let f : GaloisField p k × GaloisField p k → Fin (d + 1) → GaloisField p k :=
    fun p => Fin.cases p.1 (fun i => c i * p.1 + p.2)
  refine ⟨GaloisField p k, inferInstance, Set.range f, hcard, oa_of_range f (Fintype.card_prod _ _) ?_⟩
  intro a b hab ⟨x, y⟩ ⟨x', y'⟩ eq
  simp only [Prod.mk.injEq] at eq
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · exact (hab rfl).elim
    · simp only [f, Fin.cases_zero, Fin.cases_succ] at eq
      exact Prod.ext eq.1 (add_left_cancel (eq.1 ▸ eq.2))
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · simp only [f, Fin.cases_zero, Fin.cases_succ] at eq
      exact Prod.ext eq.2 (add_left_cancel (eq.2 ▸ eq.1))
    · simp only [f, Fin.cases_succ] at eq
      have hne : c i - c j ≠ 0 := sub_ne_zero.mpr fun h => hab (by rw [hc_inj h])
      have hx : x = x' := sub_eq_zero.mp (mul_left_cancel₀ hne (by linear_combination eq.1 - eq.2))
      exact Prod.ext hx (add_left_cancel (hx ▸ eq.1))

private lemma hasOA_macNeish {d n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, d ≤ p ^ n.factorization p) : HasOA (d + 1) n := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 1 ≤ n.factorization p ∧ d ≤ p ^ n.factorization p) →
      HasOA (d + 1) (∏ p ∈ s, p ^ n.factorization p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hasOA_one (d + 1)
    | @insert p s hp ih =>
      intro hs
      rw [Finset.prod_insert hp]
      have hp' := hs p (Finset.mem_insert_self p s)
      exact hasOA_mul (hasOA_prime_pow hp'.1 hp'.2.1 hp'.2.2)
        (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
  have heq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  rw [← heq]
  exact hprod n.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn (Nat.dvd_of_mem_primeFactors hp),
      h p hp⟩

private def rowA {T U M : Type*} {d : ℕ} (β : Fin (d + 1) → T) (r : Fin d → M) :
    Fin d → (T × M) ⊕ U :=
  fun g => Sum.inl (β g.castSucc, r g)

private def rowB {T U M : Type*} {d : ℕ} (β : Fin (d + 1) → T) (k : U) (r : Fin d → Option M) :
    Fin d → (T × M) ⊕ U :=
  fun g => (r g).elim (Sum.inr k) (fun s => Sum.inl (β g.castSucc, s))

private def gluedOA {T U M : Type*} {d : ℕ}
    (S5 : Set (Fin (d + 1) → T)) (S3 : Set (Fin d → M)) (S4 : Set (Fin d → Option M))
    (SU : Set (Fin d → U)) (ι : U → T) : Set (Fin d → (T × M) ⊕ U) :=
  {x | ∃ β ∈ S5, (∀ k, ι k ≠ β (Fin.last d)) ∧ ∃ r ∈ S3, x = rowA β r} ∪
  {x | ∃ β ∈ S5, ∃ k, ι k = β (Fin.last d) ∧ ∃ r ∈ S4, r ≠ (fun _ => none) ∧ x = rowB β k r} ∪
  {x | ∃ r ∈ SU, x = fun g => Sum.inr (r g)}

private lemma rowB_eq_inl {T U M : Type*} {d : ℕ} {β : Fin (d + 1) → T} {k : U}
    {r : Fin d → Option M} {g : Fin d} {p : T × M} :
    rowB β k r g = Sum.inl p ↔ ∃ s, r g = some s ∧ p = (β g.castSucc, s) := by
  unfold rowB; cases r g <;> simp [eq_comm]

private lemma rowB_eq_inr {T U M : Type*} {d : ℕ} {β : Fin (d + 1) → T} {k : U}
    {r : Fin d → Option M} {g : Fin d} {k' : U} :
    rowB β k r g = Sum.inr k' ↔ r g = none ∧ k = k' := by
  unfold rowB; cases r g <;> simp

private lemma wilson_OA {T U M : Type*} {d : ℕ}
    {S5 : Set (Fin (d + 1) → T)} {S3 : Set (Fin d → M)}
    {S4 : Set (Fin d → Option M)} {SU : Set (Fin d → U)} {ι : U → T}
    (h5 : IsOA (d + 1) S5) (h3 : IsOA d S3) (h4 : IsOA d S4) (hnone : (fun _ => none) ∈ S4)
    (hU : IsOA d SU) (hι : Function.Injective ι) : IsOA d (gluedOA S5 S3 S4 SU ι) := by
  intro a b hab
  have hab' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective _ h)
  have ha4 : a.castSucc ≠ Fin.last d := Fin.castSucc_ne_last a
  have hb4 : b.castSucc ≠ Fin.last d := Fin.castSucc_ne_last b
  have allnone : ∀ r ∈ S4, r a = none → r b = none → r = fun _ => none := fun r hr =>
    oa_inj h4 hab hr hnone
  have hAB : ∀ {β γ k} {r : Fin d → M} {s : Fin d → Option M}, β ∈ S5 → (∀ k, ι k ≠ β (Fin.last d)) → γ ∈ S5 →
      ι k = γ (Fin.last d) → rowA β r a = rowB γ k s a → rowA β r b = rowB γ k s b → False := by
    intro β γ k r s hβ hβι hγ hk e1 e2
    obtain ⟨_, _, p1⟩ := rowB_eq_inl.mp e1.symm
    obtain ⟨_, _, p2⟩ := rowB_eq_inl.mp e2.symm
    exact hβι k ((oa_inj h5 hab' hβ hγ (Prod.mk.inj p1).1 (Prod.mk.inj p2).1) ▸ hk)
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro x hx y hy hxy
    obtain ⟨hxa, hxb⟩ := Prod.mk.inj hxy
    rcases hx with (⟨β, hβ, hβι, r, hr, rfl⟩ | ⟨β, hβ, k, hk, r, hr, hrn, rfl⟩) | ⟨r, hr, rfl⟩ <;>
    rcases hy with (⟨γ, hγ, hγι, s, hs, rfl⟩ | ⟨γ, hγ, k', hk', s, hs, hsn, rfl⟩) | ⟨s, hs, rfl⟩
    · simp only [rowA, Sum.inl.injEq, Prod.mk.injEq] at hxa hxb
      rw [oa_inj h5 hab' hβ hγ hxa.1 hxb.1, oa_inj h3 hab hr hs hxa.2 hxb.2]
    · exact (hAB hβ hβι hγ hk' hxa hxb).elim
    · simp [rowA] at hxa
    · exact (hAB hγ hγι hβ hk hxa.symm hxb.symm).elim
    · have hmatch : ∀ g : Fin d, rowB β k r g = rowB γ k' s g →
          (r g = none ∧ s g = none ∧ k = k') ∨
          (∃ v, r g = some v ∧ s g = some v ∧ β g.castSucc = γ g.castSucc) := by
        intro g hg
        cases hrg : r g with
        | none =>
          rw [show rowB β k r g = Sum.inr k by simp [rowB, hrg]] at hg
          obtain ⟨hsg, rfl⟩ := rowB_eq_inr.mp hg.symm
          exact Or.inl ⟨rfl, hsg, rfl⟩
        | some v =>
          rw [show rowB β k r g = Sum.inl (β g.castSucc, v) by simp [rowB, hrg]] at hg
          obtain ⟨w, hsg, e⟩ := rowB_eq_inl.mp hg.symm
          exact Or.inr ⟨v, rfl, by rw [hsg, (Prod.mk.inj e).2], (Prod.mk.inj e).1⟩
      rcases hmatch a hxa with ⟨hra, hsa, rfl⟩ | ⟨v, hra, hsa, e1⟩ <;>
      rcases hmatch b hxb with ⟨hrb, hsb, hkk⟩ | ⟨w, hrb, hsb, e2⟩
      · exact absurd (allnone r hr hra hrb) hrn
      · have hβγ := oa_inj h5 hb4 hβ hγ e2 (hk.symm.trans hk')
        rw [hβγ, oa_inj h4 hab hr hs (hra.trans hsa.symm) (hrb.trans hsb.symm)]
      · subst hkk
        have hβγ := oa_inj h5 ha4 hβ hγ e1 (hk.symm.trans hk')
        rw [hβγ, oa_inj h4 hab hr hs (hra.trans hsa.symm) (hrb.trans hsb.symm)]
      · have hβγ := oa_inj h5 hab' hβ hγ e1 e2
        have hkk := hι (hk.trans ((congrFun hβγ (Fin.last d)).trans hk'.symm))
        rw [hβγ, hkk, oa_inj h4 hab hr hs (hra.trans hsa.symm) (hrb.trans hsb.symm)]
    · exact absurd (allnone r hr (rowB_eq_inr.mp hxa).1 (rowB_eq_inr.mp hxb).1) hrn
    · simp [rowA] at hxa
    · exact absurd (allnone s hs (rowB_eq_inr.mp hxa.symm).1 (rowB_eq_inr.mp hxb.symm).1) hsn
    · simp only [Sum.inr.injEq] at hxa hxb
      rw [oa_inj hU hab hr hs hxa hxb]
  · rintro ⟨P, Q⟩ -
    rcases P with ⟨p, α⟩ | k <;> rcases Q with ⟨q, α'⟩ | k'
    · obtain ⟨β, hβ, e1, e2⟩ := oa_ex h5 hab' p q
      by_cases hι' : ∃ k, ι k = β (Fin.last d)
      · obtain ⟨k, hk⟩ := hι'
        obtain ⟨r, hr, r1, r2⟩ := oa_ex h4 hab (some α) (some α')
        exact ⟨rowB β k r, Or.inl (Or.inr ⟨β, hβ, k, hk, r, hr, fun h => by simp [h] at r1, rfl⟩),
          by simp [rowB, r1, r2, e1, e2]⟩
      · push Not at hι'
        obtain ⟨r, hr, r1, r2⟩ := oa_ex h3 hab α α'
        exact ⟨rowA β r, Or.inl (Or.inl ⟨β, hβ, hι', r, hr, rfl⟩), by simp [rowA, r1, r2, e1, e2]⟩
    · obtain ⟨β, hβ, e1, e2⟩ := oa_ex h5 ha4 p (ι k')
      obtain ⟨r, hr, r1, r2⟩ := oa_ex h4 hab (some α) none
      exact ⟨rowB β k' r, Or.inl (Or.inr ⟨β, hβ, k', e2.symm, r, hr, fun h => by simp [h] at r1, rfl⟩),
        by simp [rowB, r1, r2, e1]⟩
    · obtain ⟨β, hβ, e1, e2⟩ := oa_ex h5 hb4 q (ι k)
      obtain ⟨r, hr, r1, r2⟩ := oa_ex h4 hab none (some α')
      exact ⟨rowB β k r, Or.inl (Or.inr ⟨β, hβ, k, e2.symm, r, hr, fun h => by simp [h] at r2, rfl⟩),
        by simp [rowB, r1, r2, e1]⟩
    · obtain ⟨r, hr, r1, r2⟩ := oa_ex hU hab k k'
      exact ⟨fun g => Sum.inr (r g), Or.inr ⟨r, hr, rfl⟩, by simp [r1, r2]⟩

private lemma hasOA_wilson {d m t u : ℕ} (hut : u ≤ t)
    (ht : HasOA (d + 3) t) (hm : HasOA (d + 2) m) (hm1 : HasOA (d + 2) (m + 1))
    (hu : HasOA (d + 2) u) : HasOA (d + 2) (m * t + u) := by
  obtain ⟨T, _, S5, hTc, h5⟩ := ht
  obtain ⟨M, _, S3, hMc, h3⟩ := hm
  obtain ⟨M1, _, S4', hM1c, h4'⟩ := hm1
  obtain ⟨U, _, SU, hUc, hU⟩ := hu
  let e : M1 ≃ Option M := Fintype.equivOfCardEq (by simp [hM1c, hMc])
  obtain ⟨r0, hr0, _, _⟩ := oa_ex h4' (show (0 : Fin (d + 2)) ≠ 1 from Fin.zero_ne_one)
    (e.symm none) (e.symm none)
  let E (i : Fin (d + 2)) := e.trans (Equiv.swap (e (r0 i)) none)
  have hnone : (fun _ => none) ∈ (fun r i => E i (r i)) '' S4' := ⟨r0, hr0, by funext i; simp [E]⟩
  let ι : U ↪ T := (Fintype.equivFinOfCardEq hUc).toEmbedding.trans
    ((Fin.castLEEmb hut).trans (Fintype.equivFinOfCardEq hTc).symm.toEmbedding)
  exact ⟨(T × M) ⊕ U, inferInstance, gluedOA S5 S3 _ SU ι,
    by simp [hTc, hMc, hUc, mul_comm],
    wilson_OA h5 h3 (oa_relabel h4' E) hnone hU ι.injective⟩

private lemma hasOA_to_maxMOLS {s n : ℕ} (hn : 2 ≤ n) (h : HasOA (s + 2) n) : s ≤ maxMOLS n := by
  obtain ⟨α, _, S, hcard, hS⟩ := h
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let a : Fin (s + 2) := 0
  let b : Fin (s + 2) := (0 : Fin (s + 1)).succ
  let c (i : Fin s) := i.succ.succ
  have hab : a ≠ b := Ne.symm (Fin.succ_ne_zero _)
  let row (p : Fin n × Fin n) := (oa_ex hS hab (e.symm p.1) (e.symm p.2)).choose
  have hr (p : Fin n × Fin n) : row p ∈ S ∧ row p a = e.symm p.1 ∧ row p b = e.symm p.2 :=
    (oa_ex hS hab _ _).choose_spec
  have key {u v : Fin (s + 2)} (huv : u ≠ v) {p q : Fin n × Fin n}
      (hu : row p u = row q u) (hv : row p v = row q v) : p = q := by
    have eq := oa_inj hS huv (hr p).1 (hr q).1 hu hv
    exact Prod.ext (e.symm.injective ((hr p).2.1.symm.trans ((congrFun eq a).trans (hr q).2.1)))
      (e.symm.injective ((hr p).2.2.symm.trans ((congrFun eq b).trans (hr q).2.2)))
  let L (i : Fin s) : LatinSquare n := {
    mat := fun x y => e (row (x, y) (c i))
    row_injective := fun x y z eq => congrArg Prod.snd (key (Ne.symm (Fin.succ_ne_zero _))
      ((hr (x, y)).2.1.trans (hr (x, z)).2.1.symm) (e.injective eq))
    col_injective := fun y x z eq => congrArg Prod.fst (key
      (fun eq => Fin.succ_ne_zero i (Fin.succ_injective _ eq).symm)
      ((hr (x, y)).2.2.trans (hr (z, y)).2.2.symm) (e.injective eq)) }
  have horth {i j : Fin s} (hij : i ≠ j) : IsOrthogonal (L i) (L j) := fun p q eq =>
    key (show c i ≠ c j from fun E => hij (Fin.succ_injective _ (Fin.succ_injective _ E)))
      (e.injective (Prod.mk.inj eq).1) (e.injective (Prod.mk.inj eq).2)
  have hinj : Function.Injective L := by
    intro i j E
    by_contra hij
    have hh := horth hij; rw [E] at hh
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp ((L j).row_injective o)) ((L j).mat z z)
    have h01 : (o, k) = (z, z) := hh (Prod.ext hk hk)
    simp [o, z] at h01
  refine le_csSup ⟨Fintype.card (LatinSquare n), fun k ⟨T, hT, _⟩ => hT ▸ card_le_univ T⟩
    ⟨univ.image L, by rw [card_image_of_injective _ hinj]; simp, ?_⟩
  rintro _ h1 _ h2 hne
  obtain ⟨i, _, rfl⟩ := mem_image.mp h1
  obtain ⟨j, _, rfl⟩ := mem_image.mp h2
  exact horth fun eq => hne (congrArg L eq)

end MOLS

section PrimeReciprocal

private lemma inv_mul_log_le_log_log_diff {n : ℕ} (hn : 4 ≤ n) :
    1 / ((n : ℝ) * Real.log (n : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
  have hn1 : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
  have hneq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlm_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have h1 : Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by linarith) (by linarith)] at h1
  have h2 : 1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
    have : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
      rw [← hneq]; field_simp; ring
    linarith
  have h3 : Real.log (Real.log ((n - 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ≤
      Real.log ((n - 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hlm_pos hln_pos)
  rw [Real.log_div hlm_pos.ne' hln_pos.ne'] at h3
  have h4 : 1 / ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 - Real.log ((n - 1 : ℕ) : ℝ) / Real.log (n : ℝ) := by
    have : (1 / (n : ℝ)) / Real.log (n : ℝ) ≤
        (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right h2 hln_pos.le
    rw [sub_div, div_self hln_pos.ne', div_div] at this
    exact this
  linarith

private lemma sum_inv_mul_log_Ioc_le {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases h : a = m + 1
    · subst h; simp
    · rw [show Ioc a (m + 1) = insert (m + 1) (Ioc a m) by ext; simp; omega,
        sum_insert (by simp)]
      have hstep := inv_mul_log_le_log_log_diff (n := m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      linarith [ih (by omega)]

private lemma abel_sum_Ioc (F f : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    ∑ n ∈ Ioc a b, (F n - F (n - 1)) * f n =
      F b * f b - F a * f (a + 1) + ∑ n ∈ Ioc a (b - 1), F n * (f n - f (n + 1)) := by
  induction b with
  | zero => omega
  | succ m ih =>
    rw [show Ioc a (m + 1) = insert (m + 1) (Ioc a m) by ext; simp; omega, sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    by_cases ham : a = m
    · subst ham; simp; ring
    · rw [ih (by omega), show Ioc a m = insert m (Ioc a (m - 1)) by ext; simp; omega,
        sum_insert (by simp only [mem_Ioc]; omega)]
      ring

private lemma sum_prime_inv_Ioc_le {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log 4 * (1 / Real.log (a : ℝ) + Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) := by
  have ha_pos : (0 : ℝ) < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hb_pos : (0 : ℝ) < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog4_pos : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases heq : a = b
  · subst heq; simp [div_self ha_pos.ne']; positivity
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  let F : ℕ → ℝ := fun n => Chebyshev.theta (n : ℝ) - Real.log 4 * (n : ℝ)
  have hF_nonpos : ∀ n : ℕ, F n ≤ 0 := fun n =>
    sub_nonpos.mpr (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
  have hF_diff : ∀ n, 1 ≤ n → F n - F (n - 1) = (if n.Prime then Real.log (n : ℝ) else 0) - Real.log 4 := by
    intro n hn
    have hθ : Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
        if n.Prime then Real.log (n : ℝ) else 0 := by
      simp only [Chebyshev.theta, Nat.floor_natCast, sum_filter]
      rw [show Ioc 0 n = insert n (Ioc 0 (n - 1)) by ext; simp; omega, sum_insert (by simp)]
      ring
    have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      linarith
    dsimp only [F]; nlinarith
  have hsum_eq : ∑ n ∈ Ioc a b, (F n - F (n - 1)) * f n =
      (∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log 4 * ∑ n ∈ Ioc a b, f n := by
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := by simp only [mem_Ioc] at hn; omega
    rw [hF_diff n (by omega), sub_mul]
    congr 1
    split_ifs with hp
    · have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      dsimp only [f]; field_simp
    · simp
  have hf_anti : ∀ n, 2 ≤ n → f (n + 1) ≤ f n := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact one_div_le_one_div_of_le (mul_pos hn_pos hlog_pos)
      (mul_le_mul (by exact_mod_cast Nat.le_succ n)
        (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)) hlog_pos.le (by positivity))
  have hf_nonneg : ∀ n, 2 ≤ n → 0 ≤ f n := fun n hn => by
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  have habel := abel_sum_Ioc F f (by omega : a < b)
  have hFb : F b * f b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hF_nonpos b) (hf_nonneg b (by omega))
  have hS : ∑ n ∈ Ioc a (b - 1), F n * (f n - f (n + 1)) ≤ 0 :=
    sum_nonpos fun n hn => mul_nonpos_of_nonpos_of_nonneg (hF_nonpos n)
      (sub_nonneg.mpr (hf_anti n (by simp only [mem_Ioc] at hn; omega)))
  have hFa : -F a * f (a + 1) ≤ Real.log 4 * (1 / Real.log (a : ℝ)) := by
    have hta : 0 ≤ Chebyshev.theta (a : ℝ) := Chebyshev.theta_nonneg _
    have ha_le : (a : ℝ) * f (a + 1) ≤ 1 / Real.log (a : ℝ) := by
      dsimp only [f]
      have hlog1 : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ a)
      have ha1 : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ a
      rw [mul_one_div, div_le_div_iff₀ (mul_pos (by positivity) (lt_of_lt_of_le ha_pos hlog1)) ha_pos]
      nlinarith
    have : -F a * f (a + 1) ≤ Real.log 4 * ((a : ℝ) * f (a + 1)) := by
      dsimp only [F]; nlinarith [hf_nonneg (a + 1) (by omega)]
    exact this.trans (mul_le_mul_of_nonneg_left ha_le hlog4_pos)
  have hsum_le := sum_inv_mul_log_Ioc_le (by omega : 3 ≤ a) hab
  rw [Real.log_div hb_pos.ne' ha_pos.ne']
  nlinarith

private lemma sum_two_div_prime_bucket_le_two {A B : ℕ} (hA : 100 ≤ A) (hAB : A ≤ B)
    (hB : B ≤ 2 * A + 1) :
    ∑ p ∈ (Ioc (2 ^ A) (2 ^ B)).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ≤ 2 := by
  have h2A4 : 4 ≤ 2 ^ A := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have hsum := sum_prime_inv_Ioc_le h2A4 (Nat.pow_le_pow_right (by omega) hAB)
  have hscale : ∑ p ∈ (Ioc (2 ^ A) (2 ^ B)).filter Nat.Prime, (2 : ℝ) / (p : ℝ) =
      2 * ∑ p ∈ (Ioc (2 ^ A) (2 ^ B)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.694 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlogA : Real.log ((2 ^ A : ℕ) : ℝ) = (A : ℝ) * Real.log 2 := by simp [Real.log_pow]
  have hlogB : Real.log ((2 ^ B : ℕ) : ℝ) = (B : ℝ) * Real.log 2 := by simp [Real.log_pow]
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hdiv : Real.log ((2 ^ B : ℕ) : ℝ) / Real.log ((2 ^ A : ℕ) : ℝ) = (B : ℝ) / (A : ℝ) := by
    rw [hlogA, hlogB]; field_simp [hlog2_pos.ne']
  have hlog_BA : Real.log ((B : ℝ) / (A : ℝ)) ≤ Real.log 2 + 1 / 200 := by
    have hBA : (B : ℝ) / (A : ℝ) ≤ 201 / 100 := by
      rw [div_le_div_iff₀ hA_pos (by norm_num : (0 : ℝ) < 100)]
      exact_mod_cast (by omega : B * 100 ≤ 201 * A)
    have h1 := Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < B)) hA_pos) hBA
    have h2 : Real.log (201 / 100 : ℝ) = Real.log 2 + Real.log (201 / 200 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 201 / 200)]
  have hinv : 1 / Real.log ((2 ^ A : ℕ) : ℝ) ≤ 1 / (100 * Real.log 2) := by
    rw [hlogA]; exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hlog2_pos.le)
  rw [hscale]
  calc 2 * ∑ p ∈ (Ioc (2 ^ A) (2 ^ B)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ 2 * (Real.log 4 * (1 / Real.log ((2 ^ A : ℕ) : ℝ) +
          Real.log (Real.log ((2 ^ B : ℕ) : ℝ) / Real.log ((2 ^ A : ℕ) : ℝ)))) := by gcongr
    _ = 4 * Real.log 2 * (1 / Real.log ((2 ^ A : ℕ) : ℝ) + Real.log ((B : ℝ) / (A : ℝ))) := by
        rw [hlog4, hdiv]; ring
    _ ≤ 4 * Real.log 2 * (1 / (100 * Real.log 2) + (Real.log 2 + 1 / 200)) := by gcongr
    _ = 4 / 100 + 4 * (Real.log 2) ^ 2 + 4 * Real.log 2 / 200 := by field_simp [hlog2_pos.ne']; ring
    _ ≤ 2 := by nlinarith

end PrimeReciprocal

section CombinatorialSieve

private def sieveSum {α : Type*} (F : Finset (Finset α)) (w : α → ℝ) : ℝ :=
  ∑ S ∈ F, (-1 : ℝ) ^ S.card * ∏ p ∈ S, w p

private lemma powerset_filter_le_succ {α : Type*} [DecidableEq α] (B : Finset α) (m : ℕ) :
    B.powerset.filter (·.card ≤ m + 1) =
      B.powerset.filter (·.card ≤ m) ∪ B.powersetCard (m + 1) := by
  ext S; simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
  exact ⟨fun ⟨h, c⟩ => if hc : S.card = m + 1 then Or.inr ⟨h, hc⟩ else Or.inl ⟨h, by omega⟩,
    fun h => h.elim (fun ⟨h, c⟩ => ⟨h, by omega⟩) (fun ⟨h, c⟩ => ⟨h, by omega⟩)⟩

private lemma powerset_filter_disj {α : Type*} [DecidableEq α] (B : Finset α) (m : ℕ) :
    Disjoint (B.powerset.filter (·.card ≤ m)) (B.powersetCard (m + 1)) := by
  rw [disjoint_left]; intro S h1 h2
  simp only [mem_filter, mem_powersetCard] at h1 h2; omega

private lemma bonferroni_prod {α : Type*} [DecidableEq α] (B : Finset α) (ν : α → ℝ)
    (hν : ∀ p ∈ B, 0 ≤ ν p ∧ ν p ≤ 1) (M : ℕ) :
    0 ≤ (-1 : ℝ) ^ M * (sieveSum (B.powerset.filter (·.card ≤ M)) ν - ∏ p ∈ B, (1 - ν p)) := by
  induction B using Finset.induction_on with
  | empty =>
    have h0 : (∅ : Finset α).powerset.filter (·.card ≤ M) = {∅} := by
      ext T; simp only [mem_filter, mem_powerset, subset_empty, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩
    rw [h0]; simp [sieveSum]
  | @insert x s hx ih =>
    have hνx := hν x (mem_insert_self x s)
    have hνs : ∀ p ∈ s, 0 ≤ ν p ∧ ν p ≤ 1 := fun p hp => hν p (mem_insert_of_mem hp)
    have hih := ih hνs
    have hstep : sieveSum ((insert x s).powerset.filter (·.card ≤ M)) ν =
        (1 - ν x) * sieveSum (s.powerset.filter (·.card ≤ M)) ν +
        ν x * ((-1 : ℝ) ^ M * ∑ S ∈ s.powersetCard M, ∏ p ∈ S, ν p) := by
      cases M with
      | zero =>
        have h1 : ∀ t : Finset α, t.powerset.filter (·.card ≤ 0) = {∅} := fun t => by
          ext T; simp only [mem_filter, mem_powerset, mem_singleton, Nat.le_zero, card_eq_zero]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset t, h⟩⟩
        rw [h1 (insert x s), h1 s]; simp [sieveSum]
      | succ k =>
        have hunion : (insert x s).powerset.filter (·.card ≤ k + 1) =
            s.powerset.filter (·.card ≤ k + 1) ∪ (s.powerset.filter (·.card ≤ k)).image (insert x) := by
          ext T
          simp only [mem_filter, mem_powerset, mem_union, mem_image]
          constructor
          · rintro ⟨hT, hc⟩
            by_cases hxT : x ∈ T
            · right; refine ⟨T.erase x, ⟨?_, ?_⟩, insert_erase hxT⟩
              · intro y hy; exact (mem_insert.mp (hT (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy)
              · rw [card_erase_of_mem hxT]; omega
            · left; exact ⟨fun y hy => (mem_insert.mp (hT hy)).resolve_left (fun h => hxT (h ▸ hy)), hc⟩
          · rintro (⟨hT, hc⟩ | ⟨T', ⟨hT', hc'⟩, rfl⟩)
            · exact ⟨hT.trans (subset_insert x s), hc⟩
            · have hxT' : x ∉ T' := fun h => hx (hT' h)
              exact ⟨insert_subset_insert x hT', by rw [card_insert_of_notMem hxT']; omega⟩
        have hdisj : Disjoint (s.powerset.filter (·.card ≤ k + 1))
            ((s.powerset.filter (·.card ≤ k)).image (insert x)) := by
          rw [disjoint_left]; intro T h1 h2
          obtain ⟨T', _, rfl⟩ := mem_image.mp h2
          exact hx ((mem_powerset.mp (mem_filter.mp h1).1) (mem_insert_self x T'))
        have himg : sieveSum ((s.powerset.filter (·.card ≤ k)).image (insert x)) ν =
            -ν x * sieveSum (s.powerset.filter (·.card ≤ k)) ν := by
          unfold sieveSum
          rw [sum_image, mul_sum]
          · refine sum_congr rfl fun T hT => ?_
            have hxT : x ∉ T := fun h => hx ((mem_powerset.mp (mem_filter.mp hT).1) h)
            rw [card_insert_of_notMem hxT, prod_insert hxT, pow_succ]; ring
          · intro T1 h1 T2 h2 heq
            have hx1 : x ∉ T1 := fun h => hx ((mem_powerset.mp (mem_filter.mp h1).1) h)
            have hx2 : x ∉ T2 := fun h => hx ((mem_powerset.mp (mem_filter.mp h2).1) h)
            rw [← erase_insert hx1, heq, erase_insert hx2]
        have hdiff : sieveSum (s.powerset.filter (·.card ≤ k + 1)) ν -
            sieveSum (s.powerset.filter (·.card ≤ k)) ν =
            (-1 : ℝ) ^ (k + 1) * ∑ S ∈ s.powersetCard (k + 1), ∏ p ∈ S, ν p := by
          unfold sieveSum
          rw [powerset_filter_le_succ s k, sum_union (powerset_filter_disj s k),
            add_sub_cancel_left, mul_sum]
          exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
        have hadd : sieveSum ((insert x s).powerset.filter (·.card ≤ k + 1)) ν =
            sieveSum (s.powerset.filter (·.card ≤ k + 1)) ν +
            sieveSum ((s.powerset.filter (·.card ≤ k)).image (insert x)) ν := by
          unfold sieveSum; rw [hunion, sum_union hdisj]
        linear_combination hadd + himg + ν x * hdiff
    have hsq : (-1 : ℝ) ^ M * (-1 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
    rw [hstep, prod_insert hx]
    have hrew : (-1 : ℝ) ^ M * ((1 - ν x) * sieveSum (s.powerset.filter (·.card ≤ M)) ν +
        ν x * ((-1 : ℝ) ^ M * ∑ S ∈ s.powersetCard M, ∏ p ∈ S, ν p) -
        (1 - ν x) * ∏ p ∈ s, (1 - ν p)) =
        (1 - ν x) * ((-1 : ℝ) ^ M * (sieveSum (s.powerset.filter (·.card ≤ M)) ν - ∏ p ∈ s, (1 - ν p))) +
        ν x * ∑ S ∈ s.powersetCard M, ∏ p ∈ S, ν p := by
      linear_combination (ν x * ∑ S ∈ s.powersetCard M, ∏ p ∈ S, ν p) * hsq
    rw [hrew]
    refine add_nonneg (mul_nonneg (by linarith) hih) (mul_nonneg hνx.1 ?_)
    exact sum_nonneg fun S hS => prod_nonneg fun p hp => (hνs p ((mem_powersetCard.mp hS).1 hp)).1

private lemma sum_powersetCard_prod_le {α : Type*} [DecidableEq α] (B : Finset α)
    (ν : α → ℝ) (hν : ∀ p ∈ B, 0 ≤ ν p) (m : ℕ) :
    ∑ S ∈ B.powersetCard m, (∏ p ∈ S, ν p) ≤ (∑ p ∈ B, ν p) ^ m / (m.factorial : ℝ) := by
  have hmain : ∀ m : ℕ, (m.factorial : ℝ) * ∑ S ∈ B.powersetCard m, (∏ p ∈ S, ν p) ≤
      (∑ p ∈ B, ν p) ^ m := by
    induction B using Finset.induction_on with
    | empty => intro m; cases m with
        | zero => simp
        | succ n => rw [show (∅ : Finset α).powersetCard (n + 1) = ∅ by ext T; simp; rintro rfl; simp]; simp
    | @insert x s hx ih =>
      intro m
      have hνx : 0 ≤ ν x := hν x (mem_insert_self x s)
      have hνs : ∀ p ∈ s, 0 ≤ ν p := fun p hp => hν p (mem_insert_of_mem hp)
      cases m with
      | zero => simp
      | succ k =>
        rw [powersetCard_succ_insert hx, sum_union, sum_image]
        · have h1 : ∑ S ∈ s.powersetCard k, ∏ p ∈ insert x S, ν p =
              ν x * ∑ S ∈ s.powersetCard k, ∏ p ∈ S, ν p := by
            rw [mul_sum]
            exact sum_congr rfl fun S hS => prod_insert (fun h => hx ((mem_powersetCard.mp hS).1 h))
          rw [h1, sum_insert hx, Nat.factorial_succ, Nat.cast_mul, mul_add]
          have ih1 := ih hνs (k + 1)
          have ih2 := ih hνs k
          have hbin : ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
              a ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * b * a ^ n ≤ (b + a) ^ (n + 1) := by
            intro n a b ha hb
            induction n with
            | zero => simp; linarith
            | succ j ihj =>
              have h1 := mul_le_mul_of_nonneg_left ihj (add_nonneg hb ha)
              have h2 : 0 ≤ ((j + 1 : ℕ) : ℝ) * b ^ 2 * a ^ j := by positivity
              have h3 : (b + a) * (a ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * b * a ^ j) =
                  a ^ (j + 2) + ((j + 2 : ℕ) : ℝ) * b * a ^ (j + 1) +
                  ((j + 1 : ℕ) : ℝ) * b ^ 2 * a ^ j := by push_cast; ring
              rw [pow_succ' (b + a)]
              linarith
          have hs0 : 0 ≤ ∑ p ∈ s, ν p := sum_nonneg hνs
          have hstep : ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * (ν x * ∑ S ∈ s.powersetCard k, ∏ p ∈ S, ν p) ≤
              ((k + 1 : ℕ) : ℝ) * ν x * (∑ p ∈ s, ν p) ^ k := by
            have := mul_le_mul_of_nonneg_left ih2 (mul_nonneg (Nat.cast_nonneg (k + 1)) hνx)
            linarith
          have hfac : ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) = ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfac] at hstep ⊢
          linarith [hbin k (∑ p ∈ s, ν p) (ν x) hs0 hνx]
        · intro T1 h1 T2 h2 heq
          have hx1 : x ∉ T1 := fun h => hx ((mem_powersetCard.mp h1).1 h)
          have hx2 : x ∉ T2 := fun h => hx ((mem_powersetCard.mp h2).1 h)
          rw [← erase_insert hx1, heq, erase_insert hx2]
        · rw [disjoint_left]; intro T h1 h2
          obtain ⟨T', _, rfl⟩ := mem_image.mp h2
          exact hx ((mem_powersetCard.mp h1).1 (mem_insert_self x T'))
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ)), mul_comm]
  exact hmain m

private lemma prod_ge_telescoping {ι : Type*} [DecidableEq ι] (s : Finset ι) (a L U : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hL : ∀ i ∈ s, L i ≤ a i) (hU : ∀ i ∈ s, a i ≤ U i) :
    (∏ i ∈ s, U i) - ∑ i ∈ s, (U i - L i) * (∏ j ∈ s.erase i, U j) ≤ ∏ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have ha_s : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
    have hU_s : ∀ i ∈ s, a i ≤ U i := fun i hi => hU i (mem_insert_of_mem hi)
    have hax := ha x (mem_insert_self x s)
    have hLx := hL x (mem_insert_self x s)
    have hUx := hU x (mem_insert_self x s)
    have hsum_ins : ∑ i ∈ insert x s, (U i - L i) * (∏ j ∈ (insert x s).erase i, U j) =
        (U x - L x) * (∏ j ∈ s, U j) + U x * ∑ i ∈ s, (U i - L i) * (∏ j ∈ s.erase i, U j) := by
      rw [sum_insert hx, erase_insert hx, mul_sum]
      congr 1; refine sum_congr rfl fun i hi => ?_
      have hix : i ≠ x := fun h => hx (h ▸ hi)
      rw [erase_insert_of_ne hix.symm, prod_insert (fun h => hx (mem_of_mem_erase h))]
      ring
    rw [prod_insert hx, prod_insert hx, hsum_ins]
    have h1 := mul_le_mul (by linarith : U x - a x ≤ U x - L x) (prod_le_prod ha_s hU_s)
      (prod_nonneg ha_s) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left
      (ih ha_s (fun i hi => hL i (mem_insert_of_mem hi)) hU_s) (hax.trans hUx)
    linarith

private lemma one_sub_ge_exp_neg_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 ≤ Real.exp (2 * t) * (1 - t) := by
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * t)) (by linarith : 0 ≤ 1 - t)
    nlinarith
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

end CombinatorialSieve


section Sieve29

private lemma count_mod_Ico_approx (Y0 L D r : ℕ) (hD : 0 < D) (hr : r < D) :
    |(((Ico Y0 (Y0 + L)).filter (fun y => y % D = r)).card : ℝ) - (L : ℝ) / (D : ℝ)| ≤ 1 := by
  let a := Y0 + (D - 1 - r)
  let lo := a / D
  let hi := (a + L) / D
  have hcard : ((Ico Y0 (Y0 + L)).filter (fun y => y % D = r)).card = (Ico lo hi).card := by
    refine card_bij (fun y _ => y / D) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_Ico] at hy ⊢
      have hdiv : D * (y / D) + r = y := by have := Nat.div_add_mod y D; rw [hy.2] at this; exact this
      have h1 : a ≤ D * (y / D) + (D - 1) := by dsimp only [a]; omega
      have h2 : D * (y / D) + D ≤ a + L := by dsimp only [a]; omega
      refine ⟨(Nat.div_le_iff_le_mul_add_pred hD).mpr (by linarith), ?_⟩
      have : y / D + 1 ≤ (a + L) / D := (Nat.le_div_iff_mul_le hD).mpr (by linarith)
      omega
    · intro y1 h1 y2 h2 heq
      simp only [mem_filter] at h1 h2
      have e1 := Nat.div_add_mod y1 D; have e2 := Nat.div_add_mod y2 D
      rw [h1.2] at e1; rw [h2.2, ← heq] at e2; omega
    · intro k hk
      simp only [mem_Ico] at hk
      have h1 : a ≤ D * k + (D - 1) := by
        have := Nat.div_add_mod a D; have := Nat.mod_lt a hD
        have := Nat.mul_le_mul_left D hk.1; dsimp only [lo] at this; omega
      have h2 : D * (k + 1) ≤ a + L := by
        have := (Nat.le_div_iff_mul_le hD).mp hk.2; linarith
      refine ⟨D * k + r, ?_, ?_⟩
      · simp only [mem_filter, mem_Ico]
        have hDk : D * (k + 1) = D * k + D := by ring
        refine ⟨⟨?_, ?_⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩ <;> [dsimp only [a] at h1; dsimp only [a] at h2] <;> omega
      · rw [Nat.mul_add_div hD, Nat.div_eq_of_lt hr, add_zero]
  rw [hcard, Nat.card_Ico]
  have hle : lo ≤ hi := Nat.div_le_div_right (Nat.le_add_right a L)
  have h1 : D * lo ≤ a := Nat.mul_div_le a D
  have h2 : a < D * (lo + 1) := by
    have := Nat.div_add_mod a D; have := Nat.mod_lt a hD; dsimp only [lo]; rw [mul_add, mul_one]; omega
  have h3 : D * hi ≤ a + L := Nat.mul_div_le (a + L) D
  have h4 : a + L < D * (hi + 1) := by
    have := Nat.div_add_mod (a + L) D; have := Nat.mod_lt (a + L) hD; dsimp only [hi]; rw [mul_add, mul_one]; omega
  have hD0 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hlo1 : (D : ℝ) * (lo : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have hlo2 : (a : ℝ) < (D : ℝ) * ((lo : ℝ) + 1) := by exact_mod_cast h2
  have hhi1 : (D : ℝ) * (hi : ℝ) ≤ (a : ℝ) + (L : ℝ) := by exact_mod_cast h3
  have hhi2 : (a : ℝ) + (L : ℝ) < (D : ℝ) * ((hi : ℝ) + 1) := by exact_mod_cast h4
  have hL1 : (L : ℝ) / (D : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 :=
    (div_le_iff₀ hD0).mpr (by linarith)
  have hL2 : (hi : ℝ) - (lo : ℝ) - 1 ≤ (L : ℝ) / (D : ℝ) :=
    (le_div_iff₀ hD0).mpr (by linarith)
  rw [Nat.cast_sub hle, abs_le]
  constructor <;> linarith

private lemma crt_bad_residues_card (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (bad : ℕ → Finset ℕ) (hbad : ∀ p ∈ S, bad p ⊆ range p) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, r % p ∈ bad p)).card =
      ∏ p ∈ S, (bad p).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hps := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hbad_p := hbad p (mem_insert_self p s)
    have hbad_s : ∀ q ∈ s, bad q ⊆ range q := fun q hq => hbad q (mem_insert_of_mem hq)
    set M := ∏ q ∈ s, q
    have hM_pos : 0 < M := prod_pos fun q hq => (hs q hq).pos
    have hcop : Nat.Coprime p M := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hps (hs q hq)).mpr fun h => hp (h ▸ hq)
    rw [prod_insert hp, prod_insert hp, ← ih hs hbad_s, ← card_product]
    refine card_bij (fun r _ => (r % p, r % M)) ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_range, mem_product] at hr ⊢
      refine ⟨hr.2 p (mem_insert_self p s), Nat.mod_lt r hM_pos, fun q hq => ?_⟩
      have hqM : q ∣ M := dvd_prod_of_mem (fun x => x) hq
      rw [Nat.mod_mod_of_dvd r hqM]
      exact hr.2 q (mem_insert_of_mem hq)
    · intro r1 h1 r2 h2 heq
      simp only [mem_filter, mem_range] at h1 h2
      have hmul := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp (Prod.mk.inj heq)
      rwa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hmul
    · rintro ⟨a, b⟩ hab
      simp only [mem_product, mem_filter, mem_range] at hab
      let r := Nat.chineseRemainder hcop a b
      have hrmp : r.val % p = a := by
        have := r.property.1; rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (hbad_p hab.1))] at this
      have hrmM : r.val % M = b := by
        have := r.property.2; rwa [Nat.ModEq, Nat.mod_eq_of_lt hab.2.1] at this
      refine ⟨r.val, ?_, Prod.ext hrmp hrmM⟩
      simp only [mem_filter, mem_range]
      refine ⟨Nat.chineseRemainder_lt_mul hcop a b hps.ne_zero hM_pos.ne', fun q hq => ?_⟩
      rcases mem_insert.mp hq with rfl | hqs
      · rw [hrmp]; exact hab.1
      · have hqM : q ∣ M := dvd_prod_of_mem (fun x => x) hqs
        rw [← Nat.mod_mod_of_dvd r.val hqM, hrmM]
        exact hab.2.2 q hqs

private lemma crt_avoid_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (bad : ℕ → Finset ℕ) (hbad : ∀ p ∈ P, (bad p).card < p) :
    ∃ x0 < ∏ p ∈ P, p, ∀ p ∈ P, x0 % p ∉ bad p := by
  let good : ℕ → Finset ℕ := fun p => range p \ bad p
  have hpos : 0 < ((range (∏ p ∈ P, p)).filter (fun r => ∀ p ∈ P, r % p ∈ good p)).card := by
    rw [crt_bad_residues_card P hP good (fun _ _ => sdiff_subset)]
    refine prod_pos fun p hp => ?_
    have h1 : (range p).card ≤ (good p).card + (bad p).card := card_le_card_sdiff_add_card
    have := hbad p hp; rw [card_range] at h1; omega
  obtain ⟨x0, hx0⟩ := card_pos.mp hpos
  simp only [mem_filter, mem_range] at hx0
  exact ⟨x0, hx0.1, fun p hp => (mem_sdiff.mp (hx0.2 p hp)).2⟩

private lemma crt_count_bad_subset (Y0 L' : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (bad : ℕ → Finset ℕ) (hbad : ∀ p ∈ S, bad p ⊆ range p) :
    |(((Ico Y0 (Y0 + L')).filter (fun y => ∀ p ∈ S, y % p ∈ bad p)).card : ℝ) -
        (L' : ℝ) * ∏ p ∈ S, ((bad p).card : ℝ) / (p : ℝ)| ≤
      ∏ p ∈ S, ((bad p).card : ℝ) := by
  set D := ∏ p ∈ S, p
  have hD_pos : 0 < D := prod_pos fun p hp => (hS p hp).pos
  set R := (range D).filter (fun r => ∀ p ∈ S, r % p ∈ bad p)
  have hR_card : R.card = ∏ p ∈ S, (bad p).card := crt_bad_residues_card S hS bad hbad
  have hpart : ((Ico Y0 (Y0 + L')).filter (fun y => ∀ p ∈ S, y % p ∈ bad p)).card =
      ∑ r ∈ R, ((Ico Y0 (Y0 + L')).filter (fun y => y % D = r)).card := by
    have hbi : (Ico Y0 (Y0 + L')).filter (fun y => ∀ p ∈ S, y % p ∈ bad p) =
        R.biUnion (fun r => (Ico Y0 (Y0 + L')).filter (fun y => y % D = r)) := by
      ext y; simp only [mem_filter, mem_biUnion, R, mem_range]
      constructor
      · rintro ⟨hy, hall⟩
        refine ⟨y % D, ⟨Nat.mod_lt y hD_pos, fun p hp => ?_⟩, hy, rfl⟩
        have hpD : p ∣ D := dvd_prod_of_mem (fun x => x) hp
        rw [Nat.mod_mod_of_dvd y hpD]; exact hall p hp
      · rintro ⟨r, ⟨_, hr⟩, hy, rfl⟩
        refine ⟨hy, fun p hp => ?_⟩
        have hpD : p ∣ D := dvd_prod_of_mem (fun x => x) hp
        rw [← Nat.mod_mod_of_dvd y hpD]; exact hr p hp
    rw [hbi, card_biUnion]
    intro r1 _ r2 _ hne
    show Disjoint _ _
    rw [disjoint_left]; intro y h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hmain : (L' : ℝ) * ∏ p ∈ S, ((bad p).card : ℝ) / (p : ℝ) = ∑ _r ∈ R, (L' : ℝ) / (D : ℝ) := by
    rw [sum_const, nsmul_eq_mul, hR_card, prod_div_distrib]
    simp only [D, Nat.cast_prod]; ring
  rw [hpart, Nat.cast_sum, hmain, ← sum_sub_distrib]
  calc |∑ r ∈ R, ((((Ico Y0 (Y0 + L')).filter (fun y => y % D = r)).card : ℝ) - (L' : ℝ) / (D : ℝ))|
      ≤ ∑ r ∈ R, |(((Ico Y0 (Y0 + L')).filter (fun y => y % D = r)).card : ℝ) - (L' : ℝ) / (D : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := sum_le_sum fun r hr =>
        count_mod_Ico_approx Y0 L' D r hD_pos (mem_range.mp (mem_filter.mp hr).1)
    _ = ∏ p ∈ S, ((bad p).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hR_card, Nat.cast_prod]

private lemma bad_residues_linear (p : ℕ) (hp : p.Prime) (x0 Q0 : ℕ) (a b : ℤ)
    (hQ : ¬ p ∣ Q0) (ha : ¬ ((p : ℤ) ∣ a)) :
    ∃ B : Finset ℕ, B ⊆ range p ∧ B.card ≤ 2 ∧
      ∀ y : ℕ, (y % p ∈ B ↔
        ((p : ℤ) ∣ ((x0 + Q0 * y : ℕ) : ℤ) ∨ (p : ℤ) ∣ a * ((x0 + Q0 * y : ℕ) : ℤ) + b)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hQ0 : (Q0 : ZMod p) ≠ 0 := fun h => hQ ((ZMod.natCast_eq_zero_iff Q0 p).mp h)
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have haQ0 : (a : ZMod p) * (Q0 : ZMod p) ≠ 0 := mul_ne_zero ha0 hQ0
  let r1 : ZMod p := -(x0 : ZMod p) / (Q0 : ZMod p)
  let r2 : ZMod p := -((a : ZMod p) * (x0 : ZMod p) + (b : ZMod p)) / ((a : ZMod p) * (Q0 : ZMod p))
  refine ⟨{r1.val, r2.val}, ?_, card_le_two, fun y => ?_⟩
  · intro r hr; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact mem_range.mpr (ZMod.val_lt _)
  · have hmod : y % p = (y : ZMod p).val := by rw [ZMod.val_natCast]
    have hmem : y % p ∈ ({r1.val, r2.val} : Finset ℕ) ↔ (y : ZMod p) = r1 ∨ (y : ZMod p) = r2 := by
      simp only [mem_insert, mem_singleton, hmod, (ZMod.val_injective p).eq_iff]
    rw [hmem, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    constructor <;> rintro (h | h)
    · left; rw [h]; dsimp only [r1]; field_simp; ring
    · right; rw [h]; dsimp only [r2]; field_simp; ring
    · left; dsimp only [r1]; field_simp; linear_combination h
    · right; dsimp only [r2]; field_simp; linear_combination h

private lemma sum_weighted_powerset_le (B : Finset ℕ) (m M : ℕ) (hM : 2 ≤ M)
    (hB : B.card ≤ 2 ^ (M - 1)) :
    ∑ S ∈ B.powerset.filter (·.card ≤ m), (2 : ℝ) ^ S.card ≤ 2 * ((2 : ℝ) ^ M) ^ m := by
  have h2B : (2 : ℝ) * (B.card : ℝ) ≤ (2 : ℝ) ^ M := by
    have : 2 * 2 ^ (M - 1) = 2 ^ M := by cases M with | zero => omega | succ k => simp [pow_succ']
    exact_mod_cast (by omega : 2 * B.card ≤ 2 ^ M)
  have hpart : ∑ S ∈ B.powerset.filter (·.card ≤ m), (2 : ℝ) ^ S.card ≤
      ∑ j ∈ range (m + 1), ((2 : ℝ) ^ M) ^ j := by
    induction m with
    | zero =>
      have h0 : B.powerset.filter (·.card ≤ 0) = {∅} := by
        ext S; simp only [mem_filter, mem_powerset, mem_singleton, Nat.le_zero, card_eq_zero]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset B, h⟩⟩
      rw [h0]; simp
    | succ k ih =>
      rw [powerset_filter_le_succ, sum_union (powerset_filter_disj B k), sum_range_succ]
      refine add_le_add ih ?_
      have hpc := sum_powersetCard_prod_le B (fun _ => (2 : ℝ)) (fun _ _ => by norm_num) (k + 1)
      have h1 : ∑ S ∈ B.powersetCard (k + 1), (2 : ℝ) ^ S.card =
          ∑ S ∈ B.powersetCard (k + 1), ∏ _p ∈ S, (2 : ℝ) :=
        sum_congr rfl fun S _ => by simp
      have h2 : ∑ _p ∈ B, (2 : ℝ) = 2 * (B.card : ℝ) := by simp [mul_comm]
      have hfac1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      rw [h1]
      calc ∑ S ∈ B.powersetCard (k + 1), ∏ _p ∈ S, (2 : ℝ)
          ≤ (2 * (B.card : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) := h2 ▸ hpc
        _ ≤ (2 * (B.card : ℝ)) ^ (k + 1) := div_le_self (by positivity) hfac1
        _ ≤ ((2 : ℝ) ^ M) ^ (k + 1) := by gcongr
  have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ M :=
    le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hgeom : ∀ n : ℕ, ∑ j ∈ range (n + 1), ((2 : ℝ) ^ M) ^ j ≤ 2 * ((2 : ℝ) ^ M) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ' ((2 : ℝ) ^ M)]
      have : 2 * ((2 : ℝ) ^ M) ^ k ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ M) ^ k :=
        mul_le_mul_of_nonneg_right hR2 (by positivity)
      linarith
  exact hpart.trans (hgeom m)

private lemma sum_linear_geom_le (K : ℕ) :
    ∑ k ∈ range K, (2 * (5 + k) : ℝ) / (2 : ℝ) ^ k ≤ 24 := by
  have heq : ∑ k ∈ range K, (2 * (5 + k) : ℝ) / (2 : ℝ) ^ k =
      24 - (24 + 4 * (K : ℝ)) / (2 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, pow_succ]; push_cast; field_simp; ring
  rw [heq]
  have : (0 : ℝ) ≤ (24 + 4 * (K : ℝ)) / (2 : ℝ) ^ K := by positivity
  linarith

private lemma tail_ratio_sum_le_half (K : ℕ) :
    ∑ k ∈ range K, Real.exp 4 * ((2 : ℝ) ^ (2 * (5 + k)) / ((2 * (5 + k)).factorial : ℝ)) ≤
      1 / 2 := by
  have hterm : ∀ k : ℕ, (2 : ℝ) ^ (2 * (5 + k)) / ((2 * (5 + k)).factorial : ℝ) ≤
      (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) := by
    intro k; induction k with
    | zero => simp
    | succ j ih =>
      have hpow : (2 : ℝ) ^ (2 * (5 + (j + 1))) = 4 * (2 : ℝ) ^ (2 * (5 + j)) := by
        rw [show 2 * (5 + (j + 1)) = 2 * (5 + j) + 2 by omega, pow_add]; norm_num; ring
      have hfac : ((2 * (5 + (j + 1))).factorial : ℝ) =
          ((2 * (5 + j) + 2 : ℕ) : ℝ) * ((2 * (5 + j) + 1 : ℕ) : ℝ) * ((2 * (5 + j)).factorial : ℝ) := by
        rw [show 2 * (5 + (j + 1)) = (2 * (5 + j) + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hden : (8 : ℝ) ≤ ((2 * (5 + j) + 2 : ℕ) : ℝ) * ((2 * (5 + j) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : 8 ≤ (2 * (5 + j) + 2) * (2 * (5 + j) + 1))
      have hrat : 4 / (((2 * (5 + j) + 2 : ℕ) : ℝ) * ((2 * (5 + j) + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [hpow, hfac]
      calc 4 * (2 : ℝ) ^ (2 * (5 + j)) / ((((2 * (5 + j) + 2 : ℕ) : ℝ) * ((2 * (5 + j) + 1 : ℕ) : ℝ)) *
            ((2 * (5 + j)).factorial : ℝ))
          = (4 / (((2 * (5 + j) + 2 : ℕ) : ℝ) * ((2 * (5 + j) + 1 : ℕ) : ℝ))) *
            ((2 : ℝ) ^ (2 * (5 + j)) / ((2 * (5 + j)).factorial : ℝ)) := by ring
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ j * ((2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ))) := by gcongr
        _ = (1 / 2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) := by rw [pow_succ']; ring
  have hexp4 : Real.exp 4 ≤ 81 := by
    have h1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    calc Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ (4 : ℕ) := by gcongr
      _ = 81 := by norm_num
  have hgeom : ∑ k ∈ range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    have h2 : ∑ k ∈ range K, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ K := by
      induction K with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
    rw [h2]; have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ K := by positivity
    linarith
  calc ∑ k ∈ range K, Real.exp 4 * ((2 : ℝ) ^ (2 * (5 + k)) / ((2 * (5 + k)).factorial : ℝ))
      ≤ ∑ k ∈ range K, 81 * ((1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ))) :=
        sum_le_sum fun k _ => mul_le_mul hexp4 (hterm k) (by positivity) (by norm_num)
    _ = 81 * ((2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) * ∑ k ∈ range K, (1 / 2 : ℝ) ^ k := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
    _ ≤ 81 * ((2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) * 2 := by gcongr
    _ ≤ 1 / 2 := by norm_num [Nat.factorial]

private lemma odd_primes_card_le (M : ℕ) (hM : 1 ≤ M) :
    ((Ioc 2 (2 ^ M)).filter Nat.Prime).card ≤ 2 ^ (M - 1) := by
  have hpow : 2 * 2 ^ (M - 1) = 2 ^ M := by cases M with | zero => omega | succ k => simp [pow_succ']
  have hsub : (Ioc 2 (2 ^ M)).filter Nat.Prime ⊆ (range (2 ^ (M - 1))).image (fun k => 2 * k + 1) := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have hodd : p % 2 = 1 := hp.2.eq_two_or_odd.resolve_left (by omega)
    exact mem_image.mpr ⟨p / 2, mem_range.mpr (by omega), by omega⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

private lemma two_mul_pow7_le_two_pow {n : ℕ} (hn : 200 ≤ n) : (2 * n) ^ 7 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 7 ≤ 2 * k ^ 7 := by
      have h1 : (k + 1) ^ 7 = k ^ 7 + 7 * k ^ 6 + 21 * k ^ 5 + 35 * k ^ 4 +
          35 * k ^ 3 + 21 * k ^ 2 + 7 * k + 1 := by ring
      have h6 : 127 * k ^ 6 ≤ k ^ 7 := by
        have : 127 * k ^ 6 ≤ k * k ^ 6 := Nat.mul_le_mul_right _ (by omega)
        simpa [pow_succ'] using this
      have hk1 : 1 ≤ k := by omega
      have h5 : k ^ 5 ≤ k ^ 6 := Nat.pow_le_pow_right hk1 (by omega)
      have h4 : k ^ 4 ≤ k ^ 6 := Nat.pow_le_pow_right hk1 (by omega)
      have h3 : k ^ 3 ≤ k ^ 6 := Nat.pow_le_pow_right hk1 (by omega)
      have h2 : k ^ 2 ≤ k ^ 6 := Nat.pow_le_pow_right hk1 (by omega)
      have h1' : k ≤ k ^ 6 := by simpa using Nat.pow_le_pow_right hk1 (show 1 ≤ 6 by omega)
      have h0 : 1 ≤ k ^ 6 := Nat.one_le_pow 6 k hk1
      omega
    have h2eq : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      rw [Nat.add_sub_cancel]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    calc (2 * (k + 1)) ^ 7 = 2 ^ 7 * (k + 1) ^ 7 := by rw [mul_pow]
      _ ≤ 2 ^ 7 * (2 * k ^ 7) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (2 * k) ^ 7 := by rw [mul_pow]; ring
      _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 - 1) := h2eq.symm

private lemma sieve_29_aux (Mbase : ℕ) (hMbase : 200 ≤ Mbase) :
    ∃ C : ℝ, 3 ≤ C ∧ ∀ (z : ℝ) (X L : ℕ) (a b : ℤ),
      C ≤ z → C * z ^ (29 : ℕ) ≤ (L : ℝ) →
      (∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z → ¬ ((p : ℤ) ∣ a)) →
      ∃ x ∈ Ico X (X + L),
        ¬ 2 ∣ x ∧
        ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z →
          ¬ ((p : ℤ) ∣ (x : ℤ)) ∧ ¬ ((p : ℤ) ∣ a * (x : ℤ) + b) := by
  have h4_le_base : 4 ≤ 2 ^ Mbase :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have hbase_le_succ : 2 ^ Mbase ≤ 2 ^ (Mbase + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  let P0 : Finset ℕ := (range (2 ^ Mbase + 1)).filter Nat.Prime
  let Q0 : ℕ := ∏ p ∈ P0, p
  have hP0_prime : ∀ p ∈ P0, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hQ0_pos : 0 < Q0 := prod_pos fun p hp => (hP0_prime p hp).pos
  have hQ0_posR : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
  have h2_mem_P0 : 2 ∈ P0 := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩
  let C : ℝ := max ((2 ^ (Mbase + 1) : ℕ) : ℝ) ((2 ^ 30 : ℝ) * (Q0 : ℝ))
  have hC_ge_base1 : ((2 ^ (Mbase + 1) : ℕ) : ℝ) ≤ C := le_max_left _ _
  have hC_ge_Q0 : (2 ^ 30 : ℝ) * (Q0 : ℝ) ≤ C := le_max_right _ _
  have hC3 : 3 ≤ C := le_trans (by exact_mod_cast (by omega : 3 ≤ 2 ^ (Mbase + 1))) hC_ge_base1
  refine ⟨C, hC3, fun z X L a b hzC hLC ha_nodvd => ?_⟩
  have hz_pos : 0 < z := by linarith
  have hz_floor_ge : 2 ^ (Mbase + 1) ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hC_ge_base1.trans hzC)
  let bad0 : ℕ → Finset ℕ := fun p =>
    if p = 2 then {0}
    else (range p).filter (fun r : ℕ => (p : ℤ) ∣ (r : ℤ) ∨ (p : ℤ) ∣ a * (r : ℤ) + b)
  have hbad0_lt : ∀ p ∈ P0, (bad0 p).card < p := by
    intro p hp
    have hpp := hP0_prime p hp
    dsimp only [bad0]; split_ifs with hp2
    · subst hp2; simp
    · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have hple : p ≤ 2 ^ Mbase := by have := mem_range.mp (mem_filter.mp hp).1; omega
      have hpz : (p : ℝ) ≤ z := (by exact_mod_cast hple.trans (Nat.pow_le_pow_right (by omega) (by omega)) :
        (p : ℝ) ≤ ((2 ^ (Mbase + 1) : ℕ) : ℝ)).trans (hC_ge_base1.trans hzC)
      obtain ⟨B, _, hB2, hBiff⟩ := bad_residues_linear p hpp 0 1 a b
        (fun h => hpp.ne_one (Nat.dvd_one.mp h)) (ha_nodvd p hpp hp3 hpz)
      have hsub : (range p).filter (fun r : ℕ => (p : ℤ) ∣ (r : ℤ) ∨ (p : ℤ) ∣ a * (r : ℤ) + b) ⊆ B := by
        intro r hr; simp only [mem_filter, mem_range] at hr
        rw [← Nat.mod_eq_of_lt hr.1, hBiff r]; simpa using hr.2
      exact lt_of_le_of_lt ((card_le_card hsub).trans hB2) (by omega)
  obtain ⟨x0, _, hx0_good⟩ := crt_avoid_primes P0 hP0_prime bad0 hbad0_lt
  let Y0 : ℕ := if X ≤ x0 then 0 else (X - x0 + Q0 - 1) / Q0
  let L' : ℕ := L / Q0 - 1
  have hL_ge_4Q0 : 4 * Q0 ≤ L := by
    have hz1 : (1 : ℝ) ≤ z ^ (29 : ℕ) := one_le_pow₀ (by linarith)
    have h4 : (4 : ℝ) * (Q0 : ℝ) ≤ C * z ^ (29 : ℕ) := by
      have : (4 : ℝ) * (Q0 : ℝ) ≤ (2 ^ 30 : ℝ) * (Q0 : ℝ) := by nlinarith
      nlinarith
    exact_mod_cast h4.trans hLC
  have hL'_ge : (L : ℝ) / (2 * (Q0 : ℝ)) ≤ (L' : ℝ) := by
    have hdiv : L < L / Q0 * Q0 + Q0 := Nat.lt_div_mul_add hQ0_pos
    have hq_ge4 : 4 ≤ L / Q0 := (Nat.le_div_iff_mul_le hQ0_pos).mpr (by linarith)
    have h2 : L ≤ 2 * Q0 * L' := by
      have : L / Q0 + 1 ≤ 2 * (L / Q0 - 1) := by omega
      dsimp only [L']; nlinarith
    exact (div_le_iff₀ (by linarith)).mpr (by exact_mod_cast (by linarith : L ≤ L' * (2 * Q0)))
  have hmap_Ico : ∀ y ∈ Ico Y0 (Y0 + L'), x0 + Q0 * y ∈ Ico X (X + L) := by
    intro y hy; simp only [mem_Ico] at hy ⊢
    have hlow : X ≤ x0 + Q0 * Y0 := by
      dsimp only [Y0]; split_ifs
      · omega
      · have := Nat.div_add_mod (X - x0 + Q0 - 1) Q0
        have := Nat.mod_lt (X - x0 + Q0 - 1) hQ0_pos; omega
    have hhi : x0 + Q0 * Y0 < X + Q0 := by
      dsimp only [Y0]; split_ifs
      · omega
      · have := Nat.mul_div_le (X - x0 + Q0 - 1) Q0; omega
    have hq : Q0 * (L / Q0) ≤ L := Nat.mul_div_le L Q0
    have hq1 : 1 ≤ L / Q0 := (Nat.le_div_iff_mul_le hQ0_pos).mpr (by omega : 1 * Q0 ≤ L)
    have hL'1 : 1 ≤ L' := by
      have := (Nat.le_div_iff_mul_le hQ0_pos).mpr (by omega : 2 * Q0 ≤ L); dsimp only [L']; omega
    have h2 : Q0 * L' + Q0 ≤ L := by
      have : Q0 * L' + Q0 = Q0 * (L / Q0) := by dsimp only [L']; rw [← mul_add_one, Nat.sub_add_cancel hq1]
      omega
    have hy_le : y ≤ Y0 + (L' - 1) := by omega
    have h3 : x0 + Q0 * y ≤ x0 + Q0 * Y0 + Q0 * (L' - 1) := by nlinarith
    have h4 : Q0 * (L' - 1) + Q0 = Q0 * L' := by rw [← mul_add_one, Nat.sub_add_cancel hL'1]
    exact ⟨by nlinarith, by omega⟩
  let M0 : ℕ := Nat.log 2 ⌊z⌋₊ + 1
  have hM0_ge : Mbase + 2 ≤ M0 := by
    have := Nat.le_log_of_pow_le (by omega : 1 < 2) hz_floor_ge; omega
  have h2M0_gt : ⌊z⌋₊ < 2 ^ M0 := Nat.lt_pow_succ_log_self (by omega) ⌊z⌋₊
  have h2M0_le : ((2 ^ M0 : ℕ) : ℝ) ≤ 2 * z := by
    have h1 : 2 ^ M0 ≤ 2 * ⌊z⌋₊ := by
      have := Nat.pow_log_le_self 2 (by omega : ⌊z⌋₊ ≠ 0); dsimp only [M0]; rw [pow_succ']; omega
    linarith [Nat.floor_le hz_pos.le, show ((2 ^ M0 : ℕ) : ℝ) ≤ 2 * (⌊z⌋₊ : ℝ) by exact_mod_cast h1]
  have hpow_M0 : 2 ^ (M0 - 1) ≤ ⌊z⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hexK : ∃ k : ℕ, M0 / 2 ^ k ≤ Mbase := ⟨M0, by rw [Nat.div_eq_of_lt Nat.lt_two_pow_self]; omega⟩
  let K : ℕ := Nat.find hexK
  have hMK_le : M0 / 2 ^ K ≤ Mbase := Nat.find_spec hexK
  have hK_pos : 1 ≤ K := by
    by_contra h0; have hK0 : K = 0 := by omega
    rw [hK0, pow_zero, Nat.div_one] at hMK_le; omega
  have hM_gt : ∀ k < K, Mbase < M0 / 2 ^ k := fun k hk => by have := Nat.find_min hexK hk; omega
  have h2K_le_2M0 : 2 ^ K ≤ 2 * M0 := by
    have hdiv_pos : 1 ≤ M0 / 2 ^ (K - 1) := by have := hM_gt (K - 1) (by omega); omega
    have hpow_le : 2 ^ (K - 1) ≤ M0 := by
      simpa using (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < 2))).mp hdiv_pos
    have hKeq : 2 ^ K = 2 * 2 ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
    omega
  have h2K_pow7 : ((2 ^ K : ℕ) : ℝ) ^ 7 ≤ z := by
    have h1 : (2 ^ K) ^ 7 ≤ (2 * M0) ^ 7 := Nat.pow_le_pow_left h2K_le_2M0 7
    have h2 : (2 * M0) ^ 7 ≤ 2 ^ (M0 - 1) := two_mul_pow7_le_two_pow (by omega)
    exact (by exact_mod_cast (h1.trans (h2.trans hpow_M0)) : ((2 ^ K : ℕ) : ℝ) ^ 7 ≤ (⌊z⌋₊ : ℝ)).trans
      (Nat.floor_le hz_pos.le)
  have h2K_le : (2 : ℝ) ^ K ≤ 2 * z := by
    have h1 : 2 ^ K ≤ (2 ^ K) ^ 7 := Nat.le_self_pow (by omega) _
    have h2 : ((2 ^ K : ℕ) : ℝ) ≤ z :=
      (show ((2 ^ K : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) ^ 7 by exact_mod_cast h1).trans h2K_pow7
    rw [Nat.cast_pow, Nat.cast_ofNat] at h2; linarith
  have hK_le : (K : ℝ) + 1 ≤ 2 * z := by
    have hnat : K + 1 ≤ 2 ^ K := by
      clear * -; induction K with | zero => norm_num | succ m ih => rw [pow_succ']; omega
    have h1 : (K : ℝ) + 1 ≤ (2 : ℝ) ^ K := by exact_mod_cast hnat
    linarith
  let Mk : ℕ → ℕ := fun k => M0 / 2 ^ k
  let Bk : Fin K → Finset ℕ := fun k =>
    (Ioc (max (2 ^ Mbase) (2 ^ Mk (k.val + 1))) (min ⌊z⌋₊ (2 ^ Mk k.val))).filter Nat.Prime
  have hBk_prime : ∀ k p, p ∈ Bk k → p.Prime := fun _ _ hp => (mem_filter.mp hp).2
  have hBk_gt_base : ∀ k p, p ∈ Bk k → 2 ^ Mbase < p := fun _ _ hp =>
    lt_of_le_of_lt (le_max_left _ _) (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hBk_le_fl : ∀ k p, p ∈ Bk k → p ≤ ⌊z⌋₊ := fun _ _ hp =>
    (mem_Ioc.mp (mem_filter.mp hp).1).2.trans (min_le_left _ _)
  have hBk_disj : ∀ i j : Fin K, i ≠ j → Disjoint (Bk i) (Bk j) := by
    intro i j hij
    rw [disjoint_left]; intro p hpi hpj
    have hi := mem_Ioc.mp (mem_filter.mp hpi).1
    have hj := mem_Ioc.mp (mem_filter.mp hpj).1
    have hmono : ∀ u v : ℕ, u ≤ v → Mk v ≤ Mk u := fun u v huv =>
      Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) huv) (Nat.pow_pos (by omega))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have := Nat.pow_le_pow_right (by omega : 0 < 2) (hmono (i.val + 1) j.val hlt)
      have := hj.2.trans (min_le_right _ _); have := lt_of_le_of_lt (le_max_right _ _) hi.1; omega
    · have := Nat.pow_le_pow_right (by omega : 0 < 2) (hmono (j.val + 1) i.val hgt)
      have := hi.2.trans (min_le_right _ _); have := lt_of_le_of_lt (le_max_right _ _) hj.1; omega
  have hcover : ∀ p : ℕ, p.Prime → 2 ^ Mbase < p → p ≤ ⌊z⌋₊ → ∃ k : Fin K, p ∈ Bk k := by
    intro p hp hgt hle
    have hgtK : 2 ^ Mk K < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hMK_le) hgt
    have hex : ∃ k : ℕ, 2 ^ Mk k < p := ⟨K, hgtK⟩
    let j := Nat.find hex
    have hj_gt : 2 ^ Mk j < p := Nat.find_spec hex
    have hj_pos : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0] at hj_gt; simp only [Mk, pow_zero, Nat.div_one] at hj_gt; omega
    have hj_leK : j ≤ K := Nat.find_min' hex hgtK
    have hjm1 : p ≤ 2 ^ Mk (j - 1) := by have := Nat.find_min hex (show j - 1 < j by omega); omega
    refine ⟨⟨j - 1, by omega⟩, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, le_min hle hjm1⟩, hp⟩⟩
    rw [show j - 1 + 1 = j by omega]; exact max_lt hgt hj_gt
  have hbad_ex : ∀ p : ℕ, p.Prime ∧ 2 ^ Mbase < p ∧ p ≤ ⌊z⌋₊ →
      ∃ B : Finset ℕ, B ⊆ range p ∧ B.card ≤ 2 ∧
        ∀ y : ℕ, (y % p ∈ B ↔
          ((p : ℤ) ∣ ((x0 + Q0 * y : ℕ) : ℤ) ∨ (p : ℤ) ∣ a * ((x0 + Q0 * y : ℕ) : ℤ) + b)) := by
    intro p ⟨hpp, hgt, hle⟩
    have hpz : (p : ℝ) ≤ z := (by exact_mod_cast hle : (p : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans (Nat.floor_le hz_pos.le)
    have hnotQ0 : ¬ p ∣ Q0 := fun hdvd => by
      obtain ⟨q, hqP0, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hpp (hP0_prime q hqP0)).mp hpq
      subst heq; have := mem_range.mp (mem_filter.mp hqP0).1; omega
    exact bad_residues_linear p hpp x0 Q0 a b hnotQ0 (ha_nodvd p hpp (by omega) hpz)
  let bad : ℕ → Finset ℕ := fun p =>
    if h : p.Prime ∧ 2 ^ Mbase < p ∧ p ≤ ⌊z⌋₊ then (hbad_ex p h).choose else ∅
  have hbad_prop : ∀ k p, p ∈ Bk k → bad p ⊆ range p ∧ (bad p).card ≤ 2 ∧
      ∀ y : ℕ, (y % p ∈ bad p ↔
        ((p : ℤ) ∣ ((x0 + Q0 * y : ℕ) : ℤ) ∨ (p : ℤ) ∣ a * ((x0 + Q0 * y : ℕ) : ℤ) + b)) := by
    intro k p hp
    have hcond : p.Prime ∧ 2 ^ Mbase < p ∧ p ≤ ⌊z⌋₊ :=
      ⟨hBk_prime k p hp, hBk_gt_base k p hp, hBk_le_fl k p hp⟩
    simp only [bad, dif_pos hcond]; exact (hbad_ex p hcond).choose_spec
  let ν : ℕ → ℝ := fun p => ((bad p).card : ℝ) / (p : ℝ)
  let rk : Fin K → ℕ := fun k => 5 + k.val
  have hν_bounds : ∀ k p, p ∈ Bk k → 0 ≤ ν p ∧ ν p ≤ 1 / 2 := fun k p hp => by
    have hgt := hBk_gt_base k p hp; have hc2 := (hbad_prop k p hp).2.1
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    dsimp only [ν]; rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < p)) (by norm_num)]
    exact_mod_cast (by omega : (bad p).card * 2 ≤ 1 * p)
  have hSk_le2 : ∀ k : Fin K, ∑ p ∈ Bk k, ν p ≤ 2 := fun k => by
    have hMk_gt : Mbase < Mk k.val := hM_gt k.val k.isLt
    have hMk1 : Mk (k.val + 1) = Mk k.val / 2 := by dsimp only [Mk]; rw [pow_succ, Nat.div_div_eq_div_mul]
    calc ∑ p ∈ Bk k, ν p
        ≤ ∑ p ∈ Bk k, (2 : ℝ) / (p : ℝ) := sum_le_sum fun p hp =>
          div_le_div_of_nonneg_right (by exact_mod_cast (hbad_prop k p hp).2.1) (Nat.cast_nonneg _)
      _ ≤ ∑ p ∈ (Ioc (2 ^ Mk (k.val + 1)) (2 ^ Mk k.val)).filter Nat.Prime, (2 : ℝ) / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (fun p hp => by
            simp only [Bk, mem_filter, mem_Ioc] at hp ⊢
            exact ⟨⟨lt_of_le_of_lt (le_max_right _ _) hp.1.1, hp.1.2.trans (min_le_right _ _)⟩, hp.2⟩)
            (fun _ _ _ => by positivity)
      _ ≤ 2 := sum_two_div_prime_bucket_le_two (by omega) (by omega) (by omega)
  let I' : Finset ℕ := Ico Y0 (Y0 + L')
  let ind : ℕ → ℕ → ℝ := fun y p => if y % p ∈ bad p then 1 else 0
  let FamU : Fin K → Finset (Finset ℕ) := fun k => (Bk k).powerset.filter (·.card ≤ 2 * rk k)
  let FamL : Fin K → Finset (Finset ℕ) := fun k => (Bk k).powerset.filter (·.card ≤ 2 * rk k - 1)
  let FamD : Fin K → Finset (Finset ℕ) := fun k => (Bk k).powersetCard (2 * rk k)
  let ak : ℕ → Fin K → ℝ := fun y k => ∏ p ∈ Bk k, (1 - ind y p)
  let Uk : ℕ → Fin K → ℝ := fun y k => sieveSum (FamU k) (ind y)
  let Lk : ℕ → Fin K → ℝ := fun y k => sieveSum (FamL k) (ind y)
  let EU : Fin K → ℝ := fun k => sieveSum (FamU k) ν
  let ED : Fin K → ℝ := fun k => sieveSum (FamD k) ν
  have hind_01 : ∀ y p, 0 ≤ ind y p ∧ ind y p ≤ 1 := fun y p => by dsimp only [ind]; split_ifs <;> norm_num
  have hEU_ge_W : ∀ k : Fin K, ∏ p ∈ Bk k, (1 - ν p) ≤ EU k := fun k => by
    have h := bonferroni_prod (Bk k) ν (fun p hp => ⟨(hν_bounds k p hp).1, by linarith [(hν_bounds k p hp).2]⟩) (2 * rk k)
    rw [pow_mul] at h; norm_num at h; linarith
  have hW_ge_exp : ∀ k : Fin K, Real.exp (-4) ≤ ∏ p ∈ Bk k, (1 - ν p) := fun k => calc
    Real.exp (-4) = Real.exp (-2 * 2) := by norm_num
    _ ≤ Real.exp (-2 * ∑ p ∈ Bk k, ν p) := Real.exp_le_exp.mpr (by linarith [hSk_le2 k])
    _ = ∏ p ∈ Bk k, Real.exp (-2 * ν p) := by rw [mul_sum, Real.exp_sum]
    _ ≤ ∏ p ∈ Bk k, (1 - ν p) := prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp =>
        one_sub_ge_exp_neg_two (hν_bounds k p hp).1 (hν_bounds k p hp).2
  have hEU_ge_exp : ∀ k : Fin K, Real.exp (-4) ≤ EU k := fun k => (hW_ge_exp k).trans (hEU_ge_W k)
  have hEU_pos : ∀ k : Fin K, 0 < EU k := fun k => lt_of_lt_of_le (Real.exp_pos _) (hEU_ge_exp k)
  have hED_eq : ∀ k : Fin K, ED k = ∑ S ∈ FamD k, ∏ p ∈ S, ν p := fun k =>
    sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2, pow_mul]; norm_num
  have hED_le : ∀ k : Fin K, ED k ≤ (2 : ℝ) ^ (2 * rk k) / ((2 * rk k).factorial : ℝ) := fun k => by
    rw [hED_eq]
    exact (sum_powersetCard_prod_le (Bk k) ν (fun p hp => (hν_bounds k p hp).1) (2 * rk k)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun p hp => (hν_bounds k p hp).1) (hSk_le2 k) _) (Nat.cast_nonneg _))
  have hratio_sum : ∑ i : Fin K, ED i / EU i ≤ 1 / 2 := calc
    ∑ i : Fin K, ED i / EU i
        ≤ ∑ i : Fin K, ((2 : ℝ) ^ (2 * rk i) / ((2 * rk i).factorial : ℝ)) / Real.exp (-4) :=
          sum_le_sum fun i _ => div_le_div₀ (by positivity) (hED_le i) (Real.exp_pos _) (hEU_ge_exp i)
    _ = ∑ k ∈ range K, Real.exp 4 * ((2 : ℝ) ^ (2 * (5 + k)) / ((2 * (5 + k)).factorial : ℝ)) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => ((2 : ℝ) ^ (2 * (5 + k)) / ((2 * (5 + k)).factorial : ℝ)) / Real.exp (-4))]
          exact sum_congr rfl fun k _ => by rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
    _ ≤ 1 / 2 := tail_ratio_sum_le_half K
  have hprod_EU_ge : (1 : ℝ) / z ≤ ∏ k : Fin K, EU k := by
    have hexp4 : Real.exp 4 ≤ 2 ^ (7 : ℕ) := by
      have h1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      calc Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ (4 : ℕ) := by gcongr
        _ ≤ 2 ^ (7 : ℕ) := by norm_num
    have hinv : ((2 : ℝ) ^ 7)⁻¹ ≤ Real.exp (-4) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 4) hexp4
    calc (1 : ℝ) / z ≤ 1 / ((2 ^ K : ℕ) : ℝ) ^ 7 := one_div_le_one_div_of_le (by positivity) h2K_pow7
      _ = (((2 : ℝ) ^ 7)⁻¹) ^ K := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm K 7, pow_mul, one_div, inv_pow]
      _ = ∏ _k : Fin K, ((2 : ℝ) ^ 7)⁻¹ := by simp
      _ ≤ ∏ k : Fin K, EU k := prod_le_prod (fun _ _ => by positivity) fun k _ => hinv.trans (hEU_ge_exp k)
  have hmain_comb : (L' : ℝ) / (2 * z) ≤
      (L' : ℝ) * ((∏ k : Fin K, EU k) - ∑ i : Fin K, ED i * (∏ k ∈ univ.erase i, EU k)) := by
    have hfactor : (∏ k : Fin K, EU k) - ∑ i : Fin K, ED i * (∏ k ∈ univ.erase i, EU k) =
        (∏ k : Fin K, EU k) * (1 - ∑ i : Fin K, ED i / EU i) := by
      rw [mul_sub, mul_one, mul_sum]; congr 1
      refine sum_congr rfl fun i _ => ?_
      have hpeq := (mul_prod_erase univ EU (mem_univ i)).symm
      have hi0 := (hEU_pos i).ne'; rw [hpeq]; field_simp
    rw [hfactor]
    have h2 : (1 : ℝ) / (2 * z) ≤ (∏ k : Fin K, EU k) * (1 - ∑ i : Fin K, ED i / EU i) := calc
      (1 : ℝ) / (2 * z) = ((1 : ℝ) / z) * (1 / 2) := by ring
      _ ≤ (∏ k : Fin K, EU k) * (1 - ∑ i : Fin K, ED i / EU i) :=
          mul_le_mul hprod_EU_ge (by linarith) (by norm_num) (prod_nonneg fun k _ => (hEU_pos k).le)
    calc (L' : ℝ) / (2 * z) = (L' : ℝ) * ((1 : ℝ) / (2 * z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hprod_sieve : ∀ (F : Fin K → Finset (Finset ℕ)) (w : ℕ → ℝ), (∀ k, F k ⊆ FamU k) →
      ∏ k : Fin K, sieveSum (F k) w =
      ∑ f ∈ Fintype.piFinset F, (∏ k : Fin K, (-1 : ℝ) ^ (f k).card) * ∏ p ∈ univ.biUnion f, w p := by
    intro F w hF
    simp only [sieveSum]; rw [prod_univ_sum]
    refine sum_congr rfl fun f hf => ?_
    rw [prod_mul_distrib]; congr 1
    have hdisj : ((univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint f := fun i _ j _ hij =>
      (hBk_disj i j hij).mono
        (mem_powerset.mp (mem_filter.mp (hF i ((Fintype.mem_piFinset.mp hf) i))).1)
        (mem_powerset.mp (mem_filter.mp (hF j ((Fintype.mem_piFinset.mp hf) j))).1)
    exact (prod_biUnion hdisj).symm
  have htuple_err : ∀ F : Fin K → Finset (Finset ℕ), (∀ k, F k ⊆ FamU k) →
      |(∑ y ∈ I', ∏ k : Fin K, sieveSum (F k) (ind y)) - (L' : ℝ) * ∏ k : Fin K, sieveSum (F k) ν| ≤
      ∏ k : Fin K, ∑ S ∈ FamU k, (2 : ℝ) ^ S.card := by
    intro F hF
    simp_rw [hprod_sieve F _ hF]
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    calc |∑ f ∈ Fintype.piFinset F, ((∑ y ∈ I', (∏ k, (-1 : ℝ) ^ (f k).card) * ∏ p ∈ univ.biUnion f, ind y p) -
            (L' : ℝ) * ((∏ k, (-1 : ℝ) ^ (f k).card) * ∏ p ∈ univ.biUnion f, ν p))|
        ≤ ∑ f ∈ Fintype.piFinset F, |(∑ y ∈ I', (∏ k, (-1 : ℝ) ^ (f k).card) * ∏ p ∈ univ.biUnion f, ind y p) -
            (L' : ℝ) * ((∏ k, (-1 : ℝ) ^ (f k).card) * ∏ p ∈ univ.biUnion f, ν p)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ f ∈ Fintype.piFinset F, ∏ k : Fin K, (2 : ℝ) ^ (f k).card := by
          refine sum_le_sum fun f hf => ?_
          have hsign : |∏ k : Fin K, (-1 : ℝ) ^ (f k).card| = 1 := by
            rw [abs_prod]; exact prod_eq_one fun k _ => by simp
          let S := univ.biUnion f
          have hfk : ∀ k, f k ⊆ Bk k := fun k =>
            mem_powerset.mp (mem_filter.mp (hF k ((Fintype.mem_piFinset.mp hf) k))).1
          have hsum_card : (∑ y ∈ I', ∏ p ∈ S, ind y p) =
              ((I'.filter (fun y => ∀ p ∈ S, y % p ∈ bad p)).card : ℝ) := by
            rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
            refine sum_congr rfl fun y _ => ?_
            by_cases h : ∀ p ∈ S, y % p ∈ bad p
            · rw [if_pos h, Nat.cast_one]; exact prod_eq_one fun p hp => if_pos (h p hp)
            · rw [if_neg h]; push Not at h; obtain ⟨p, hp, hnp⟩ := h
              exact prod_eq_zero hp (if_neg hnp)
          rw [← mul_sum, hsum_card, ← mul_assoc, mul_comm (L' : ℝ), mul_assoc, ← mul_sub,
            abs_mul, hsign, one_mul]
          have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => by
            obtain ⟨k, _, hpk⟩ := mem_biUnion.mp hp; exact hBk_prime k p (hfk k hpk)
          have hS_sub : ∀ p ∈ S, bad p ⊆ range p := fun p hp => by
            obtain ⟨k, _, hpk⟩ := mem_biUnion.mp hp; exact (hbad_prop k p (hfk k hpk)).1
          have hdisj : ((univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint f :=
            fun i _ j _ hij => (hBk_disj i j hij).mono (hfk i) (hfk j)
          refine (crt_count_bad_subset Y0 L' S hS_prime bad hS_sub).trans ?_
          calc ∏ p ∈ S, ((bad p).card : ℝ)
              ≤ ∏ _p ∈ S, (2 : ℝ) := prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => by
                obtain ⟨k, _, hpk⟩ := mem_biUnion.mp hp; exact_mod_cast (hbad_prop k p (hfk k hpk)).2.1
            _ = ∏ k : Fin K, (2 : ℝ) ^ (f k).card := by
                rw [prod_biUnion hdisj]; exact prod_congr rfl fun k _ => by simp
      _ = ∏ k : Fin K, ∑ S ∈ F k, (2 : ℝ) ^ S.card := (prod_univ_sum F (fun _ S => (2 : ℝ) ^ S.card)).symm
      _ ≤ ∏ k : Fin K, ∑ S ∈ FamU k, (2 : ℝ) ^ S.card :=
          prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity)
            fun k _ => sum_le_sum_of_subset_of_nonneg (hF k) fun _ _ _ => by positivity
  have hprod_err : ∏ k : Fin K, ∑ S ∈ FamU k, (2 : ℝ) ^ S.card ≤ 2 ^ 25 * z ^ 25 := by
    have hper : ∀ k : Fin K, ∑ S ∈ FamU k, (2 : ℝ) ^ S.card ≤ 2 * ((2 : ℝ) ^ Mk k.val) ^ (2 * rk k) := fun k => by
      have hMk_gt : Mbase < Mk k.val := hM_gt k.val k.isLt
      have hsub : Bk k ⊆ (Ioc 2 (2 ^ Mk k.val)).filter Nat.Prime := fun p hp => by
        simp only [Bk, mem_filter, mem_Ioc] at hp ⊢
        have := lt_of_le_of_lt (le_max_left _ _) hp.1.1
        exact ⟨⟨by omega, hp.1.2.trans (min_le_right _ _)⟩, hp.2⟩
      exact sum_weighted_powerset_le (Bk k) (2 * rk k) (Mk k.val) (by omega)
        ((card_le_card hsub).trans (odd_primes_card_le (Mk k.val) (by omega)))
    calc ∏ k : Fin K, ∑ S ∈ FamU k, (2 : ℝ) ^ S.card
        ≤ ∏ k : Fin K, (2 * ((2 : ℝ) ^ Mk k.val) ^ (2 * rk k)) :=
          prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) fun k _ => hper k
      _ = (2 : ℝ) ^ K * (2 : ℝ) ^ (∑ k : Fin K, Mk k.val * (2 * rk k)) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]; congr 1
          simp_rw [← pow_mul]; rw [prod_pow_eq_pow_sum]
      _ ≤ (2 * z) * (2 : ℝ) ^ (24 * M0) := by
          refine mul_le_mul h2K_le (pow_le_pow_right₀ (by norm_num) ?_) (by positivity) (by positivity)
          have hR : ((∑ k : Fin K, Mk k.val * (2 * rk k) : ℕ) : ℝ) ≤ (24 * M0 : ℝ) := by
            rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun k => ((Mk k * (2 * (5 + k)) : ℕ) : ℝ))]
            calc ∑ k ∈ range K, ((Mk k * (2 * (5 + k)) : ℕ) : ℝ)
                ≤ ∑ k ∈ range K, ((M0 : ℝ) / (2 : ℝ) ^ k) * (2 * (5 + k) : ℝ) :=
                  sum_le_sum fun k _ => by
                    push_cast; gcongr
                    rw [le_div_iff₀ (by positivity)]
                    exact_mod_cast Nat.div_mul_le_self M0 (2 ^ k)
              _ = (M0 : ℝ) * ∑ k ∈ range K, (2 * (5 + k) : ℝ) / (2 : ℝ) ^ k := by
                  rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
              _ ≤ (M0 : ℝ) * 24 := by gcongr; exact sum_linear_geom_le K
              _ = 24 * (M0 : ℝ) := by ring
          exact_mod_cast hR
      _ ≤ (2 * z) * (2 * z) ^ (24 : ℕ) := by
          rw [show (2 : ℝ) ^ (24 * M0) = ((2 ^ M0 : ℕ) : ℝ) ^ (24 : ℕ) by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]]
          gcongr
      _ = 2 ^ 25 * z ^ 25 := by ring
  have hsum_pos : (0 : ℝ) < ∑ y ∈ I', ∏ k : Fin K, ak y k := by
    have hpt : ∀ y ∈ I', (∏ k : Fin K, Uk y k) -
        ∑ i : Fin K, (Uk y i - Lk y i) * (∏ k ∈ univ.erase i, Uk y k) ≤ ∏ k : Fin K, ak y k := fun y _ => by
      refine prod_ge_telescoping univ (ak y) (Lk y) (Uk y)
        (fun k _ => prod_nonneg fun p _ => by linarith [(hind_01 y p).2])
        (fun k _ => ?_) (fun k _ => ?_)
      · have h := bonferroni_prod (Bk k) (ind y) (fun p _ => hind_01 y p) (2 * rk k - 1)
        have hodd : (-1 : ℝ) ^ (2 * rk k - 1) = -1 := by
          rw [show 2 * rk k - 1 = 2 * (rk k - 1) + 1 by dsimp only [rk]; omega, pow_succ, pow_mul]; norm_num
        rw [hodd] at h; linarith
      · have h := bonferroni_prod (Bk k) (ind y) (fun p _ => hind_01 y p) (2 * rk k)
        rw [pow_mul] at h; norm_num at h; linarith
    have hsum_ge : (∑ y ∈ I', ∏ k : Fin K, Uk y k) -
        ∑ i : Fin K, ∑ y ∈ I', (Uk y i - Lk y i) * (∏ k ∈ univ.erase i, Uk y k) ≤
        ∑ y ∈ I', ∏ k : Fin K, ak y k := by
      have h1 := sum_le_sum hpt; rw [sum_sub_distrib, sum_comm] at h1; exact h1
    have herr0 : |(∑ y ∈ I', ∏ k : Fin K, Uk y k) - (L' : ℝ) * ∏ k : Fin K, EU k| ≤ 2 ^ 25 * z ^ 25 :=
      (htuple_err FamU fun _ => subset_rfl).trans hprod_err
    have herri : ∀ i : Fin K, |(∑ y ∈ I', (Uk y i - Lk y i) * (∏ k ∈ univ.erase i, Uk y k)) -
        (L' : ℝ) * (ED i * ∏ k ∈ univ.erase i, EU k)| ≤ 2 ^ 25 * z ^ 25 := fun i => by
      let Fi := Function.update FamU i (FamD i)
      have hFi_sub : ∀ k, Fi k ⊆ FamU k := fun k => by
        by_cases h : k = i
        · subst h; simp only [Fi, Function.update_self]; intro S hS
          simp only [FamD, FamU, mem_powersetCard, mem_filter, mem_powerset] at hS ⊢; exact ⟨hS.1, hS.2.le⟩
        · simp [Fi, h]
      have hdiff : ∀ y, Uk y i - Lk y i = sieveSum (FamD i) (ind y) := fun y => by
        dsimp only [Uk, Lk, FamU, FamL, FamD, sieveSum]
        set m := 2 * rk i - 1
        have heq : 2 * rk i = m + 1 := by dsimp only [m, rk]; omega
        rw [heq, powerset_filter_le_succ, sum_union (powerset_filter_disj (Bk i) m),
          add_sub_cancel_left]
      have hrew : ∀ w : ℕ → ℝ, sieveSum (FamD i) w * (∏ k ∈ univ.erase i, sieveSum (FamU k) w) =
          ∏ k : Fin K, sieveSum (Fi k) w := fun w => by
        rw [← mul_prod_erase univ (fun k => sieveSum (Fi k) w) (mem_univ i)]
        simp only [Fi, Function.update_self]; congr 1
        exact prod_congr rfl fun k hk => by simp [Function.update_of_ne (mem_erase.mp hk).1]
      have hrew_y : ∀ y ∈ I', (Uk y i - Lk y i) * (∏ k ∈ univ.erase i, Uk y k) =
          ∏ k : Fin K, sieveSum (Fi k) (ind y) := fun y _ => by rw [hdiff]; exact hrew (ind y)
      rw [sum_congr rfl hrew_y, hrew ν]
      exact (htuple_err Fi hFi_sub).trans hprod_err
    have hi_sum : ∑ i : Fin K, ∑ y ∈ I', (Uk y i - Lk y i) * (∏ k ∈ univ.erase i, Uk y k) ≤
        (L' : ℝ) * ∑ i : Fin K, ED i * (∏ k ∈ univ.erase i, EU k) + (K : ℝ) * (2 ^ 25 * z ^ 25) := calc
      _ ≤ ∑ i : Fin K, ((L' : ℝ) * (ED i * ∏ k ∈ univ.erase i, EU k) + 2 ^ 25 * z ^ 25) :=
          sum_le_sum fun i _ => by linarith [(abs_le.mp (herri i)).2]
      _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL'_main : 2 ^ 28 * z ^ 28 ≤ (L' : ℝ) / (2 * z) := by
      have h1 : (2 ^ 29 : ℝ) * z ^ (29 : ℕ) ≤ (L' : ℝ) := by
        have h2 : (2 ^ 29 : ℝ) * z ^ (29 : ℕ) * (2 * (Q0 : ℝ)) ≤ C * z ^ (29 : ℕ) := by
          calc _ = ((2 ^ 30 : ℝ) * (Q0 : ℝ)) * z ^ (29 : ℕ) := by ring
            _ ≤ C * z ^ (29 : ℕ) := by gcongr
        exact ((le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Q0)).mpr h2).trans
          ((div_le_div_of_nonneg_right hLC (by positivity)).trans hL'_ge)
      calc 2 ^ 28 * z ^ 28 = (2 ^ 29 : ℝ) * z ^ (29 : ℕ) / (2 * z) := by field_simp
        _ ≤ (L' : ℝ) / (2 * z) := div_le_div_of_nonneg_right h1 (by positivity)
    have herr_final : ((K : ℝ) + 1) * (2 ^ 25 * z ^ 25) ≤ 2 ^ 26 * z ^ 26 := calc
      _ ≤ (2 * z) * (2 ^ 25 * z ^ 25) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 2 ^ 26 * z ^ 26 := by ring
    have hz26_pos : (0 : ℝ) < z ^ 26 := pow_pos hz_pos 26
    have hzpow : z ^ 26 ≤ z ^ 28 := pow_le_pow_right₀ (by linarith) (by omega)
    linarith [(abs_le.mp herr0).1, hsum_ge, hi_sum, hmain_comb, hL'_main, herr_final, hz26_pos, hzpow]
  have hex_y : ∃ y ∈ I', (0 : ℝ) < ∏ k : Fin K, ak y k := by
    by_contra hall; push Not at hall
    linarith [sum_nonpos hall]
  obtain ⟨y, hyI', hy_pos⟩ := hex_y
  refine ⟨x0 + Q0 * y, hmap_Ico y hyI', ?_, ?_⟩
  · have h2Q0 : 2 ∣ Q0 := dvd_prod_of_mem (fun x => x) h2_mem_P0
    have h2x0 : x0 % 2 ≠ 0 := by simpa [bad0] using hx0_good 2 h2_mem_P0
    intro hdvd; exact h2x0 (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_left (dvd_mul_of_dvd_left h2Q0 y)).mp hdvd))
  · intro p hp hp3 hpz
    by_cases hsmall : p ≤ 2 ^ Mbase
    · have hpP0 : p ∈ P0 := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
      have hpQ0 : p ∣ Q0 := dvd_prod_of_mem (fun x => x) hpP0
      have hnot := hx0_good p hpP0
      simp only [bad0, if_neg (by omega : p ≠ 2), mem_filter, mem_range, not_and, not_or] at hnot
      have hnot' := hnot (Nat.mod_lt x0 hp.pos)
      have hmod : ((x0 + Q0 * y : ℕ) : ℤ) ≡ ((x0 % p : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.ModEq]; push_cast
        have h1 : (p : ℤ) ∣ (Q0 : ℤ) * (y : ℤ) := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpQ0) _
        rw [Int.add_emod, Int.emod_eq_zero_of_dvd h1, add_zero, Int.emod_emod]
      exact ⟨fun h => hnot'.1 ((Int.ModEq.dvd_iff hmod).mp h),
        fun h => hnot'.2 ((Int.ModEq.dvd_iff ((Int.ModEq.mul_left a hmod).add_right b)).mp h)⟩
    · obtain ⟨k, hpk⟩ := hcover p hp (by omega) (Nat.le_floor hpz)
      have hnotP : y % p ∉ bad p := fun hmem => by
        have h0 : ak y k = 0 := prod_eq_zero hpk (by simp [ind, hmem])
        have := prod_eq_zero (mem_univ k) h0; linarith
      exact not_or.mp (mt ((hbad_prop k p hpk).2.2 y).mpr hnotP)

private lemma sieve_29 :
    ∃ C : ℝ, 3 ≤ C ∧ ∀ (z : ℝ) (X L : ℕ) (a b : ℤ),
      C ≤ z → C * z ^ (29 : ℕ) ≤ (L : ℝ) →
      (∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z → ¬ ((p : ℤ) ∣ a)) →
      ∃ x ∈ Ico X (X + L),
        ¬ 2 ∣ x ∧
        ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z →
          ¬ ((p : ℤ) ∣ (x : ℤ)) ∧ ¬ ((p : ℤ) ∣ a * (x : ℤ) + b) :=
  sieve_29_aux 200 le_rfl

end Sieve29

section Deduction

theorem chowla_erdos_straus_proof :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((1 : ℝ) / 91) ≤ (maxMOLS n : ℝ) := by
  obtain ⟨C, hC3, hsieve⟩ := sieve_29
  let c : ℝ := 1 / (40 * C ^ (3 : ℕ))
  have hc_pos : 0 < c := by positivity
  refine ⟨c / 2, by positivity, ?_⟩
  have hpow_atTop : Tendsto (fun n : ℕ => c * (n : ℝ) ^ ((1 : ℝ) / 91)) atTop atTop :=
    Tendsto.const_mul_atTop hc_pos
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 91)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hpow_atTop.eventually (eventually_ge_atTop C),
    hpow_atTop.eventually (eventually_ge_atTop 6), eventually_ge_atTop 2] with n hzC hz6 hn2
  set z : ℝ := c * (n : ℝ) ^ ((1 : ℝ) / 91)
  have hfl6 : 6 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz6)
  let k : ℕ := Nat.log 2 ⌊z⌋₊ + 1
  let A : ℕ := 2 ^ k
  have hk2 : 2 ≤ k := by have := Nat.le_log_of_pow_le (by omega : 1 < 2) (by omega : 2 ^ 1 ≤ ⌊z⌋₊); omega
  have hfl_lt_A : ⌊z⌋₊ < A := Nat.lt_pow_succ_log_self (by omega) ⌊z⌋₊
  have hA_le_2z : (A : ℝ) ≤ 2 * z := by
    have h1 : A ≤ 2 * ⌊z⌋₊ := by
      have := Nat.pow_log_le_self 2 (by omega : ⌊z⌋₊ ≠ 0); dsimp only [A, k]; rw [pow_succ']; omega
    linarith [Nat.floor_le (by linarith : 0 ≤ z), show (A : ℝ) ≤ 2 * (⌊z⌋₊ : ℝ) by exact_mod_cast h1]
  have hA_ge : 4 ≤ A := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
  have h2A : 2 ∣ A := dvd_pow_self 2 (by omega)
  have hA_odd : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ ((p : ℤ) ∣ (A : ℤ)) := fun p hp hp3 hdiv => by
    have := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hdiv)); omega
  let Lq : ℕ := ⌈C * z ^ (29 : ℕ)⌉₊
  let bq : ℤ := if Even n then -1 else 1
  obtain ⟨q, hq_mem, _, hq_sieve⟩ :=
    hsieve z 1 Lq (A : ℤ) bq hzC (Nat.le_ceil _) (fun p hp hp3 _ => hA_odd p hp hp3)
  have hq_ge : 1 ≤ q := (mem_Ico.mp hq_mem).1
  have hq_leR : (q : ℝ) ≤ 2 * C * z ^ (29 : ℕ) := by
    have hqR : (q : ℝ) < 1 + (Lq : ℝ) := by exact_mod_cast (mem_Ico.mp hq_mem).2
    have hLq_lt : (Lq : ℝ) < C * z ^ (29 : ℕ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hz29 : (1 : ℝ) ≤ z ^ (29 : ℕ) := one_le_pow₀ (by linarith)
    nlinarith
  let m : ℕ := if Even n then A * q - 1 else A * q
  have hAq4 : 4 ≤ A * q := Nat.mul_le_mul hA_ge hq_ge
  have hm_ge3 : 3 ≤ m := by dsimp only [m]; split_ifs <;> omega
  have hm_leR : (m : ℝ) ≤ 4 * C * z ^ (30 : ℕ) := by
    have hAqR : ((A * q : ℕ) : ℝ) ≤ 4 * C * z ^ (30 : ℕ) := calc
      ((A * q : ℕ) : ℝ) = (A : ℝ) * (q : ℝ) := by push_cast; ring
      _ ≤ (2 * z) * (2 * C * z ^ (29 : ℕ)) := by gcongr
      _ = 4 * C * z ^ (30 : ℕ) := by ring
    dsimp only [m]; split_ifs
    · linarith [show ((A * q - 1 : ℕ) : ℝ) ≤ ((A * q : ℕ) : ℝ) by exact_mod_cast Nat.sub_le (A * q) 1]
    · exact hAqR
  have hodd_Aq : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z → ¬ p ∣ A * q := fun p hp hp3 hpz hdiv => by
    rcases hp.dvd_mul.mp hdiv with hpA | hpq
    · exact hA_odd p hp hp3 (Int.natCast_dvd_natCast.mpr hpA)
    · exact (hq_sieve p hp hp3 hpz).1 (Int.natCast_dvd_natCast.mpr hpq)
  have hm_nodvd : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z → ¬ p ∣ m := fun p hp hp3 hpz hpm => by
    dsimp only [m] at hpm; split_ifs at hpm with he
    · have hcast : ((A * q - 1 : ℕ) : ℤ) = (A : ℤ) * (q : ℤ) + bq := by simp [bq, he]; omega
      exact (hq_sieve p hp hp3 hpz).2 (hcast ▸ Int.natCast_dvd_natCast.mpr hpm)
    · exact hodd_Aq p hp hp3 hpz hpm
  have hm1_nodvd : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z → ¬ p ∣ m + 1 := fun p hp hp3 hpz hpm1 => by
    dsimp only [m] at hpm1; split_ifs at hpm1 with he
    · rw [Nat.sub_add_cancel (by omega)] at hpm1; exact hodd_Aq p hp hp3 hpz hpm1
    · have hcast : ((A * q + 1 : ℕ) : ℤ) = (A : ℤ) * (q : ℤ) + bq := by simp [bq, he]
      exact (hq_sieve p hp hp3 hpz).2 (hcast ▸ Int.natCast_dvd_natCast.mpr hpm1)
  let Xt : ℕ := ⌈(n : ℝ) / ((m : ℝ) + 1)⌉₊
  let Yt : ℕ := (n - 2) / m + 1
  have hdiff_ge : C * z ^ (29 : ℕ) ≤ (Yt : ℝ) - (Xt : ℝ) := by
    have hnz91 : (n : ℝ) = z ^ (91 : ℕ) / c ^ (91 : ℕ) := by
      have hz_pow : z ^ (91 : ℕ) = c ^ (91 : ℕ) * (n : ℝ) := by
        dsimp only [z]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 91)) 91, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hz_pow]; field_simp [hc_pos.ne']
    have hmm1_le : (m : ℝ) * ((m : ℝ) + 1) ≤ 20 * C ^ (2 : ℕ) * z ^ (60 : ℕ) := by
      have : (1 : ℝ) ≤ z ^ (30 : ℕ) := one_le_pow₀ (by linarith)
      have hm1_le : (m : ℝ) + 1 ≤ 5 * C * z ^ (30 : ℕ) := by nlinarith
      calc (m : ℝ) * ((m : ℝ) + 1) ≤ (4 * C * z ^ (30 : ℕ)) * (5 * C * z ^ (30 : ℕ)) := by gcongr
        _ = 20 * C ^ (2 : ℕ) * z ^ (60 : ℕ) := by ring
    have hc91_le : 20 * C ^ (2 : ℕ) * c ^ (91 : ℕ) ≤ 1 / (2 * C) := by
      have hc_le1 : c ≤ 1 := by dsimp only [c]; rw [div_le_one (by positivity)]; nlinarith
      have h1 : c ^ (91 : ℕ) ≤ c := by simpa using pow_le_pow_of_le_one hc_pos.le hc_le1 (by omega : 1 ≤ 91)
      calc 20 * C ^ (2 : ℕ) * c ^ (91 : ℕ) ≤ 20 * C ^ (2 : ℕ) * c := by gcongr
        _ = 1 / (2 * C) := by dsimp only [c]; field_simp; ring
    have hYt_gt : ((n : ℝ) - 2) / (m : ℝ) < (Yt : ℝ) := by
      have hdiv : n - 2 < m * Yt := by
        have := Nat.lt_div_mul_add (by omega : 0 < m) (a := n - 2); dsimp only [Yt]; linarith
      have hdivR : ((n - 2 : ℕ) : ℝ) < (m : ℝ) * (Yt : ℝ) := by exact_mod_cast hdiv
      have hn2R : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hn2]; norm_num
      rw [hn2R]; exact (div_lt_iff₀' (by positivity)).mpr hdivR
    have hXt_lt : (Xt : ℝ) < (n : ℝ) / ((m : ℝ) + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn_gap : 2 * C * z ^ (29 : ℕ) ≤ (n : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
      rw [hnz91, div_div, le_div_iff₀ (by positivity)]
      have hz89 : z ^ (89 : ℕ) ≤ z ^ (91 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
      calc 2 * C * z ^ (29 : ℕ) * (c ^ (91 : ℕ) * ((m : ℝ) * ((m : ℝ) + 1)))
          ≤ 2 * C * z ^ (29 : ℕ) * (c ^ (91 : ℕ) * (20 * C ^ (2 : ℕ) * z ^ (60 : ℕ))) := by gcongr
        _ = 2 * C * (20 * C ^ (2 : ℕ) * c ^ (91 : ℕ)) * z ^ (89 : ℕ) := by ring
        _ ≤ 2 * C * (1 / (2 * C)) * z ^ (91 : ℕ) := by gcongr
        _ = z ^ (91 : ℕ) := by field_simp
    have hsub_id : ((n : ℝ) - 2) / (m : ℝ) - ((n : ℝ) / ((m : ℝ) + 1) + 1) =
        (n : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) - 2 / (m : ℝ) - 1 := by
      have : (m : ℝ) ≠ 0 := by positivity
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have h2m : 2 / (m : ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)])
    have hCz29 : 3 ≤ C * z ^ (29 : ℕ) := by have : (1 : ℝ) ≤ z ^ (29 : ℕ) := one_le_pow₀ (by linarith); nlinarith
    linarith
  have hXY_le : Xt ≤ Yt := by
    have h0 : (0 : ℝ) ≤ C * z ^ (29 : ℕ) := by positivity
    have hpos : (0 : ℝ) ≤ (Yt : ℝ) - (Xt : ℝ) := by linarith
    exact_mod_cast sub_nonneg.mp hpos
  let Lt : ℕ := Yt - Xt
  have hLtR : C * z ^ (29 : ℕ) ≤ (Lt : ℝ) := by rw [show (Lt : ℝ) = (Yt : ℝ) - (Xt : ℝ) from Nat.cast_sub hXY_le]; linarith
  obtain ⟨t, ht_mem, ht_odd, ht_sieve⟩ :=
    hsieve z Xt Lt (-(m : ℤ)) (n : ℤ) hzC hLtR fun p hp hp3 hpz hdiv =>
      hm_nodvd p hp hp3 hpz (Int.natCast_dvd_natCast.mp (dvd_neg.mp hdiv))
  have ht_ge : Xt ≤ t := (mem_Ico.mp ht_mem).1
  have ht_lt : t < Yt := by rw [← Nat.add_sub_cancel' hXY_le]; exact (mem_Ico.mp ht_mem).2
  have hut : n - m * t ≤ t := by
    have h3 : (n : ℝ) ≤ (t : ℝ) * ((m : ℝ) + 1) :=
      (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans (show (Xt : ℝ) ≤ (t : ℝ) by exact_mod_cast ht_ge))
    have h3N : n ≤ (m + 1) * t := by exact_mod_cast (by linarith : (n : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ))
    have : n ≤ m * t + t := by linarith
    omega
  have hmt_le : m * t ≤ n - 2 := (Nat.mul_le_mul_left m (by omega : t ≤ (n - 2) / m)).trans (Nat.mul_div_le (n - 2) m)
  let u : ℕ := n - m * t
  have hn_eq : n = m * t + u := by omega
  let s : ℕ := ⌊z⌋₊ - 2
  have fac_ok : ∀ {x : ℕ}, x ≠ 0 → (¬ 2 ∣ x ∨ A ∣ x) →
      (∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z → ¬ p ∣ x) →
      ∀ p ∈ x.primeFactors, s + 2 ≤ p ^ x.factorization p := by
    intro x hx h2 hodd p hp_mem
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hpx := Nat.dvd_of_mem_primeFactors hp_mem
    by_cases hp2 : p = 2
    · subst hp2
      rcases h2 with hnot2 | hAx
      · exact (hnot2 hpx).elim
      · have hk_le : k ≤ x.factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp hAx
        have hAle : A ≤ 2 ^ x.factorization 2 := Nat.pow_le_pow_right (by omega) hk_le
        omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hzp : z < (p : ℝ) := by by_contra hle; push Not at hle; exact hodd p hp hp3 hle hpx
      have hfl_lt : ⌊z⌋₊ < p := by
        have : (⌊z⌋₊ : ℝ) < (p : ℝ) := (Nat.floor_le (by linarith)).trans_lt hzp
        exact_mod_cast this
      have hk1 : 1 ≤ x.factorization p := Nat.Prime.factorization_pos_of_dvd hp hx hpx
      have hpow : p ≤ p ^ x.factorization p := Nat.le_self_pow (by omega) p
      omega
  have hm_2 : ¬ 2 ∣ m ∨ A ∣ m := by
    dsimp only [m]; split_ifs
    · left; have : 2 ∣ A * q := dvd_mul_of_dvd_left h2A q; omega
    · right; exact dvd_mul_right A q
  have hm1_2 : ¬ 2 ∣ m + 1 ∨ A ∣ m + 1 := by
    dsimp only [m]; split_ifs
    · right; rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_right A q
    · left; have : 2 ∣ A * q := dvd_mul_of_dvd_left h2A q; omega
  have hu_odd : ¬ 2 ∣ u := by
    have h2Aq : 2 ∣ A * q := dvd_mul_of_dvd_left h2A q
    by_cases he : Even n
    · have hm_odd : ¬ 2 ∣ m := by dsimp only [m]; rw [if_pos he]; omega
      obtain ⟨r, hr⟩ := he; intro h2u
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp (show 2 ∣ m * t by omega) with h | h
      · exact hm_odd h
      · exact ht_odd h
    · have hm_even : 2 ∣ m := by dsimp only [m]; rw [if_neg he]; exact h2Aq
      intro h2u; exact he (even_iff_two_dvd.mpr (by rw [hn_eq]; exact dvd_add (dvd_mul_of_dvd_left hm_even t) h2u))
  have hm_oa : HasOA (s + 2) m :=
    hasOA_macNeish (by omega) fun p hp => by have := fac_ok (by omega) hm_2 hm_nodvd p hp; omega
  have hm1_oa : HasOA (s + 2) (m + 1) :=
    hasOA_macNeish (by omega) fun p hp => by have := fac_ok (by omega) hm1_2 hm1_nodvd p hp; omega
  have ht_oa : HasOA (s + 3) t :=
    hasOA_macNeish (by omega) (fac_ok (by omega) (Or.inl ht_odd)
      fun p hp hp3 hpz hpt => (ht_sieve p hp hp3 hpz).1 (Int.natCast_dvd_natCast.mpr hpt))
  have hu_oa : HasOA (s + 2) u :=
    hasOA_macNeish (by omega) fun p hp => by
      have := fac_ok (x := u) (by omega) (Or.inl hu_odd) (fun p hp hp3 hpz hpu => by
        have hcast : (u : ℤ) = -(m : ℤ) * (t : ℤ) + (n : ℤ) := by
          dsimp only [u]; zify [show m * t ≤ n by omega]; ring
        exact (ht_sieve p hp hp3 hpz).2 (hcast ▸ Int.natCast_dvd_natCast.mpr hpu)) p hp
      omega
  have hs_n : s ≤ maxMOLS n :=
    hasOA_to_maxMOLS hn2 (hn_eq ▸ hasOA_wilson hut ht_oa hm_oa hm1_oa hu_oa)
  have hs_lower : c / 2 * (n : ℝ) ^ ((1 : ℝ) / 91) ≤ (s : ℝ) := by
    have hs2R : (s : ℝ) + 2 = (⌊z⌋₊ : ℝ) := by exact_mod_cast (by omega : s + 2 = ⌊z⌋₊)
    have hfl_gt : z - 1 < (⌊z⌋₊ : ℝ) := Nat.sub_one_lt_floor z
    have h2' : c / 2 * (n : ℝ) ^ ((1 : ℝ) / 91) = z / 2 := by dsimp only [z]; ring
    linarith
  exact hs_lower.trans (by exact_mod_cast hs_n)

end Deduction

end OMAChowla724

theorem OMA.solution : type_of% @Erdos724.erdos_724.variants.chowla_erdos_straus :=
  OMAChowla724.chowla_erdos_straus_proof
