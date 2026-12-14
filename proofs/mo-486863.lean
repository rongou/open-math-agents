-- Upstream: statements/mo-486863.lean (declaration OMA.S_mo_486863.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_486863
import Mathlib

open OMA.S_mo_486863

namespace SB486863

lemma sq : ∀ {n : Nat} (f : Fin n → ℚ), sumFinQ f = ∑ i, f i
  | 0, f => by simp [sumFinQ]
  | n + 1, f => by rw [sumFinQ, sq, Fin.sum_univ_castSucc]

lemma dq {d : Nat} (u v : Vec d) : dotQ u v = ∑ j, u j * v j := sq _

lemma rc (q : ℚ) : ratCeil q = ⌈q⌉ := by
  unfold ratCeil
  rw [← Rat.num_neg_eq_neg_num, ← Rat.den_neg_eq_den, ← Rat.floor_def', Int.floor_neg, neg_neg]

lemma dneg {d : Nat} (R : RootSys d) (α : Fin R.numRoots) (v : Vec d) :
    dotQ (R.roots (R.negIdx α)) v = -dotQ (R.roots α) v := by
  simp only [dq, R.roots_neg, neg_mul, Finset.sum_neg_distrib]

lemma dadd {d : Nat} (R : RootSys d) {α β γ : Fin R.numRoots}
    (h : ∀ j, R.roots α j + R.roots β j = R.roots γ j) (v : Vec d) :
    dotQ (R.roots γ) v = dotQ (R.roots α) v + dotQ (R.roots β) v := by
  simp only [dq, ← h, add_mul, Finset.sum_add_distrib]

lemma dsub {d : Nat} (u x y : Vec d) : dotQ u (vecSub x y) = dotQ u x - dotQ u y := by
  simp only [dq, vecSub, mul_sub, Finset.sum_sub_distrib]

lemma J {d : Nat} (R : RootSys d) (x : Vec d) (f : Fin R.numRoots → ℚ) (α : Fin R.numRoots) :
    rootJump R x f α + rootJump R x f (R.negIdx α) =
      ⌈f α - dotQ (R.roots α) x⌉ + ⌈f (R.negIdx α) - -dotQ (R.roots α) x⌉ := by
  simp only [rootJump, rc, dneg]

lemma L1 (a b : ℚ) (h : 0 ≤ a + b) : 0 ≤ ⌈a⌉ + ⌈b⌉ := by
  have h1 := Int.le_ceil a; have h2 := Int.le_ceil b
  have : (0 : ℚ) ≤ ((⌈a⌉ + ⌈b⌉ : ℤ) : ℚ) := by push_cast; linarith
  exact_mod_cast this

lemma L2 (a b : ℚ) (h : 0 < a + b) : 0 < ⌈a⌉ + ⌈b⌉ := by
  have h1 := Int.le_ceil a; have h2 := Int.le_ceil b
  have : (0 : ℚ) < ((⌈a⌉ + ⌈b⌉ : ℤ) : ℚ) := by push_cast; linarith
  exact_mod_cast this

lemma L3 (a b : ℚ) (h : 0 ≤ a + b) (h2 : ⌈a⌉ + ⌈b⌉ = 0) : a + b = 0 ∧ ∃ m : ℤ, a = m := by
  have h1 := Int.le_ceil a; have h3 := Int.le_ceil b
  have e : ((⌈a⌉ : ℤ) : ℚ) + ((⌈b⌉ : ℤ) : ℚ) = 0 := by exact_mod_cast h2
  exact ⟨by linarith, ⌈a⌉, by linarith⟩

lemma L4 (m : ℤ) (b : ℚ) (hb : (m : ℚ) + b = 0) : ⌈(m : ℚ)⌉ + ⌈b⌉ = 0 := by
  rw [show b = ((-m : ℤ) : ℚ) by push_cast; linarith, Int.ceil_intCast, Int.ceil_intCast]
  ring

lemma additive {d : Nat} (R : RootSys d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ)
    (hc : IsConcave R f₀ f) (h1 : ∀ α, f (R.negIdx α) = -f α) :
    ∀ α β γ : Fin R.numRoots, (∀ j, R.roots α j + R.roots β j = R.roots γ j) →
      f γ = f α + f β := by
  intro α β γ h
  have h' : ∀ j, R.roots (R.negIdx α) j + R.roots (R.negIdx β) j = R.roots (R.negIdx γ) j :=
    fun j => by rw [R.roots_neg, R.roots_neg, R.roots_neg]; linarith [h j]
  have e1 := hc.2.2 _ _ _ h
  have e2 := hc.2.2 _ _ _ h'
  rw [h1, h1, h1] at e2
  linarith

lemma rep {d : Nat} (R : RootSys d) (f : Fin R.numRoots → ℚ)
    (h1 : ∀ α, f (R.negIdx α) = -f α)
    (hadd : ∀ α β γ : Fin R.numRoots, (∀ j, R.roots α j + R.roots β j = R.roots γ j) →
      f γ = f α + f β) :
    ∃ y : Vec d, ∀ α, f α = dotQ (R.roots α) y := by
  refine ⟨fun j => ∑ k, f (R.simple k) * R.coweight k j, fun α => ?_⟩
  have hg := R.generated α
  induction hg with
  | of_simple k =>
    have hk : ∀ l, dotQ (R.roots (R.simple k)) (R.coweight l) = if k = l then 1 else 0 :=
      R.simple_coweight_dual k
    simp only [dq] at hk ⊢
    rw [show (∑ j, R.roots (R.simple k) j * ∑ l, f (R.simple l) * R.coweight l j) =
        ∑ l, f (R.simple l) * ∑ j, R.roots (R.simple k) j * R.coweight l j by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring]
    simp only [hk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  | of_neg _ ih => rw [h1, ih, dneg]
  | of_add _ _ h ih1 ih2 => rw [dadd R h, ← ih1, ← ih2]; exact hadd _ _ _ h

end SB486863

open SB486863 in
theorem OMA.solution : type_of% @OMA.S_mo_486863.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d R x f₀ f
    refine ⟨fun hc α => ?_, ?_⟩
    · rw [J]; apply L1; have := hc.2.1 α; have := hc.1; linarith
    · constructor
      · rintro ⟨-, h⟩ α
        have e := h α
        rw [J] at e
        beta_reduce at e
        obtain ⟨-, m, hm⟩ := L3 _ _ (by linarith) e
        exact ⟨-m, by push_cast; linarith⟩
      · intro hh
        refine ⟨rfl, fun α => ?_⟩
        obtain ⟨m, hm⟩ := hh α
        rw [J]
        beta_reduce
        rw [show (0 : ℚ) - dotQ (R.roots α) x = ((-m : ℤ) : ℚ) by push_cast; linarith]
        apply L4; push_cast; linarith
  · intro d R x f₀ f hc
    have first : IsSpecialFiberReductive R x f₀ f ↔ f₀ = 0 ∧
        (∀ α, f (R.negIdx α) = -f α) ∧
        (∀ α, ∃ m : ℤ, f α - dotQ (R.roots α) x = m) := by
      constructor
      · rintro ⟨h0, h⟩
        have key : ∀ α, f α + f (R.negIdx α) = 0 ∧ ∃ m : ℤ, f α - dotQ (R.roots α) x = m := by
          intro α
          have e := h α; rw [J] at e
          have := L3 _ _ (by linarith [hc.2.1 α]) e
          exact ⟨by linarith [this.1], this.2⟩
        exact ⟨h0, fun α => by linarith [(key α).1], fun α => (key α).2⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨h0, fun α => ?_⟩
        obtain ⟨m, hm⟩ := h2 α
        rw [J, hm]; apply L4; rw [h1]; linarith
    refine ⟨first, ?_⟩
    rw [first]
    constructor
    · rintro ⟨h0, h1, h2⟩
      obtain ⟨y, hy⟩ := rep R f h1 (additive R f₀ f hc h1)
      refine ⟨h0, y, hy, fun α => ?_, fun α => ?_⟩
      · obtain ⟨m, hm⟩ := h2 α
        exact ⟨-m, by rw [dsub]; push_cast; linarith [hy α]⟩
      · simp only [rootJump]; congr 1; rw [dsub, hy α]; ring
    · rintro ⟨h0, y, hy, hh, -⟩
      refine ⟨h0, fun α => ?_, fun α => ?_⟩
      · rw [hy (R.negIdx α), hy α, dneg]
      · obtain ⟨m, hm⟩ := hh α
        rw [dsub] at hm
        exact ⟨-m, by push_cast; linarith [hy α]⟩
  · intro d R x y f₀ f hc
    unfold IsConcave at hc ⊢
    refine ⟨fun h0 => ⟨fun hn => ?_, ?_⟩, ⟨hc.1, fun α => ?_, fun α β γ h => ?_⟩, fun α => ?_⟩
    · have := hc.2.1 ⟨0, hn⟩; have := h0 ⟨0, hn⟩; linarith [hc.1]
    · exact additive R f₀ f hc (fun α => by linarith [h0 α])
    · beta_reduce; rw [dneg]; linarith [hc.2.1 α]
    · beta_reduce; rw [dadd R h]; linarith [hc.2.2 α β γ h]
    · simp only [rootJump]; congr 1; simp only [dq, vecAdd, mul_add, Finset.sum_add_distrib]; ring
  · intro d R x f₀ f
    refine ⟨fun h hr => by linarith [hr.1], fun hα hr => ?_⟩
    obtain ⟨α, hα⟩ := hα
    have e := hr.2 α
    rw [J] at e
    have := L2 _ _ (show 0 < f α - dotQ (R.roots α) x + (f (R.negIdx α) - -dotQ (R.roots α) x) by
      linarith)
    omega
