import OMAStatements.S_mo_245670
import Mathlib

open OMA.S_mo_245670

namespace OMA.P_mo_245670

lemma leftPerm {N : Nat} (G : FinGroup N) (g : Fin N) :
    Function.Bijective (G.mul g) := by
  have hl (h : Fin N) : G.mul (G.inv g) (G.mul g h) = h := by
    rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  have hr (h : Fin N) : G.mul g (G.mul (G.inv g) h) = h := by
    rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  exact ⟨fun a b h => by rw [← hl a, h, hl b], fun h => ⟨_, hr h⟩⟩

lemma rankOne (N : Nat) (G : FinGroup N) (eps : SignChar G) (f : Fin N → Int)
    (hf : IsCocycle1 eps f) :
    ((∀ g, eps.val g = 1) → ∀ g, f g = 0) ∧
    (∀ g, eps.val g = 1 → f g = 0) ∧
    (∀ g h, eps.val g = -1 → eps.val h = -1 → f g = f h) ∧
    (IsLocallyTrivial1 eps f → IsCoboundary1 eps f) := by
  have pos (g : Fin N) (hg : eps.val g = 1) : f g = 0 := by
    have hs := Fintype.sum_bijective (G.mul g) (leftPerm G g) (fun h => f g + f h) f
      (fun h => by rw [hf g h, hg, one_mul])
    rw [Finset.sum_add_distrib, Finset.sum_const] at hs
    have hz : (N : Int) * f g = 0 := by
      have hz : (Finset.univ : Finset (Fin N)).card • f g = 0 := by omega
      simpa [nsmul_eq_mul] using hz
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.ne_of_gt G.pos)
  have neg (g h : Fin N) (hg : eps.val g = -1) (hh : eps.val h = -1) : f g = f h := by
    have hz := pos (G.mul g h) (by rw [eps.map_mul, hg, hh]; decide)
    have hc := hf g h
    rw [hz, hg] at hc
    linarith
  refine ⟨fun h g => pos g (h g), pos, neg, ?_⟩
  intro hl
  by_cases ex : ∃ g, eps.val g = -1
  · obtain ⟨g, hg⟩ := ex
    obtain ⟨m, hm⟩ := hl g
    refine ⟨m, fun h => ?_⟩
    rcases eps.is_pm h with hh | hh
    · simp [pos h hh, hh]
    · rw [neg h g hh hg, hm, hg, hh]
  · exact ⟨0, fun g => by simp [pos g ((eps.is_pm g).resolve_right (fun h => ex ⟨g, h⟩))]⟩

lemma permInv {N n : Nat} {G : FinGroup N} (A : SignedPermAction G n)
    (g : Fin N) (i : Fin n) : A.perm g (A.perm (G.inv g) i) = i := by
  rw [← A.perm_mul, G.mul_inv, A.perm_one]

lemma signed (N n : Nat) (G : FinGroup N) (A : SignedPermAction G n)
    (f : Fin N → Fin n → Int) (hf : IsSignedCocycle A f)
    (hl : IsSignedLocallyTrivial A f) : IsSignedCoboundary A f := by
  classical
  let S : Setoid (Fin n) :=
    ⟨fun i j => ∃ g, A.perm g i = j,
     ⟨fun i => ⟨G.one, A.perm_one i⟩,
      fun {i j} ⟨g, hg⟩ => ⟨G.inv g, by
        rw [← hg, ← A.perm_mul, G.inv_mul, A.perm_one]⟩,
      fun {i j k} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨G.mul h g, by rw [A.perm_mul, hg, hh]⟩⟩⟩
  let q (i : Fin n) : Quotient S := Quotient.mk S i
  let r (i : Fin n) := (q i).out
  have reaches (i : Fin n) : ∃ g, A.perm g (r i) = i :=
    Quotient.exact (Quotient.out_eq (q i))
  choose t ht using reaches
  let T (g : Fin N) (i : Fin n) (x : Int) := A.sgn g i * x - f g i
  have comp (g h : Fin N) (i : Fin n) (x : Int) :
      T (G.mul g h) i x = T g i (T h (A.perm (G.inv g) i) x) := by
    have hc := hf g h i
    unfold signedAct at hc
    unfold T
    rw [A.sgn_mul, hc]
    ring
  have fixed (i : Fin n) : ∃ x, ∀ g, A.perm g i = i → T g i x = x := by
    have invFix (g : Fin N) (hg : A.perm g i = i) : A.perm (G.inv g) i = i := by
      conv_lhs => rw [← hg, ← A.perm_mul, G.inv_mul, A.perm_one]
    have value (g : Fin N) (hg : A.perm g i = i) :
        ∃ x, f g i = A.sgn g i * x - x := by
      obtain ⟨m, hm⟩ := hl g
      exact ⟨m i, by simpa [signedAct, invFix g hg] using hm i⟩
    have zero (g : Fin N) (hg : A.perm g i = i) (hp : A.sgn g i = 1) : f g i = 0 := by
      obtain ⟨x, hx⟩ := value g hg
      simpa [hp] using hx
    by_cases ex : ∃ k, A.perm k i = i ∧ A.sgn k i = -1
    · obtain ⟨k, hk, hn⟩ := ex
      obtain ⟨x, hx⟩ := value k hk
      refine ⟨x, fun g hg => ?_⟩
      rcases A.sgn_pm g i with hp | hp
      · simp [T, hp, zero g hg hp]
      · have hc := hf g k i
        rw [signedAct, invFix g hg, hp] at hc
        have hz := zero (G.mul g k) (by rw [A.perm_mul, hk, hg])
          (by rw [A.sgn_mul, invFix g hg, hp, hn]; decide)
        rw [hz] at hc
        unfold T
        rw [hp, hn] at *
        linarith
    · refine ⟨0, fun g hg => ?_⟩
      have hp := (A.sgn_pm g i).resolve_right (fun h => ex ⟨g, hg, h⟩)
      simp [T, zero g hg hp]
  choose x hx using fixed
  refine ⟨fun i => T (t i) i (x (r i)), fun g i => ?_⟩
  let j := A.perm (G.inv g) i
  have gj : A.perm g j = i := permInv A g i
  have rq : r j = r i := congrArg Quotient.out (show q j = q i from Quotient.sound ⟨g, gj⟩)
  let h := G.mul (G.inv (t i)) (G.mul g (t j))
  have ti : A.perm (G.inv (t i)) i = r i := by
    calc
      _ = A.perm (G.inv (t i)) (A.perm (t i) (r i)) := congrArg _ (ht i).symm
      _ = _ := by rw [← A.perm_mul, G.inv_mul, A.perm_one]
  have hf' : A.perm h (r i) = r i := by
    have hj := ht j
    rw [rq] at hj
    dsimp only [h]
    rw [A.perm_mul, A.perm_mul, hj, gj, ti]
  have ht' : G.mul (t i) h = G.mul g (t j) := by
    dsimp only [h]
    rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  have he := comp (t i) h i (x (r i))
  rw [ht', comp, ti, hx (r i) h hf'] at he
  change f g i = A.sgn g i * T (t j) j (x (r j)) - T (t i) i (x (r i))
  rw [rq]
  change T g i (T (t j) j (x (r i))) = T (t i) i (x (r i)) at he
  unfold T at he ⊢
  linarith

lemma specialLinear (N n : Nat) (G : FinGroup N) (P : PermAction G n)
    (f : Fin N → Fin n → Int) (hn : 1 ≤ n) (hf : IsSLCocycle P f)
    (hl : IsSLLocallyTrivial P f) : IsSLCoboundary P f := by
  choose w d hw using hl
  let F (g : Fin N) (i : Fin n) := f g i - d g
  let A : SignedPermAction G n :=
    ⟨P.perm, fun _ _ => 1, fun _ _ => Or.inl rfl, P.perm_one, P.perm_mul,
      fun _ => rfl, fun _ _ _ => by simp⟩
  have hloc (g : Fin N) (i : Fin n) : F g i = w g (P.perm (G.inv g) i) - w g i := by
    unfold F
    rw [hw g i]
    simp [permAct]
  have permSum (g : Fin N) (v : Fin n → Int) :
      (∑ i, v (P.perm (G.inv g) i)) = ∑ i, v i := by
    refine Fintype.sum_bijective (P.perm (G.inv g)) ?_ _ _ (fun _ => rfl)
    · have l (i : Fin n) : P.perm g (P.perm (G.inv g) i) = i := permInv A g i
      exact ⟨fun a b e => by rw [← l a, e, l b], fun i => ⟨P.perm g i, by
        rw [← P.perm_mul, G.inv_mul, P.perm_one]⟩⟩
  have sumZero (g : Fin N) : (∑ i, F g i) = 0 := by
    simp_rw [hloc]
    rw [Finset.sum_sub_distrib, permSum, sub_self]
  have hcoc : IsSignedCocycle A F := by
    intro g h i
    obtain ⟨c, hc⟩ := hf g h
    let b := d g + d h + c - d (G.mul g h)
    have eqn (j : Fin n) : F (G.mul g h) j = F g j + F h (P.perm (G.inv g) j) + b := by
      unfold F b
      rw [hc j]
      unfold permAct
      ring
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
      (fun j _ => eqn j)
    rw [sumZero, Finset.sum_add_distrib, Finset.sum_add_distrib, sumZero, permSum,
      sumZero, zero_add, zero_add, Finset.sum_const] at hs
    have hb : (n : Int) * b = 0 := by simpa [nsmul_eq_mul] using hs.symm
    have hz := (mul_eq_zero.mp hb).resolve_left (by exact_mod_cast Nat.ne_of_gt hn)
    simpa [hz, signedAct, A] using eqn i
  obtain ⟨m, hm⟩ := signed N n G A F hcoc
    (fun g => ⟨w g, fun i => by simpa [signedAct, A] using hloc g i⟩)
  refine ⟨m, fun g => ⟨d g, fun i => ?_⟩⟩
  have he := hm g i
  simp only [F, signedAct, A, one_mul] at he
  unfold permAct
  linarith

def v (i : Fin 4) : Int := if i.val < 2 then 1 else 0

def kf (g i : Fin 4) : Int := permAct kleinRegularAction g v i - v i

def loc (g i : Fin 4) : Int :=
  if g = 0 then 0 else v i - (if i = 0 ∨ i = g then 1 else 0)

def dbl (i : Fin 4) : Int := 2 * v i - 1

end OMA.P_mo_245670

open OMA.P_mo_245670

theorem OMA.solution : type_of% @OMA.S_mo_245670.main := by
  refine ⟨rankOne, signed, specialLinear, kf, ?_, ?_, ?_, ?_, dbl, ?_, ?_⟩
  · unfold InRootLattice4
    decide +kernel
  · decide +kernel
  · intro g
    have h : ∀ g, InRootLattice4 (loc g) ∧
        ∀ i, kf g i = permAct kleinRegularAction g (loc g) i - loc g i := by
      unfold InRootLattice4
      decide +kernel
    exact ⟨loc g, h g⟩
  · rintro ⟨m, hm, h⟩
    have h1 := h 1 0
    have h2 := h 2 0
    have h3 := h 3 0
    change 0 = m 1 - m 0 at h1
    change -1 = m 2 - m 0 at h2
    change -1 = m 3 - m 0 at h3
    change m 0 + m 1 + m 2 + m 3 = 0 at hm
    omega
  · unfold InRootLattice4
    decide +kernel
  · decide +kernel
