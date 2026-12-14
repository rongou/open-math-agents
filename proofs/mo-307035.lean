import OMAStatements.S_mo_307035

open OMA.S_mo_307035

private noncomputable def orbitBase {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (p : PrimeOrbit φ π) : X :=
  Classical.choose p.property.1

private lemma orbitBase_spec {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (p : PrimeOrbit φ π) :
    p.val = Set.range (fun t => φ t (orbitBase p)) :=
  (Classical.choose_spec p.property.1).1

private lemma orbitBase_mem {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (h0 : ∀ x, φ 0 x = x) (p : PrimeOrbit φ π) :
    orbitBase p ∈ p.val := by
  rw [orbitBase_spec]
  exact ⟨0, h0 (orbitBase p)⟩

private lemma range_of_mem {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (p : PrimeOrbit φ π) {x : X} (hx : x ∈ p.val) :
    p.val = Set.range (fun t => φ t x) := by
  obtain ⟨a, ha⟩ : ∃ a, φ a (orbitBase p) = x := by
    rw [orbitBase_spec] at hx
    exact hx
  apply Set.Subset.antisymm
  · intro y hy
    rw [orbitBase_spec] at hy
    obtain ⟨t, rfl⟩ := hy
    refine ⟨t + -a, ?_⟩
    change φ (t + -a) x = φ t (orbitBase p)
    calc
      φ (t + -a) x = φ (t + -a) (φ a (orbitBase p)) := by rw [← ha]
      _ = φ ((t + -a) + a) (orbitBase p) := by rw [← hadd]
      _ = φ t (orbitBase p) := by
        have harg : (t + -a) + a = t := by ring
        rw [harg]
  · intro y hy
    rw [orbitBase_spec]
    obtain ⟨t, rfl⟩ := hy
    refine ⟨t + a, ?_⟩
    change φ (t + a) (orbitBase p) = φ t x
    rw [hadd]
    rw [ha]

private lemma prime_eq_of_mem {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (p q : PrimeOrbit φ π) {x : X} (hxp : x ∈ p.val) (hxq : x ∈ q.val) :
    p = q := by
  apply Subtype.ext
  rw [range_of_mem hadd p hxp, range_of_mem hadd q hxq]

private lemma eq_on_orbit {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    {w : X → ℕ} (hw : ∀ t x, w (φ t x) = w x) (p : PrimeOrbit φ π)
    {x y : X} (hx : x ∈ p.val) (hy : y ∈ p.val) :
    w x = w y := by
  have hrange : p.val = Set.range (fun t => φ t x) :=
    range_of_mem hadd p hx
  have hy' : y ∈ Set.range (fun t => φ t x) := by
    rw [← hrange]
    exact hy
  obtain ⟨t, rfl⟩ := hy'
  exact (hw t x).symm

private lemma passage_eq_of_mem {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (c : PrimeOrbit φ π →₀ ℕ) (p : PrimeOrbit φ π) {x : X}
    (hx : x ∈ p.val) :
    passage c x = c p := by
  classical
  unfold passage
  calc
    c.sum (fun q n => if x ∈ q.val then n else 0) =
        if x ∈ p.val then c p else 0 := by
      apply Finsupp.sum_eq_single p
      · intro q _hq hqp
        have hxq : x ∉ q.val := by
          intro hxq
          exact hqp (prime_eq_of_mem hadd q p hxq hx)
        simp [hxq]
      · intro _hp
        simp
    _ = c p := by simp [hx]

theorem OMA.solution : type_of% @OMA.S_mo_307035.main := by
  intro X M φ π h0 hadd w hw hS
  classical
  obtain ⟨S, hS⟩ := hS
  let c : PrimeOrbit φ π →₀ ℕ :=
    Finsupp.onFinset S (fun p => if p ∈ S then w (orbitBase p) else 0) (by
      intro p hp
      by_contra hpS
      simp [hpS] at hp)
  have hcoeff (p : PrimeOrbit φ π) :
      c p = if p ∈ S then w (orbitBase p) else 0 := by
    simp [c]
  have hc : ∀ x, passage c x = w x := by
    intro x
    by_cases h : ∃ p ∈ S, x ∈ p.val
    · obtain ⟨p, hpS, hxp⟩ := h
      calc
        passage c x = c p := passage_eq_of_mem hadd c p hxp
        _ = w (orbitBase p) := by rw [hcoeff, if_pos hpS]
        _ = w x := eq_on_orbit hadd hw p (orbitBase_mem h0 p) hxp
    · have hwx : w x = 0 := by
        by_contra hwx
        exact h (hS x hwx)
      rw [hwx]
      change c.support.sum (fun q => if x ∈ q.val then c q else 0) = 0
      apply Finset.sum_eq_zero
      intro q hq
      have hqS : q ∈ S := by
        by_contra hqS
        have hq0 : c q = 0 := by
          rw [hcoeff, if_neg hqS]
        exact (Finsupp.mem_support_iff.mp hq) hq0
      have hxq : x ∉ q.val := by
        intro hxq
        exact h ⟨q, hqS, hxq⟩
      simp [hxq]
  refine ⟨c, hc, ?_⟩
  intro d hd
  ext p
  calc
    d p = passage d (orbitBase p) :=
      (passage_eq_of_mem hadd d p (orbitBase_mem h0 p)).symm
    _ = w (orbitBase p) := hd _
    _ = passage c (orbitBase p) := (hc _).symm
    _ = c p := passage_eq_of_mem hadd c p (orbitBase_mem h0 p)
