import OMAStatements.S_mo_283645
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Source: https://mathoverflow.net/questions/283645
Credit: @Midvoy

A face chain contains at most one original vertex. Send its vertex face to a
separate leaf and every other face to the center of a star.

For a map on the original fan, any two consecutive rim vertices avoiding the
apex image must have the same image: the three vertices span a triangle and
its image is contained in an edge. Divide the rim into disjoint blocks.
Either an entire block has a common image, or every block contributes a
different vertex to the fiber of the apex image.
-/

namespace OMA.S_mo_283645

private theorem chainToStar {P V : Type*} [PartialOrder P] (old : V → P)
    (h : ∀ v w, old v ≤ old w → v = w) :
    ∃ f : P → Option V, MapsToGraph (orderComplex P) (SimpleGraph.starGraph none) f ∧
      ∀ v, f (old v) = some v := by
  classical
  let f (p : P) : Option V := if hp : ∃ v, old v = p then some hp.choose else none
  have holds (v : V) : f (old v) = some v := by
    have hv : ∃ w, old w = old v := ⟨v, rfl⟩
    simpa [f, hv] using congrArg some (h hv.choose v hv.choose_spec.le)
  refine ⟨f, ?_, holds⟩
  intro s hs
  change s.Nonempty ∧ (∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) at hs
  by_cases hv : ∃ v, old v ∈ s
  · obtain ⟨v, hv⟩ := hv
    refine ⟨none, some v, Or.inr (SimpleGraph.starGraph_center_adj (by simp)), ?_⟩
    intro p hp
    by_cases ho : ∃ w, old w = p
    · obtain ⟨w, rfl⟩ := ho
      have eq : w = v := (hs.2 _ hp _ hv).elim (h w v) (fun le ↦ (h v w le).symm)
      exact Or.inr (eq ▸ holds v)
    · exact Or.inl (by simp [f, ho])
  · refine ⟨none, none, Or.inl rfl, ?_⟩
    intro p hp
    have ho : ¬∃ w, old w = p := fun ⟨w, hw⟩ ↦ hv ⟨w, hw ▸ hp⟩
    exact Or.inl (by simp [f, ho])

private theorem triangle_mem {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) :
    fanTriangle i j ∈ fanDisk n :=
  ⟨⟨none, by simp [fanTriangle]⟩, Or.inr ⟨i, j, h, fun _ hx ↦ hx⟩⟩

private theorem triangle_card {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) :
    (fanTriangle i j).card = 3 := by
  have hij : i ≠ j := fun he ↦ by subst j; omega
  exact Finset.card_triple_eq_three_iff.mpr ⟨by simp, by simp, by simpa using hij⟩

private theorem face_three {n : ℕ} {s : Finset (Option (Fin n))}
    (hs : s ∈ fanDisk n) (hc : s.card = 3) :
    ∃ i j : Fin n, i.val + 1 = j.val ∧ s = fanTriangle i j := by
  obtain small | ⟨i, j, h, sub⟩ := hs.2
  · omega
  · exact ⟨i, j, h, Finset.eq_of_subset_of_card_le sub (by rw [hc, triangle_card h])⟩

private theorem triangle_unique_rim {n : ℕ} {i j a b : Fin n}
    (hij : i.val + 1 = j.val) (hab : a.val + 1 = b.val)
    (hi : some i ∈ fanTriangle a b) (hj : some j ∈ fanTriangle a b) :
    fanTriangle a b = fanTriangle i j := by
  simp only [fanTriangle, Finset.mem_insert, Finset.mem_singleton,
    Option.some_ne_none, false_or, Option.some.injEq] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | omega

private theorem rim_edge {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) :
    ∃! s : Finset (Option (Fin n)),
      s ∈ fanDisk n ∧ s.card = 3 ∧ some i ∈ s ∧ some j ∈ s := by
  refine ⟨fanTriangle i j, ⟨triangle_mem h, triangle_card h, by simp [fanTriangle],
    by simp [fanTriangle]⟩, ?_⟩
  rintro s ⟨hs, hcard, hi, hj⟩
  obtain ⟨a, b, hab, rfl⟩ := face_three hs hcard
  exact triangle_unique_rim h hab hi hj

private theorem fan_boundary {n : ℕ} (hn : 2 ≤ n) (x : Option (Fin n)) :
    OnBoundary (fanDisk n) x := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  cases x with
  | none =>
    refine ⟨some z, by simp, fanTriangle z o,
      ⟨triangle_mem (i := z) (j := o) rfl, triangle_card (i := z) (j := o) rfl,
        by simp [fanTriangle], by simp [fanTriangle]⟩, ?_⟩
    rintro s ⟨hs, hc, _, hz⟩
    obtain ⟨a, b, h, rfl⟩ := face_three hs hc
    simp [fanTriangle] at hz
    rcases hz with eq | eq
    · have ha : a = z := eq.symm
      have hb : b = o := Fin.ext (by change b.val = 1; subst a; exact h.symm)
      rw [ha, hb]
    · have hzero : b.val = 0 := congrArg Fin.val eq.symm
      omega
  | some i =>
    by_cases hnxt : i.val + 1 < n
    · let j : Fin n := ⟨i.val+1, hnxt⟩
      have hij : i ≠ j := fun he ↦ by have := congrArg Fin.val he; dsimp [j] at this; omega
      exact ⟨some j, by simpa using hij, rim_edge (i := i) (j := j) rfl⟩
    · have hpos : 0 < i.val := by omega
      let j : Fin n := ⟨i.val-1, by omega⟩
      have hji : j.val + 1 = i.val := by dsimp [j]; omega
      have hij : i ≠ j := fun he ↦ by rw [he] at hji; omega
      obtain ⟨t, ⟨ht, hc, hj, hi⟩, uniq⟩ := rim_edge hji
      exact ⟨some j, by simpa using hij, t, ⟨ht, hc, hi, hj⟩,
        fun s ⟨hs, hsc, hsi, hsj⟩ ↦ uniq s ⟨hs, hsc, hsj, hsi⟩⟩

private theorem same_on_edge {n : ℕ} {W : Type*} {G : SimpleGraph W}
    {f : Option (Fin n) → W} (hf : MapsToGraph (fanDisk n) G f)
    {i j : Fin n} (h : i.val + 1 = j.val)
    (hi : f (some i) ≠ f none) (hj : f (some j) ≠ f none) :
    f (some i) = f (some j) := by
  obtain ⟨a, b, _, image⟩ := hf _ (triangle_mem h)
  have h0 := image none (by simp [fanTriangle])
  have h1 := image (some i) (by simp [fanTriangle])
  have h2 := image (some j) (by simp [fanTriangle])
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> grind

private theorem count_fiber {A W : Type*} [Finite A] {b : ℕ} (f : A → W)
    (e : Fin b → A) (he : Function.Injective e) {y : W} (hy : ∀ i, f (e i) = y) :
    b ≤ Nat.card {x // f x = y} := by
  let lift (i : Fin b) : {x // f x = y} := ⟨e i, hy i⟩
  simpa using Nat.card_le_card_of_injective lift (fun _ _ h ↦ he (congrArg Subtype.val h))

private theorem fan_obstruction (C : ℕ) (W : Type*) (G : SimpleGraph W)
    (f : Option (Fin ((C+2)*(C+2))) → W) (hf : MapsToGraph (fanDisk _) G f) :
    ∃ y, C < Nat.card {x // f x = y} := by
  classical
  let B := C+2
  let rim (r k : Fin B) := finProdFinEquiv (r,k)
  let g (r k : Fin B) := f (some (rim r k))
  have bpos : 0 < B := by dsimp [B]; omega
  let z : Fin B := ⟨0, bpos⟩
  by_cases hit : ∀ r, ∃ k, g r k = f none
  · choose k hk using hit
    have inj : Function.Injective (fun r ↦ some (rim r (k r))) := by
      intro r s hrs
      exact congrArg Prod.fst (finProdFinEquiv.injective (Option.some.inj hrs))
    have h := count_fiber f _ inj hk
    exact ⟨f none, lt_of_lt_of_le (by dsimp [B]; omega) h⟩
  · push Not at hit
    obtain ⟨r, hr⟩ := hit
    have const (k : Fin B) : g r k = g r z := by
      induction k using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have step : (rim r i.castSucc).val + 1 = (rim r i.succ).val := by
          change i.val + B * r.val + 1 = (i.val+1) + B*r.val
          omega
        exact (same_on_edge hf step (hr _) (hr _)).symm.trans ih
    have inj : Function.Injective (fun k ↦ some (rim r k)) := by
      intro i j h
      exact congrArg Prod.snd (finProdFinEquiv.injective (Option.some.inj h))
    have h := count_fiber f _ inj const
    exact ⟨g r z, lt_of_lt_of_le (by dsimp [B]; omega) h⟩

end OMA.S_mo_283645

open OMA.S_mo_283645 in
theorem OMA.solution : type_of% @OMA.S_mo_283645.main := by
  refine ⟨fun _ _ _ old h ↦ chainToStar old h, ?_, ?_⟩
  · intro V K
    apply chainToStar (vertexFace K)
    intro v w hvw
    exact Finset.singleton_subset_singleton.mp hvw
  · intro C
    exact ⟨fan_boundary (by have h := Nat.mul_le_mul (show 2 ≤ C+2 by omega)
                                              (show 2 ≤ C+2 by omega); omega),
      fan_obstruction C⟩
