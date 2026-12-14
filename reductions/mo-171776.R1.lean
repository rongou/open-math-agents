import OMAStatements.S_mo_171776

/-!
Reduction of two-relator products to three equal prime orders and to a fixed
number of pairwise distinct prime orders above a fixed cutoff.

Howie uses passage to prime-order quotients for one relator in Corollary 4.2
(https://doi.org/10.1016/S0022-4049(02)00042-7).
A common prime divisor on three factors gives a nontrivial elementary abelian
quotient, since two relators span at most two dimensions. Otherwise, replacing
each factor by a prime-order quotient retains at least half as many distinct
orders, and factors outside a chosen subfamily can be sent to the identity.
-/

namespace OMA.R_mo_171776_R1

open OMA.S_mo_171776

/-- Keep a subfamily of generators and replace each retained order by a divisor. -/
private theorem nontrivial_of_subfamily {n m : ℕ} {orders : Fin n → ℕ} {smaller : Fin m → ℕ}
    (e : Fin m ↪ Fin n) (hdiv : ∀ i, smaller i ∣ orders (e i))
    (r s : FreeGroup (Fin n)) :
    let drop : Fin n → FreeGroup (Fin m) := fun i =>
      if h : i ∈ Set.range e then FreeGroup.of (Classical.choose h) else 1
    Nontrivial (TwoRelatorProduct smaller (FreeGroup.lift drop r) (FreeGroup.lift drop s)) →
      Nontrivial (TwoRelatorProduct orders r s) := by
  classical
  let drop : Fin n → FreeGroup (Fin m) := fun i =>
    if h : i ∈ Set.range e then FreeGroup.of (Classical.choose h) else 1
  dsimp only
  intro hsmall
  change Nontrivial (TwoRelatorProduct smaller (FreeGroup.lift drop r) (FreeGroup.lift drop s))
    at hsmall
  let dest := TwoRelatorProduct smaller (FreeGroup.lift drop r) (FreeGroup.lift drop s)
  let proj : FreeGroup (Fin m) →* dest := PresentedGroup.mk _
  let g : Fin n → dest := proj ∘ drop
  have hlift : FreeGroup.lift g = proj.comp (FreeGroup.lift drop) := by
    apply DFunLike.ext
    intro w
    exact (FreeGroup.lift_unique _ (by intro i; simp [g])).symm
  have hpow (i : Fin m) : proj (FreeGroup.of i) ^ smaller i = 1 := by
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (Or.inl ⟨i, rfl⟩)
  have hrel : ∀ w ∈ (Set.range (fun i : Fin n => FreeGroup.of i ^ orders i) ∪ {r, s}),
      FreeGroup.lift g w = 1 := by
    rintro w (⟨i, rfl⟩ | hw)
    · rw [map_pow, FreeGroup.lift_apply_of]
      change proj (if h : i ∈ Set.range e then FreeGroup.of (Classical.choose h) else 1) ^
        orders i = 1
      by_cases hi : i ∈ Set.range e
      · obtain ⟨k, hk⟩ := hdiv (Classical.choose hi)
        have he : e (Classical.choose hi) = i := Classical.choose_spec hi
        have ho : orders i = smaller (Classical.choose hi) * k :=
          (congrArg orders he.symm).trans hk
        rw [dif_pos hi, ho, pow_mul, hpow, one_pow]
      · rw [dif_neg hi, map_one, one_pow]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · rw [hlift, MonoidHom.comp_apply]
        exact PresentedGroup.one_of_mem (Or.inr (Set.mem_insert _ _))
      · rw [hlift, MonoidHom.comp_apply]
        exact PresentedGroup.one_of_mem (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let φ : TwoRelatorProduct orders r s →* dest := PresentedGroup.toGroup hrel
  have hgen (j : Fin m) : φ (PresentedGroup.of (e j)) = PresentedGroup.of j := by
    have hj : e j ∈ Set.range e := ⟨j, rfl⟩
    have he : Classical.choose hj = j := e.injective (Classical.choose_spec hj)
    rw [PresentedGroup.toGroup.of]
    change proj (if h : e j ∈ Set.range e then FreeGroup.of (Classical.choose h) else 1) = _
    rw [dif_pos hj, he]
    rfl
  have hsurj : Function.Surjective φ := by
    intro y
    exact PresentedGroup.generated_by _ φ.range (fun j => ⟨_, hgen j⟩) y
  exact hsurj.nontrivial

private theorem card_prime_image {n : ℕ} (p : Fin n → ℕ)
    (hfiber : ∀ k, ((Finset.univ : Finset (Fin n)).filter (fun i => p i = k)).card ≤ 2) :
    n ≤ 2 * (Finset.univ.image p).card := by
  classical
  by_contra! h
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := p) (s := Finset.univ) (t := Finset.univ.image p)
    (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    (n := 2) (by simpa [Nat.mul_comm] using h)
  exact (not_lt_of_ge (hfiber k)) hk

/-- Three factors of the same prime order have a nontrivial two-relator quotient. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ r s : FreeGroup (Fin 3),
    Nontrivial (TwoRelatorProduct (fun _ => p) r s)

/-- It suffices to find a fixed number of pairwise distinct prime-order factors,
with the primes above a fixed cutoff, for which all pairs of relators work. -/
def H2 : Prop :=
  ∃ cutoff m : ℕ, ∀ orders : Fin m → ℕ,
    (∀ i, Nat.Prime (orders i)) → Function.Injective orders →
    (∀ i, cutoff < orders i) →
    ∀ r s : FreeGroup (Fin m), Nontrivial (TwoRelatorProduct orders r s)

theorem main : H1 → H2 → type_of% @OMA.S_mo_171776.main := by
  classical
  rintro hthree ⟨cutoff, m, hm⟩
  refine ⟨2 * (m + (cutoff + 1)), ?_⟩
  intro n hn orders horders r s
  choose p hprime hdiv using fun i => Nat.exists_prime_and_dvd (horders i)
  by_cases hfiber : ∃ k, 3 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => p i = k)).card
  · obtain ⟨k, hk⟩ := hfiber
    let I := (Finset.univ : Finset (Fin n)).filter (fun i => p i = k)
    obtain ⟨e⟩ : Nonempty (Fin 3 ↪ I) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; exact hk)
    have he (i : Fin 3) : p (e i).val = k := (Finset.mem_filter.mp (e i).property).2
    have hpk : k.Prime := he 0 ▸ hprime (e 0).val
    apply nontrivial_of_subfamily (e.trans ⟨Subtype.val, Subtype.val_injective⟩)
      (smaller := fun _ => k) (fun i => he i ▸ hdiv (e i).val) r s
    exact hthree k hpk _ _
  · have hcard := card_prime_image p (fun k => by
      have hk : ¬ 3 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => p i = k)).card :=
        fun h => hfiber ⟨k, h⟩
      omega)
    let P := (Finset.univ.image p).filter (fun k => cutoff < k)
    have hsmall : ((Finset.univ.image p).filter (fun k => ¬ cutoff < k)).card ≤ cutoff + 1 := by
      rw [← Finset.card_range (cutoff + 1)]
      apply Finset.card_le_card
      intro k hk
      exact Finset.mem_range.mpr (by have hh := (Finset.mem_filter.mp hk).2; omega)
    have hsum : P.card + ((Finset.univ.image p).filter (fun k => ¬ cutoff < k)).card =
        (Finset.univ.image p).card := Finset.card_filter_add_card_filter_not _
    have hP : m ≤ P.card := by omega
    obtain ⟨a⟩ : Nonempty (Fin m ↪ P) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hP)
    have ha (i : Fin m) : ∃ j, p j = (a i).val := by
      have hj := (Finset.mem_filter.mp (a i).property).1
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp hj
      exact ⟨j, he⟩
    choose j hj using ha
    let e : Fin m ↪ Fin n := ⟨j, fun x y h => a.injective (Subtype.ext (by
      rw [← hj x, ← hj y, h]))⟩
    apply nontrivial_of_subfamily e (smaller := fun i => (a i).val)
      (fun i => hj i ▸ hdiv (j i)) r s
    have prime (i : Fin m) : Nat.Prime (a i).val := hj i ▸ hprime (j i)
    have large (i : Fin m) : cutoff < (a i).val := (Finset.mem_filter.mp (a i).property).2
    exact hm (fun i => (a i).val) prime (Subtype.val_injective.comp a.injective) large _ _

end OMA.R_mo_171776_R1
