import OMAStatements.S_mo_136188

/-!
The free presentation uses all permutations of 32 letters and long positive blocks.
The construction adapts the Dec. 1, 2026 desk note by @lozeio and A. Muranov,
"On torsion-free groups with finite regular file bases", §4 and Proposition 5.1.
https://arxiv.org/abs/math/0504438
-/

namespace OMA.R_mo_136188_R1

open OMA.S_mo_136188

/-- The long-block presentation keeps the first two generators free.
The length condition leaves both end blocks nonempty after cyclic reduction. -/
def H1 : Prop :=
  ∀ m : Equiv.Perm (Fin 32) × FreeGroup (Fin 32) → ℕ,
    Function.Injective m →
    (∀ σ w, 100 * (w.toWord.length + 1) ≤ m (σ, w)) →
    let rels : Set (FreeGroup (Fin 32)) := Set.range (fun p =>
      (List.ofFn (fun i => FreeGroup.of (p.1 i) ^ m p)).prod * p.2⁻¹)
    Function.Injective ((PresentedGroup.mk rels).comp
      (FreeGroup.map (fun i : Fin 2 => Fin.castLE (by decide : 2 ≤ 32) i)))

/-- A group with a finite-index polycyclic subgroup cannot contain a rank-two free group. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G), H.FiniteIndex → Polycyclic H →
    ∀ f : FreeGroup (Fin 2) →* G, ¬ Function.Injective f

theorem main : H1 → H2 → type_of% @OMA.S_mo_136188.main := by
  intro hFree hPolycyclic
  classical
  obtain ⟨code, hcode⟩ := exists_injective_nat (Equiv.Perm (Fin 32) × FreeGroup (Fin 32))
  let m : Equiv.Perm (Fin 32) × FreeGroup (Fin 32) → ℕ := fun p =>
    100 * (Nat.pair (code p) p.2.toWord.length + 1)
  have hm : Function.Injective m := by
    intro p q h
    apply hcode
    have hpair : Nat.pair (code p) p.2.toWord.length =
        Nat.pair (code q) q.2.toWord.length := by
      dsimp [m] at h
      omega
    exact (Nat.pair_eq_pair.mp hpair).1
  have hlen (σ : Equiv.Perm (Fin 32)) (w : FreeGroup (Fin 32)) :
      100 * (w.toWord.length + 1) ≤ m (σ, w) := by
    exact Nat.mul_le_mul_left 100 (Nat.succ_le_succ (Nat.right_le_pair _ _))
  let rels : Set (FreeGroup (Fin 32)) := Set.range (fun p :
    Equiv.Perm (Fin 32) × FreeGroup (Fin 32) =>
      (List.ofFn (fun i => FreeGroup.of (p.1 i) ^ m p)).prod * p.2⁻¹)
  refine ⟨PresentedGroup rels, inferInstance, ?_, ?_, ?_⟩
  · exact Group.fg_of_surjective (PresentedGroup.mk_surjective rels)
  · refine ⟨32, PresentedGroup.of, ?_⟩
    intro σ x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels x
    refine ⟨fun _ => (m (σ, w) : ℤ), ?_⟩
    have rel_mem :
        (List.ofFn (fun i => FreeGroup.of (σ i) ^ m (σ, w))).prod * w⁻¹ ∈ rels := by
      set_option maxRecDepth 2048 in exact ⟨(σ, w), rfl⟩
    have eq_in_quotient := PresentedGroup.mk_eq_mk_of_mul_inv_mem rel_mem
    simpa only [MonoidHom.map_list_prod, List.map_ofFn, Function.comp_def, map_pow, zpow_natCast,
      PresentedGroup.of] using eq_in_quotient
  · rintro ⟨H, hIndex, hPoly⟩
    exact hPolycyclic (PresentedGroup rels) H hIndex hPoly _ (hFree m hm hlen)

end OMA.R_mo_136188_R1
