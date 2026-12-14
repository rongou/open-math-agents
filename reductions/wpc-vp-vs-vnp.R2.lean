import OMAStatements.S_wpc_vp_vs_vnp
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction of Valiant's Conjecture (VP vs VNP) to Canonical Algebraically Closed Fields

This reduction eliminates the quantification over arbitrary (possibly uncountable or
transcendental) fields `F : Type` and connects Valiant's conjecture directly to
`Matrix.permanent` in characteristic different from `2` and the directed Hamiltonian cycle
polynomial in characteristic `2`:

* `H1` (provable unconditionally): VNP membership of the `n × n` matrix permanent family
  over the prime fields `ℚ` and `ZMod p` (via Ryser's formula), together with VNP membership
  of the `(n + 1)`-vertex directed Hamiltonian cycle family over `ZMod 2`.
* `H2` (open): Valiant's permanent conjecture in characteristic `0`, over `AlgebraicClosure ℚ`.
* `H3` (open): Valiant's permanent conjecture in odd prime characteristic `p ≠ 2`, over
  `AlgebraicClosure (ZMod p)` (excluding `p = 2`, where `permanent = det` is in `VP`).
* `H4` (open): Valiant's conjecture in characteristic `2`, over `AlgebraicClosure (ZMod 2)`,
  stated for the directed Hamiltonian cycle family.

To combine `H1..H4` into `VP ≠ VNP` over every field `F : Type`, we prove two transfer
theorems in this file:
1. **Upward field-extension transfer of `IsVNP`** along the prime-subfield embedding
   `k →+* F` (`ℚ →+* F` in characteristic `0`, `ZMod p →+* F` in characteristic `p`).
2. **Downward Hilbert Nullstellensatz specialization of `IsVP`**: if a polynomial family
   with coefficients in a prime field `k` has circuits of size `s n` over an arbitrary
   field extension `F`, lifting the circuit scalars to indeterminates and applying Krull's
   theorem together with Mathlib's Weak Nullstellensatz
   (`MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal`) yields circuits of the exact
   same size `s n` over `AlgebraicClosure k`.
-/

namespace OMA.R_wpc_vp_vs_vnp_R2

open OMA.S_wpc_vp_vs_vnp
open scoped Classical

lemma totalDegree_map_le {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  apply Finset.sup_mono
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
  rw [MvPolynomial.mem_support_iff]
  intro hc
  exact hm (by rw [hc, map_zero])

lemma totalDegree_map_eq {k F σ : Type*} [Field k] [Field F]
    (φ : k →+* F) (p : MvPolynomial σ k) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  apply le_antisymm (totalDegree_map_le φ p)
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  apply Finset.sup_mono
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  exact fun h => hm (φ.injective (by rw [h, map_zero]))

lemma pfamily_map {k F : Type*} [Field k] [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]
    (φ : k →+* F) {p : Family k σ} (hp : PFamily p) :
    PFamily (fun n => MvPolynomial.map φ (p n)) := by
  refine ⟨hp.1, ?_⟩
  obtain ⟨A, d, N, hN⟩ := hp.2
  exact ⟨A, d, N, fun n hn => (totalDegree_map_le φ (p n)).trans (hN n hn)⟩

lemma pfamily_transfer {k F K : Type*} [Field k] [Field F] [Field K]
    {σ : ℕ → Type} [∀ n, Fintype (σ n)] (φ : k →+* F) (ψ : k →+* K)
    {p₀ : Family k σ} (hp : PFamily (fun n => MvPolynomial.map φ (p₀ n))) :
    PFamily (fun n => MvPolynomial.map ψ (p₀ n)) := by
  refine ⟨hp.1, ?_⟩
  obtain ⟨A, d, N, hN⟩ := hp.2
  refine ⟨A, d, N, fun n hn => ?_⟩
  dsimp only at hN ⊢
  rw [totalDegree_map_eq ψ (p₀ n), ← totalDegree_map_eq φ (p₀ n)]
  exact hN n hn

lemma computes_map {k F σ : Type*} [Field k] [Field F] (φ : k →+* F)
    {s : ℕ} {p : MvPolynomial σ k} (h : Computes s p) :
    Computes s (MvPolynomial.map φ p) := by
  obtain ⟨v, hout, hgates⟩ := h
  refine ⟨fun i => MvPolynomial.map φ (v i), ?_⟩
  dsimp only at hout hgates ⊢
  have hav : ∀ (m : ℕ) (x : MvPolynomial σ k),
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : k, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < m ∧ v j = x) →
      ((∃ j : σ, MvPolynomial.X j = MvPolynomial.map φ x) ∨
        (∃ a : F, MvPolynomial.C a = MvPolynomial.map φ x) ∨
        ∃ j : Fin s, j.val < m ∧ MvPolynomial.map φ (v j) = MvPolynomial.map φ x) := by
    intro m x hx
    rcases hx with ⟨j, rfl⟩ | ⟨a, rfl⟩ | ⟨j, hlt, rfl⟩
    · exact Or.inl ⟨j, by rw [MvPolynomial.map_X]⟩
    · exact Or.inr (Or.inl ⟨φ a, by rw [MvPolynomial.map_C]⟩)
    · exact Or.inr (Or.inr ⟨j, hlt, rfl⟩)
  refine ⟨hav s p hout, fun i => ?_⟩
  obtain ⟨a, b, ha, hb, hop⟩ := hgates i
  refine ⟨MvPolynomial.map φ a, MvPolynomial.map φ b, hav i.val a ha, hav i.val b hb, ?_⟩
  rcases hop with h1 | h2 | h3
  · exact Or.inl (by rw [h1, map_add])
  · exact Or.inr (Or.inl (by rw [h2, map_sub]))
  · exact Or.inr (Or.inr (by rw [h3, map_mul]))

lemma isVP_map {k F : Type*} [Field k] [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]
    (φ : k →+* F) {p : Family k σ} (hp : IsVP p) :
    IsVP (fun n => MvPolynomial.map φ (p n)) := by
  obtain ⟨hpf, s, hs, hc⟩ := hp
  exact ⟨pfamily_map φ hpf, s, hs, fun n => computes_map φ (hc n)⟩

lemma map_eval_witness {k F σ W : Type*} [Field k] [Field F]
    (φ : k →+* F) (y : W → Bool) (q : MvPolynomial (σ ⊕ W) k) :
    MvPolynomial.map φ
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0))) q) =
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0)))
      (MvPolynomial.map φ q) := by
  change (MvPolynomial.map φ).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0)))) q =
    ((MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0)))).comp
      (MvPolynomial.map φ)) q
  congr 1
  apply MvPolynomial.ringHom_ext'
  · ext a
    simp
  · intro x
    cases x with
    | inl j => simp
    | inr i =>
      cases y i <;> simp

lemma isVNP_map {k F : Type*} [Field k] [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]
    (φ : k →+* F) {p : Family k σ} (hp : IsVNP p) :
    IsVNP (fun n => MvPolynomial.map φ (p n)) := by
  obtain ⟨hpf, W, instW, g, hW, hg, hsum⟩ := hp
  let _ := instW
  refine ⟨pfamily_map φ hpf, W, instW, fun n => MvPolynomial.map φ (g n),
    hW, isVP_map φ hg, fun n => ?_⟩
  dsimp only
  rw [hsum n, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact map_eval_witness φ y (g n)

/-- Hilbert's Weak Nullstellensatz specialization of exact arithmetic circuits:
if a polynomial `p₀` with coefficients in a field `k` has a circuit of `s` gates over an
arbitrary field `F` receiving `k` via `φ : k →+* F`, then `p₀` also has a circuit of `s`
gates over every algebraically closed `k`-algebra field `K`. -/
lemma computes_specialize {k F K σ : Type*} [Field k] [Field F] [Field K]
    [Algebra k K] [IsAlgClosed K] (φ : k →+* F) {s : ℕ} {p₀ : MvPolynomial σ k}
    (h : Computes s (MvPolynomial.map φ p₀)) :
    Computes s (MvPolynomial.map (algebraMap k K) p₀) := by
  obtain ⟨v, hout, hgates⟩ := h
  dsimp only at hout hgates
  let aF : Fin s → MvPolynomial σ F := fun i => (hgates i).choose
  let bF : Fin s → MvPolynomial σ F := fun i => (hgates i).choose_spec.choose
  have haF : ∀ i : Fin s,
      (∃ j : σ, MvPolynomial.X j = aF i) ∨
      (∃ c : F, MvPolynomial.C c = aF i) ∨
      ∃ j : Fin s, j.val < i.val ∧ v j = aF i :=
    fun i => (hgates i).choose_spec.choose_spec.1
  have hbF : ∀ i : Fin s,
      (∃ j : σ, MvPolynomial.X j = bF i) ∨
      (∃ c : F, MvPolynomial.C c = bF i) ∨
      ∃ j : Fin s, j.val < i.val ∧ v j = bF i :=
    fun i => (hgates i).choose_spec.choose_spec.2.1
  have hopF : ∀ i : Fin s,
      v i = aF i + bF i ∨ v i = aF i - bF i ∨ v i = aF i * bF i :=
    fun i => (hgates i).choose_spec.choose_spec.2.2
  let α : (Fin s × Bool) ⊕ Unit → F := Sum.elim
    (fun q => if q.2 then
      (if hc : ∃ c : F, MvPolynomial.C c = bF q.1 then hc.choose else 0)
    else
      (if hc : ∃ c : F, MvPolynomial.C c = aF q.1 then hc.choose else 0))
    (fun _ => if hc : ∃ c : F, MvPolynomial.C c = MvPolynomial.map φ p₀ then hc.choose else 0)
  let ψ : MvPolynomial ((Fin s × Bool) ⊕ Unit) k →+* F := MvPolynomial.eval₂Hom φ α
  have hV_ind : ∀ m : ℕ,
      ∃ V : Fin s → MvPolynomial σ (MvPolynomial ((Fin s × Bool) ⊕ Unit) k),
        (∀ i : Fin s, i.val < m → MvPolynomial.map ψ (V i) = v i) ∧
        (∀ (θ : MvPolynomial ((Fin s × Bool) ⊕ Unit) k →+* K) (i : Fin s), i.val < m →
          ∃ a b : MvPolynomial σ K,
            ((∃ j : σ, MvPolynomial.X j = a) ∨ (∃ c : K, MvPolynomial.C c = a) ∨
              ∃ j : Fin s, j.val < i.val ∧ MvPolynomial.map θ (V j) = a) ∧
            ((∃ j : σ, MvPolynomial.X j = b) ∨ (∃ c : K, MvPolynomial.C c = b) ∨
              ∃ j : Fin s, j.val < i.val ∧ MvPolynomial.map θ (V j) = b) ∧
            (MvPolynomial.map θ (V i) = a + b ∨
             MvPolynomial.map θ (V i) = a - b ∨
             MvPolynomial.map θ (V i) = a * b)) := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun _ => 0, fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨V, hV_eq, hV_gate⟩ := ih
      by_cases hm : m < s
      · let i₀ : Fin s := ⟨m, hm⟩
        have hA : ∃ A : MvPolynomial σ (MvPolynomial ((Fin s × Bool) ⊕ Unit) k),
            MvPolynomial.map ψ A = aF i₀ ∧
            ∀ θ : MvPolynomial ((Fin s × Bool) ⊕ Unit) k →+* K,
              (∃ j : σ, MvPolynomial.X j = MvPolynomial.map θ A) ∨
              (∃ c : K, MvPolynomial.C c = MvPolynomial.map θ A) ∨
              ∃ j : Fin s, j.val < m ∧ MvPolynomial.map θ (V j) = MvPolynomial.map θ A := by
          rcases haF i₀ with ⟨j, hj⟩ | hc | ⟨j, hj_lt, hj⟩
          · exact ⟨MvPolynomial.X j, by rw [MvPolynomial.map_X, hj],
              fun _ => Or.inl ⟨j, by rw [MvPolynomial.map_X]⟩⟩
          · refine ⟨MvPolynomial.C (MvPolynomial.X (Sum.inl (i₀, false))), ?_,
              fun θ => Or.inr (Or.inl ⟨θ (MvPolynomial.X (Sum.inl (i₀, false))),
                by rw [MvPolynomial.map_C]⟩)⟩
            rw [MvPolynomial.map_C]
            have hψ : ψ (MvPolynomial.X (Sum.inl (i₀, false))) = hc.choose := by
              simp [ψ, α, dif_pos hc]
            rw [hψ, hc.choose_spec]
          · exact ⟨V j, by rw [hV_eq j hj_lt, hj], fun _ => Or.inr (Or.inr ⟨j, hj_lt, rfl⟩)⟩
        have hB : ∃ B : MvPolynomial σ (MvPolynomial ((Fin s × Bool) ⊕ Unit) k),
            MvPolynomial.map ψ B = bF i₀ ∧
            ∀ θ : MvPolynomial ((Fin s × Bool) ⊕ Unit) k →+* K,
              (∃ j : σ, MvPolynomial.X j = MvPolynomial.map θ B) ∨
              (∃ c : K, MvPolynomial.C c = MvPolynomial.map θ B) ∨
              ∃ j : Fin s, j.val < m ∧ MvPolynomial.map θ (V j) = MvPolynomial.map θ B := by
          rcases hbF i₀ with ⟨j, hj⟩ | hc | ⟨j, hj_lt, hj⟩
          · exact ⟨MvPolynomial.X j, by rw [MvPolynomial.map_X, hj],
              fun _ => Or.inl ⟨j, by rw [MvPolynomial.map_X]⟩⟩
          · refine ⟨MvPolynomial.C (MvPolynomial.X (Sum.inl (i₀, true))), ?_,
              fun θ => Or.inr (Or.inl ⟨θ (MvPolynomial.X (Sum.inl (i₀, true))),
                by rw [MvPolynomial.map_C]⟩)⟩
            rw [MvPolynomial.map_C]
            have hψ : ψ (MvPolynomial.X (Sum.inl (i₀, true))) = hc.choose := by
              simp [ψ, α, dif_pos hc]
            rw [hψ, hc.choose_spec]
          · exact ⟨V j, by rw [hV_eq j hj_lt, hj], fun _ => Or.inr (Or.inr ⟨j, hj_lt, rfl⟩)⟩
        obtain ⟨A, hA_eq, hA_av⟩ := hA
        obtain ⟨B, hB_eq, hB_av⟩ := hB
        have hC : ∃ Cg : MvPolynomial σ (MvPolynomial ((Fin s × Bool) ⊕ Unit) k),
            MvPolynomial.map ψ Cg = v i₀ ∧
            ∀ θ : MvPolynomial ((Fin s × Bool) ⊕ Unit) k →+* K,
              MvPolynomial.map θ Cg = MvPolynomial.map θ A + MvPolynomial.map θ B ∨
              MvPolynomial.map θ Cg = MvPolynomial.map θ A - MvPolynomial.map θ B ∨
              MvPolynomial.map θ Cg = MvPolynomial.map θ A * MvPolynomial.map θ B := by
          rcases hopF i₀ with h1 | h2 | h3
          · exact ⟨A + B, by rw [map_add, hA_eq, hB_eq, h1],
              fun _ => Or.inl (by rw [map_add])⟩
          · exact ⟨A - B, by rw [map_sub, hA_eq, hB_eq, h2],
              fun _ => Or.inr (Or.inl (by rw [map_sub]))⟩
          · exact ⟨A * B, by rw [map_mul, hA_eq, hB_eq, h3],
              fun _ => Or.inr (Or.inr (by rw [map_mul]))⟩
        obtain ⟨Cg, hCg_eq, hCg_op⟩ := hC
        let V' : Fin s → MvPolynomial σ (MvPolynomial ((Fin s × Bool) ⊕ Unit) k) :=
          fun j => if j = i₀ then Cg else V j
        have hV'_lt : ∀ j : Fin s, j.val < m → V' j = V j := by
          intro j hj
          exact if_neg (by intro heq; rw [heq] at hj; exact Nat.lt_irrefl m hj)
        refine ⟨V', ?_, ?_⟩
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · rw [hV'_lt i hlt, hV_eq i hlt]
          · have hi0 : i = i₀ := Fin.ext heq
            subst hi0
            simpa [V'] using hCg_eq
        · intro θ i hi
          have hconv : ∀ x : MvPolynomial σ K,
              ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ c : K, MvPolynomial.C c = x) ∨
                ∃ j : Fin s, j.val < i.val ∧ MvPolynomial.map θ (V j) = x) →
              i.val ≤ m →
              ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ c : K, MvPolynomial.C c = x) ∨
                ∃ j : Fin s, j.val < i.val ∧ MvPolynomial.map θ (V' j) = x) := by
            intro x hx him
            rcases hx with h1 | h2 | ⟨j, hj_lt, hj_eq⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨j, hj_lt, by rw [hV'_lt j (lt_of_lt_of_le hj_lt him), hj_eq]⟩)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · obtain ⟨a, b, ha, hb, hop⟩ := hV_gate θ i hlt
            refine ⟨a, b, hconv a ha (le_of_lt hlt), hconv b hb (le_of_lt hlt), ?_⟩
            rwa [hV'_lt i hlt]
          · have hi0 : i = i₀ := Fin.ext heq
            subst hi0
            refine ⟨MvPolynomial.map θ A, MvPolynomial.map θ B,
              hconv _ (hA_av θ) le_rfl, hconv _ (hB_av θ) le_rfl, ?_⟩
            simpa [V'] using hCg_op θ
      · have hle : ∀ i : Fin s, i.val < m := fun i => lt_of_lt_of_le i.isLt (not_lt.mp hm)
        exact ⟨V, fun i _ => hV_eq i (hle i), fun θ i _ => hV_gate θ i (hle i)⟩
  obtain ⟨V, hV_eq, hV_gate⟩ := hV_ind s
  have hOut : ∃ V_out : MvPolynomial σ (MvPolynomial ((Fin s × Bool) ⊕ Unit) k),
      MvPolynomial.map ψ V_out = MvPolynomial.map φ p₀ ∧
      ∀ θ : MvPolynomial ((Fin s × Bool) ⊕ Unit) k →+* K,
        (∃ j : σ, MvPolynomial.X j = MvPolynomial.map θ V_out) ∨
        (∃ c : K, MvPolynomial.C c = MvPolynomial.map θ V_out) ∨
        ∃ j : Fin s, j.val < s ∧ MvPolynomial.map θ (V j) = MvPolynomial.map θ V_out := by
    rcases hout with ⟨j, hj⟩ | hc | ⟨j, hj_lt, hj⟩
    · exact ⟨MvPolynomial.X j, by rw [MvPolynomial.map_X, hj],
        fun _ => Or.inl ⟨j, by rw [MvPolynomial.map_X]⟩⟩
    · refine ⟨MvPolynomial.C (MvPolynomial.X (Sum.inr ())), ?_,
        fun θ => Or.inr (Or.inl ⟨θ (MvPolynomial.X (Sum.inr ())),
          by rw [MvPolynomial.map_C]⟩)⟩
      rw [MvPolynomial.map_C]
      have hψ : ψ (MvPolynomial.X (Sum.inr ())) = hc.choose := by
        simp [ψ, α, dif_pos hc]
      rw [hψ, hc.choose_spec]
    · exact ⟨V j, by rw [hV_eq j hj_lt, hj], fun _ => Or.inr (Or.inr ⟨j, hj_lt, rfl⟩)⟩
  obtain ⟨V_out, hOut_eq, hOut_av⟩ := hOut
  obtain ⟨M, hM, hker⟩ := Ideal.exists_le_maximal (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
  let θ : MvPolynomial ((Fin s × Bool) ⊕ Unit) k →+* K := (MvPolynomial.aeval x).toRingHom
  have hspec : MvPolynomial.map θ V_out = MvPolynomial.map (algebraMap k K) p₀ := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    let q : MvPolynomial ((Fin s × Bool) ⊕ Unit) k :=
      MvPolynomial.coeff m V_out - MvPolynomial.C (MvPolynomial.coeff m p₀)
    have hq_ker : q ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker]
      simp only [q, map_sub, ψ, MvPolynomial.eval₂Hom_C]
      have hm_eq := congr_arg (MvPolynomial.coeff m) hOut_eq
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hm_eq
      exact sub_eq_zero.mpr hm_eq
    have hq_van : q ∈ MvPolynomial.vanishingIdeal k {x} := hx ▸ hker hq_ker
    have hq_zero : MvPolynomial.aeval x q = 0 :=
      (MvPolynomial.mem_vanishingIdeal_singleton_iff x q).mp hq_van
    simp only [q, map_sub, MvPolynomial.aeval_C] at hq_zero
    exact sub_eq_zero.mp hq_zero
  refine ⟨fun i => MvPolynomial.map θ (V i), ?_⟩
  dsimp only
  rw [← hspec]
  exact ⟨hOut_av θ, fun i => hV_gate θ i i.isLt⟩

lemma isVP_specialize {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k K] [IsAlgClosed K] {σ : ℕ → Type} [∀ n, Fintype (σ n)]
    (φ : k →+* F) {p₀ : Family k σ}
    (hp : IsVP (fun n => MvPolynomial.map φ (p₀ n))) :
    IsVP (fun n => MvPolynomial.map (algebraMap k K) (p₀ n)) := by
  obtain ⟨hpf, s, hs, hc⟩ := hp
  exact ⟨pfamily_transfer φ (algebraMap k K) hpf, s, hs,
    fun n => computes_specialize φ (hc n)⟩

lemma map_permanent_mvPolynomialX {R S m : Type*} [CommSemiring R] [CommSemiring S]
    [DecidableEq m] [Fintype m] (φ : R →+* S) :
    MvPolynomial.map φ (Matrix.mvPolynomialX m m R).permanent =
      (Matrix.mvPolynomialX m m S).permanent := by
  simp [Matrix.permanent, Matrix.mvPolynomialX, map_sum, map_prod]

lemma map_hc_family {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (n : ℕ) :
    MvPolynomial.map φ
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π.IsCycleOn Set.univ),
        ∏ i : Fin (n + 1),
          (MvPolynomial.X (i, π i) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) R)) =
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π.IsCycleOn Set.univ),
      ∏ i : Fin (n + 1),
        (MvPolynomial.X (i, π i) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) S) := by
  simp [map_sum, map_prod]

def H1 : Prop :=
  IsVNP (σ := fun n => Fin n × Fin n)
    (fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) ℚ).permanent) ∧
  (∀ (p : ℕ) [Fact p.Prime],
    IsVNP (σ := fun n => Fin n × Fin n)
      (fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) (ZMod p)).permanent)) ∧
  IsVNP (σ := fun n => Fin (n + 1) × Fin (n + 1)) (fun n =>
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π.IsCycleOn Set.univ),
      ∏ i : Fin (n + 1),
        (MvPolynomial.X (i, π i) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) (ZMod 2)))

def H2 : Prop :=
  ¬ IsVP (σ := fun n => Fin n × Fin n)
    (fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) (AlgebraicClosure ℚ)).permanent)

def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ¬ IsVP (σ := fun n => Fin n × Fin n)
      (fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) (AlgebraicClosure (ZMod p))).permanent)

def H4 : Prop :=
  ¬ IsVP (σ := fun n => Fin (n + 1) × Fin (n + 1)) (fun n =>
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π.IsCycleOn Set.univ),
      ∏ i : Fin (n + 1),
        (MvPolynomial.X (i, π i) :
          MvPolynomial (Fin (n + 1) × Fin (n + 1)) (AlgebraicClosure (ZMod 2))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_vp_vs_vnp.main := by
  intro ⟨hperm_rat, hperm_mod, hhc_two⟩ hnot_rat hnot_odd hnot_two F instF
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hzero
  · by_cases hp2 : ringChar F = 2
    · have : CharP F 2 := hp2 ▸ (inferInstance : CharP F (ringChar F))
      let φ : ZMod 2 →+* F := ZMod.castHom dvd_rfl F
      refine ⟨fun n => Fin (n + 1) × Fin (n + 1), fun _ => inferInstance,
        fun n =>
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π.IsCycleOn Set.univ),
            ∏ i : Fin (n + 1),
              (MvPolynomial.X (i, π i) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) F),
        ?_, ?_⟩
      · have hv := isVNP_map φ hhc_two
        simpa only [map_hc_family] using hv
      · intro hvp
        have hvp' : IsVP (σ := fun n => Fin (n + 1) × Fin (n + 1))
            (fun n => MvPolynomial.map φ
              (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π.IsCycleOn Set.univ),
                ∏ i : Fin (n + 1),
                  (MvPolynomial.X (i, π i) :
                    MvPolynomial (Fin (n + 1) × Fin (n + 1)) (ZMod 2)))) := by
          simpa only [map_hc_family] using hvp
        have hspec := isVP_specialize (K := AlgebraicClosure (ZMod 2)) φ hvp'
        simp only [map_hc_family] at hspec
        exact hnot_two hspec
    · let p := ringChar F
      have : Fact p.Prime := ⟨hp⟩
      have : CharP F p := inferInstance
      let φ : ZMod p →+* F := ZMod.castHom dvd_rfl F
      refine ⟨fun n => Fin n × Fin n, fun _ => inferInstance,
        fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) F).permanent, ?_, ?_⟩
      · have hv := isVNP_map φ (hperm_mod p)
        simpa only [map_permanent_mvPolynomialX] using hv
      · intro hvp
        have hvp' : IsVP (σ := fun n => Fin n × Fin n)
            (fun n => MvPolynomial.map φ
              (Matrix.mvPolynomialX (Fin n) (Fin n) (ZMod p)).permanent) := by
          simpa only [map_permanent_mvPolynomialX] using hvp
        have hspec := isVP_specialize (K := AlgebraicClosure (ZMod p)) φ hvp'
        simp only [map_permanent_mvPolynomialX] at hspec
        exact hnot_odd p hp2 hspec
  · have : CharP F 0 := hzero ▸ (inferInstance : CharP F (ringChar F))
    have : CharZero F := CharP.charP_to_charZero F
    let φ : ℚ →+* F := Rat.castHom F
    refine ⟨fun n => Fin n × Fin n, fun _ => inferInstance,
      fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) F).permanent, ?_, ?_⟩
    · have hv := isVNP_map φ hperm_rat
      simpa only [map_permanent_mvPolynomialX] using hv
    · intro hvp
      have hvp' : IsVP (σ := fun n => Fin n × Fin n)
          (fun n => MvPolynomial.map φ
            (Matrix.mvPolynomialX (Fin n) (Fin n) ℚ).permanent) := by
        simpa only [map_permanent_mvPolynomialX] using hvp
      have hspec := isVP_specialize (K := AlgebraicClosure ℚ) φ hvp'
      simp only [map_permanent_mvPolynomialX] at hspec
      exact hnot_rat hspec

end OMA.R_wpc_vp_vs_vnp_R2
