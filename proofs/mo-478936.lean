import OMAStatements.S_mo_478936
import Mathlib

namespace OMA.Sol478936
open OMA.S_mo_478936

theorem spin_mul {a b : ℤ} (ha : isSpin a) (hb : isSpin b) : isSpin (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [isSpin]

theorem par_spin (p : ℤ × ℤ) : isSpin (sublatticeParity p) := by
  unfold sublatticeParity isSpin; split_ifs <;> simp

theorem par_adj (p q : ℤ × ℤ) (h : isAdj p q) :
    sublatticeParity p * sublatticeParity q = -1 := by
  unfold sublatticeParity
  unfold isAdj at h
  split_ifs with h1 h2 h2 <;> first | omega | norm_num

theorem E_xy (K k : ℚ) (su tu sv tv : ℤ) :
    edgeEnergy K K k su tu sv tv =
      -(K * ((su * sv : ℤ) : ℚ) + K * ((tu * tv : ℤ) : ℚ) +
        k * ((su * sv : ℤ) : ℚ) * ((tu * tv : ℤ) : ℚ)) := by
  simp only [edgeEnergy]; push_cast; ring

theorem part2 (K k : ℚ) (h1 : k < -2 * K) (h2 : k < 2 * K) (su tu sv tv : ℤ)
    (a : isSpin su) (b : isSpin tu) (c : isSpin sv) (d : isSpin tv) :
    k ≤ edgeEnergy K K k su tu sv tv ∧
        (edgeEnergy K K k su tu sv tv = k ↔ (su * tu) * (sv * tv) = -1) ∧
        ((su * tu) * (sv * tv) = 1 →
          0 < -2 * k - 2 * K ∧
          0 < -2 * k + 2 * K ∧
          (edgeEnergy K K k su tu sv tv - k = -2 * k - 2 * K ∨
           edgeEnergy K K k su tu sv tv - k = -2 * k + 2 * K)) := by
  have hx := spin_mul a c
  have hy := spin_mul b d
  have hprod : (su * tu) * (sv * tv) = (su * sv) * (tu * tv) := by ring
  rw [E_xy, hprod]
  generalize su * sv = x at *
  generalize tu * tv = y at *
  have hK1 : k < -K := by
    rcases le_or_gt 0 K with hK | hK <;> linarith
  have hK2 : k < K := by
    rcases le_or_gt 0 K with hK | hK <;> linarith
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨by linarith, by linarith, ?_⟩⟩ <;>
    push_cast at * <;>
    first | linarith | (exfalso; linarith) | (norm_num; done) | (norm_num at h; done) | (left; ring1) | (right; ring1)

theorem sumlemma (m : ℕ) (k : ℚ) (f : Fin m → ℚ) (h : ∀ e, k ≤ f e) :
    (m : ℚ) * k ≤ finSumQ m f ∧ (finSumQ m f = (m : ℚ) * k ↔ ∀ e, f e = k) := by
  induction m with
  | zero => simp [finSumQ]
  | succ m ih =>
    have ih' := ih (fun i => f i.succ) (fun i => h i.succ)
    simp only [finSumQ]
    push_cast
    have h0 := h 0
    refine ⟨by linarith [ih'.1], ⟨fun heq => ?_, fun hall => ?_⟩⟩
    · have hf0 : f 0 = k := by linarith [ih'.1]
      have hrest : finSumQ m (fun i => f i.succ) = (m : ℚ) * k := by linarith [ih'.1]
      have := ih'.2.mp hrest
      intro e
      cases e using Fin.cases with
      | zero => exact hf0
      | succ i => exact this i
    · rw [hall 0, ih'.2.mpr (fun i => hall i.succ)]; ring

end OMA.Sol478936

/-- Spins are `±1`; with `x = s_u s_v`, `y = t_u t_v` the edge energy is `-(Kx + Ky + kxy)`, and
`k < -2K, k < 2K` make `xy = -1` (energy `k`) the unique minimum; sublattice parity flips on
every edge, giving the gauge identities and the ground states; sums by induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_478936.main := by
  open OMA.S_mo_478936 OMA.Sol478936 in
  refine ⟨⟨par_spin, par_adj, ?_, ?_, ?_⟩, part2, ?_, ?_⟩
  · intro K k p q σ τ h
    have hpq := par_adj p q h
    have hp := par_spin p
    have hq := par_spin q
    generalize sublatticeParity p = a at *
    generalize sublatticeParity q = b at *
    simp only [edgeEnergy]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> (try norm_num at hpq) <;> (try norm_num)
  · intro K k p q σ τ h
    have hpq := par_adj p q h
    have hp := par_spin p
    have hq := par_spin q
    generalize sublatticeParity p = a at *
    generalize sublatticeParity q = b at *
    simp only [edgeEnergy]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> (try norm_num at hpq) <;> (try norm_num)
  · intro K k α β hα hβ hK hk ⟨h1, h2, h3⟩
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> norm_num at h1 h2 h3
    all_goals first | linarith | (apply hK; linarith)
  · intro m edges K k h1 h2 hadj
    refine ⟨?_, ?_⟩
    · intro σ τ hσ hτ
      have hle : ∀ e : Fin m, k ≤ edgeEnergy K K k (σ (edges e).1) (τ (edges e).1)
          (σ (edges e).2) (τ (edges e).2) := fun e =>
        (part2 K k h1 h2 _ _ _ _ (hσ _) (hτ _) (hσ _) (hτ _)).1
      have S := sumlemma m k _ hle
      refine ⟨S.1, ?_⟩
      unfold hamiltonian
      rw [S.2]
      exact forall_congr' fun e =>
        (part2 K k h1 h2 _ _ _ _ (hσ _) (hτ _) (hσ _) (hτ _)).2.1
    · intro σ c hσ hc
      have hsp : ∀ p, isSpin (c * sublatticeParity p * σ p) := fun p =>
        spin_mul (spin_mul hc (par_spin p)) (hσ p)
      have hle : ∀ e : Fin m, k ≤ edgeEnergy K K k (σ (edges e).1)
          (c * sublatticeParity (edges e).1 * σ (edges e).1)
          (σ (edges e).2) (c * sublatticeParity (edges e).2 * σ (edges e).2) := fun e =>
        (part2 K k h1 h2 _ _ _ _ (hσ _) (hsp _) (hσ _) (hsp _)).1
      have S := sumlemma m k _ hle
      unfold hamiltonian
      rw [S.2]
      intro e
      rw [(part2 K k h1 h2 _ _ _ _ (hσ _) (hsp _) (hσ _) (hsp _)).2.1]
      have hpq := par_adj _ _ (hadj e)
      have h1' := hσ (edges e).1
      have h2' := hσ (edges e).2
      have hp := par_spin (edges e).1
      have hq := par_spin (edges e).2
      generalize sublatticeParity (edges e).1 = a at *
      generalize sublatticeParity (edges e).2 = b at *
      generalize σ (edges e).1 = s1 at *
      generalize σ (edges e).2 = s2 at *
      rcases hc with rfl | rfl <;> rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;>
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> (try norm_num at hpq) <;> (try norm_num)
  · intro K k η s1 s2 s3 s4 hη h1 h2 h3 h4
    have sq : ∀ s : ℤ, isSpin s → (s : ℚ) * s = 1 := by
      intro s hs; rcases hs with rfl | rfl <;> norm_num
    have hη' := sq η hη
    have e1 := sq s1 h1
    have e2 := sq s2 h2
    have e3 := sq s3 h3
    have e4 := sq s4 h4
    simp only [edgeEnergy]
    push_cast
    constructor
    · linear_combination (k * (η : ℚ) * η) * (e1 + e2 + e3 + e4) +
        (K * (s1 + s2 + s3 + s4 : ℚ) + 4 * k) * hη'
    · linear_combination (k * (η : ℚ) * η) * (e1 + e2 + e3 + e4) +
        (-K * (s1 + s2 + s3 + s4 : ℚ) + 4 * k) * hη'
