import OMAStatements.S_mo_323127
import Mathlib

open Finset Set
/-!
Proof for mo-323127: the coin is uniform on `{1, 2}`, and sums and products are defined by the
required formulas. By induction every law has finite support of positive reals containing two
points `a < b`; for sums `a + c < b + d`, for products `a c < b d`.
-/

namespace OMA.S_mo_323127

noncomputable def lawF : Parameter → PMF ℝ
  | .coin => PMF.uniformOfFinset {1, 2} ⟨1, by simp⟩
  | .add p q => (lawF p).bind (fun x => (lawF q).map (fun y => x + y))
  | .mul p q => (lawF p).bind (fun x => (lawF q).map (fun y => x * y))

theorem inv (p : Parameter) : (lawF p).support.Finite ∧ (∀ x ∈ (lawF p).support, 0 < x) ∧
    ∃ a b : ℝ, a ∈ (lawF p).support ∧ b ∈ (lawF p).support ∧ a < b := by
  induction p with
  | coin =>
    have hs : (lawF Parameter.coin).support = ((({1, 2} : Finset ℝ)) : Set ℝ) :=
      PMF.support_uniformOfFinset _
    rw [hs]
    refine ⟨finite_toSet _, ?_, 1, 2, by simp, by simp, by norm_num⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> norm_num
  | add p q hp hq =>
    obtain ⟨fp, pp, a, b, ha, hb, hab⟩ := hp
    obtain ⟨fq, pq, c, d, hc, hd, hcd⟩ := hq
    simp only [lawF, PMF.support_bind, PMF.support_map]
    refine ⟨fp.biUnion fun x _ => fq.image _, ?_, a + c, b + d, ?_, ?_, by linarith⟩
    · intro z hz
      simp only [mem_iUnion, mem_image] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      linarith [pp x hx, pq y hy]
    · simp only [mem_iUnion, mem_image]; exact ⟨a, ha, c, hc, rfl⟩
    · simp only [mem_iUnion, mem_image]; exact ⟨b, hb, d, hd, rfl⟩
  | mul p q hp hq =>
    obtain ⟨fp, pp, a, b, ha, hb, hab⟩ := hp
    obtain ⟨fq, pq, c, d, hc, hd, hcd⟩ := hq
    simp only [lawF, PMF.support_bind, PMF.support_map]
    refine ⟨fp.biUnion fun x _ => fq.image _, ?_, a * c, b * d, ?_, ?_, ?_⟩
    · intro z hz
      simp only [mem_iUnion, mem_image] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      exact mul_pos (pp x hx) (pq y hy)
    · simp only [mem_iUnion, mem_image]; exact ⟨a, ha, c, hc, rfl⟩
    · simp only [mem_iUnion, mem_image]; exact ⟨b, hb, d, hd, rfl⟩
    · have := pp a ha; have := pq c hc
      nlinarith [mul_lt_mul_of_pos_left hcd (pp b hb)]

end OMA.S_mo_323127

open OMA.S_mo_323127 in
theorem OMA.solution : type_of% @OMA.S_mo_323127.main := by
  refine ⟨lawF, fun p => ?_, fun p q => rfl, fun p q => rfl⟩
  obtain ⟨hf, -, a, b, ha, hb, hab⟩ := inv p
  exact ⟨hf, a, b, ha, hb, hab.ne⟩
