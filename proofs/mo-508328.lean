import OMAStatements.S_mo_508328
import Mathlib

open OMA.S_mo_508328
universe u

private theorem respects {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {r s : Ray G} : DRel G r s → DRel H (rayMap e r) (rayMap e s) :=
  fun ⟨p, h₁, h₂⟩ => ⟨p, fun n => (h₁ n).imp fun _ ⟨w, hw⟩ => ⟨w.map e.toHom, (w.length_map _).trans_le hw⟩, fun n => (h₂ n).imp fun _ ⟨w, hw⟩ => ⟨w.map e.toHom, (w.length_map _).trans_le hw⟩⟩
private def push {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : DFiber G → DFiber H := Quot.map (rayMap e) (fun {_ _} h => respects e h)

private theorem contPush {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : Continuous (push e) := by
  letI : TopologicalSpace V := ⊥
  letI : TopologicalSpace W := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  exact continuous_coinduced_dom.2 (continuous_coinduced_rng.comp (.subtype_mk (continuous_pi fun n =>
    continuous_of_discreteTopology.comp ((continuous_apply n).comp continuous_subtype_val)) _))
private theorem undo {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : DFiber G) : push e.symm (push e x) = x := by
  induction x using Quot.ind with
  | _ r =>
    change project G (rayMap e.symm (rayMap e r)) = project G r
    congr 1
    apply Subtype.ext
    funext n
    exact e.symm_apply_apply _

theorem OMA.solution : type_of% @OMA.S_mo_508328.main := by
  refine ⟨fun V G => ⟨⟨fun r => ⟨0, fun n => ⟨n, .nil, le_rfl⟩, fun n => ⟨n, .nil, le_rfl⟩⟩, fun ⟨p, a, b⟩ => ⟨p, b, a⟩,
    fun ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩ => ⟨p + q, fun n => ?_, fun n => ?_⟩⟩, fun _ _ _ => continuous_coinduced_dom⟩,
   fun V W G H e => ⟨⟨⟨push e, push e.symm, undo e, undo e.symm⟩, contPush e, contPush e.symm⟩, fun _ => rfl⟩⟩
  · obtain ⟨m, w, hw⟩ := hp n
    obtain ⟨k, v, hv⟩ := hq m
    exact ⟨k, w.append v, by simpa using Nat.add_le_add hw hv⟩
  · obtain ⟨m, w, hw⟩ := hq' n
    obtain ⟨k, v, hv⟩ := hp' m
    exact ⟨k, w.append v, by simpa [Nat.add_comm] using Nat.add_le_add hw hv⟩
