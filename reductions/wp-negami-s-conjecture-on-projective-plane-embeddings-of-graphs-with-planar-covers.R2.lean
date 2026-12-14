import OMAStatements.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

-- Credit: @bigdegenenergy
namespace OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

/-- The known direction, with no connectivity assumption: lift the drawing to the
sphere along its antipodal double cover. Each vertex has two lifts, and at each
lift the incident edges correspond bijectively to those downstairs. Removing a
point outside the lifted drawing gives a planar drawing of the covering graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Embeds (X := ProjectivePlane) G → HasFinitePlanarCover G

/-- The open direction: the existence of some finite planar cover, not assumed
regular or two-sheeted, forces a projective-plane drawing of the connected base. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    HasFinitePlanarCover G → Embeds (X := ProjectivePlane) G

theorem main : H1 → H2 → type_of% @OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers.main := by
  intro liftDrawing descend V _ G hconn
  exact ⟨descend V G hconn, liftDrawing V G⟩

end OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2
