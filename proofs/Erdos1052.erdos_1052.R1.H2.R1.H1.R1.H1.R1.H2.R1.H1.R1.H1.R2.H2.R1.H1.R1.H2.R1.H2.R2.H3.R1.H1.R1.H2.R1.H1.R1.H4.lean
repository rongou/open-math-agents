import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Leaf certificates for the profile-267 continuation. -/
namespace Profile267Leaf

open private Profile267Arm991.Covers Profile267Arm991.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 : Profile267Arm991.Covers (9889423716257782257955470062534000640,6174066081090738093329577586811070005,[9343, 8191, 4127, 3061, 991, 127, 23],9343,5) := by
  refine Profile267Arm991.of_check (st := (9889423716257782257955470062534000640,6174066081090738093329577586811070005,[9343, 8191, 4127, 3061, 991, 127, 23],9343,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 : Profile267Arm991.Covers (1058371544976218135483248080322560,660822656651047639230394689801035,[8191, 4127, 3061, 991, 127, 73, 23],8191,5) := by
  refine Profile267Arm991.of_check (st := (1058371544976218135483248080322560,660822656651047639230394689801035,[8191, 4127, 3061, 991, 127, 73, 23],8191,5)) (frontier := [(9889423716257782257955470062534000640,6174066081090738093329577586811070005,[9343, 8191, 4127, 3061, 991, 127, 23],9343,5)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 : Profile267Arm991.Covers (790936352336963797049370696744960,493821936437683139998687082929085,[6121, 4127, 991, 127, 73, 23],6121,5) := by
  refine Profile267Arm991.of_check (st := (790936352336963797049370696744960,493821936437683139998687082929085,[6121, 4127, 991, 127, 73, 23],6121,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 : Profile267Arm991.Covers (129195745236354752866607431680,80676676431577052768940872885,[4127, 3061, 991, 127, 73, 23],4127,5) := by
  refine Profile267Arm991.of_check (st := (129195745236354752866607431680,80676676431577052768940872885,[4127, 3061, 991, 127, 73, 23],4127,5)) (frontier := [(1058371544976218135483248080322560,660822656651047639230394689801035,[8191, 4127, 3061, 991, 127, 73, 23],8191,5),
    (790936352336963797049370696744960,493821936437683139998687082929085,[6121, 4127, 991, 127, 73, 23],6121,5)]) ?_ (by decide +kernel)
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact block1
  · exact block2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 : Profile267Arm991.Covers (41990635537424447371138269072984299899862384640,26214659357915895177497370973665903432488828185,[262111, 12553, 7927, 3061, 127, 23],262111,4) := by
  refine Profile267Arm991.of_check (st := (41990635537424447371138269072984299899862384640,26214659357915895177497370973665903432488828185,[262111, 12553, 7927, 3061, 127, 23],262111,4)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 : Profile267Arm991.Covers (160201118367050907135645331281987470622720,100013579582375005923053099540522539811335,[12553, 8191, 7927, 3061, 127, 23],12553,4) := by
  refine Profile267Arm991.of_check (st := (160201118367050907135645331281987470622720,100013579582375005923053099540522539811335,[12553, 8191, 7927, 3061, 127, 23],12553,4)) (frontier := [(41990635537424447371138269072984299899862384640,26214659357915895177497370973665903432488828185,[262111, 12553, 7927, 3061, 127, 23],262111,4)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 : Profile267Arm991.Covers (196485195880289519984632135680,122705960252243557119128146135,[6277, 3061, 991, 127, 23],6277,4) := by
  refine Profile267Arm991.of_check (st := (196485195880289519984632135680,122705960252243557119128146135,[6277, 3061, 991, 127, 23],6277,4)) (frontier := [(160201118367050907135645331281987470622720,100013579582375005923053099540522539811335,[12553, 8191, 7927, 3061, 127, 23],12553,4)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 : Profile267Arm991.Covers (248125937072146434284511559680,154960992021592269759969541885,[7927, 3061, 127, 73, 43, 23],7927,4) := by
  refine Profile267Arm991.of_check (st := (248125937072146434284511559680,154960992021592269759969541885,[7927, 3061, 127, 73, 43, 23],7927,4)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 : Profile267Arm991.Covers (256388455662843540572492267520,160121797104688063782504165205,[8191, 3061, 991, 127, 73, 43, 23],8191,4) := by
  refine Profile267Arm991.of_check (st := (256388455662843540572492267520,160121797104688063782504165205,[8191, 3061, 991, 127, 73, 43, 23],8191,4)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 : Profile267Arm991.Covers (276418803761503192179718225920,172632839730374837170466888405,[8831, 3061, 991, 127, 73, 43],8831,5) := by
  refine Profile267Arm991.of_check (st := (276418803761503192179718225920,172632839730374837170466888405,[8831, 3061, 991, 127, 73, 43],8831,5)) (frontier := []) ?_ (by decide +kernel)
  simp

theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro p prime high mod3 far T allowed balance st member inv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact block3 p prime high mod3 far T allowed balance inv
  · exact block6 p prime high mod3 far T allowed balance inv
  · exact block7 p prime high mod3 far T allowed balance inv
  · exact block8 p prime high mod3 far T allowed balance inv
  · exact block9 p prime high mod3 far T allowed balance inv

end Profile267Leaf

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H4 := Profile267Leaf.solved
