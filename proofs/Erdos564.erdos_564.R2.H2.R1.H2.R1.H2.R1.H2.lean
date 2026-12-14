import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1

/-!
# A four-colour Ramsey bound for triples

Select a sequence in increasing order. After each selection retain a large common
fibre of the colours of the triples formed with each earlier point. A final point
in the reservoir then induces a graph colouring on the sequence. A monochromatic
clique in that graph gives a monochromatic set for the original triple colouring.
-/

open Finset

namespace OMA.Erdos564TripleUpper

variable {V : Type*} [LinearOrder V]

private def Before (A R : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ R, x < y

private def Stable (f : Finset V → Fin 4) (A R : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → ∀ z ∈ A ∪ R, y < z →
    ∀ w ∈ R, f {x,y,z} = f {x,y,w}

private theorem grow (f : Finset V → Fin 4) (M k : ℕ) (A R : Finset V)
    (budget : A.card + k ≤ M) (room : (4^M+1)^k ≤ R.card)
    (before : Before A R) (stable : Stable f A R) :
    ∃ B T : Finset V, B.card = A.card + k ∧ T.Nonempty ∧ Before B T ∧ Stable f B T := by
  classical
  induction k generalizing A R with
  | zero =>
    exact ⟨A, R, by simp, card_pos.mp (by simpa using room), before, stable⟩
  | succ k ih =>
    let r := (4^M+1)^k
    have hr : 0 < r := pow_pos (Nat.succ_pos _) _
    have size : (4^M+1)*r ≤ R.card := by simpa [r, pow_succ, Nat.mul_comm] using room
    have hR : R.Nonempty := card_pos.mp ((Nat.mul_pos (Nat.succ_pos _) hr).trans_le size)
    let v := R.min' hR
    have hv : v ∈ R := min'_mem R hR
    have vn : v ∉ A := fun hvA => (lt_irrefl v) (before v hvA v hv)
    let U := R.erase v
    let profile (z : V) (x : ↥A) := f {x.val,v,z}
    have hu : U.card+1 = R.card := card_erase_add_one hv
    have ha : 4^A.card ≤ (4:ℕ)^M := Nat.pow_le_pow_right (by decide) (by omega)
    have cap : (univ : Finset (↥A → Fin 4)).card*r ≤ U.card := by
      simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      nlinarith [Nat.mul_le_mul_right r ha]
    obtain ⟨b, _, hbig⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun z (_ : z ∈ U) => mem_univ (profile z)) univ_nonempty cap
    let T := U.filter (fun z => profile z = b)
    have info {z : V} (hz : z ∈ T) : z ∈ R ∧ v < z ∧ profile z = b := by
      obtain ⟨hu, hb⟩ := mem_filter.mp hz
      obtain ⟨hne, hm⟩ := mem_erase.mp hu
      exact ⟨hm, lt_of_le_of_ne (min'_le R z hm) hne.symm, hb⟩
    have before' : Before (insert v A) T := by
      intro x hx z hz
      rcases mem_insert.mp hx with rfl | h
      · exact (info hz).2.1
      · exact before _ h _ (info hz).1
    have stable' : Stable f (insert v A) T := by
      intro x hx y hy hxy z hz hyz w hw
      have hxA : x ∈ A := by
        rcases mem_insert.mp hx with rfl | h
        · rcases mem_insert.mp hy with rfl | h
          · exact (lt_irrefl _ hxy).elim
          · exact (lt_asymm hxy (before _ h _ hv)).elim
        · exact h
      rcases mem_insert.mp hy with rfl | hyA
      · have hzT : z ∈ T := by
          rcases mem_union.mp hz with hz | h
          · rcases mem_insert.mp hz with rfl | h
            · exact (lt_irrefl _ hyz).elim
            · exact (lt_asymm hyz (before _ h _ hv)).elim
          · exact h
        exact congrFun ((info hzT).2.2.trans (info hw).2.2.symm) ⟨x,hxA⟩
      · apply stable x hxA y hyA hxy z _ hyz w (info hw).1
        rcases mem_union.mp hz with hz | hz
        · rcases mem_insert.mp hz with rfl | hz
          · exact mem_union_right _ hv
          · exact mem_union_left _ hz
        · exact mem_union_right _ (info hz).1
    obtain ⟨B, S, hcard, rest⟩ := ih (insert v A) T (by simp [vn]; omega) hbig before' stable'
    exact ⟨B, S, by rw [hcard, card_insert_of_notMem vn]; omega, rest⟩

/- The graph selection argument adapts the three-colour argument in the project's Erdős 564 R1.H2.R1 reduction. -/
private theorem select_vertices {V : Type*} [DecidableEq V] (t : ℕ) (U : Finset V)
    (g : Finset V → Fin 4) (room : 8^t ≤ U.card) :
    ∃ A ⊆ U, A.card=t ∧ ∃ c : V → Fin 4,
      ∀ x ∈ A, ∀ y ∈ A, x≠y → c x=c y → g {x,y}=c x := by
  classical
  induction t generalizing U with
  | zero => exact ⟨∅,empty_subset _,rfl,fun _ => 0,by simp⟩
  | succ t ih =>
    have power : 0 < (8:ℕ)^t := pow_pos (by decide) _
    rw [pow_succ] at room
    obtain ⟨v,mv⟩ := Finset.card_pos.mp (show 0<U.card by omega)
    let R := U.erase v
    let q := fun w => g {v,w}
    have count : R.card+1=U.card := card_erase_add_one mv
    have enough : (univ : Finset (Fin 4)).card*8^t ≤ R.card := by simp; omega
    obtain ⟨b,_,big⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun w (_ : w∈R) => mem_univ (q w)) univ_nonempty enough
    obtain ⟨A,sub,card,c,edges⟩ := ih (R.filter fun w => q w=b) big
    have memA {w} (hw : w∈A) : w≠v ∧ w∈U ∧ g {v,w}=b := by
      obtain ⟨m,eq⟩ := mem_filter.mp (sub hw)
      exact ⟨(mem_erase.mp m).1,(mem_erase.mp m).2,eq⟩
    have nv : v∉A := fun h => (memA h).1 rfl
    refine ⟨insert v A,insert_subset mv (fun w m => (memA m).2.1),by simp [nv,card],
      fun w => if w=v then b else c w,?_⟩
    intro x mx y my ne ce
    rcases mem_insert.mp mx with rfl|ax
    · have ay : y∈A := (mem_insert.mp my).resolve_left ne.symm
      simpa using (memA ay).2.2
    · have xv := (memA ax).1
      rcases mem_insert.mp my with rfl|ay
      · simp only [if_neg xv] at ce ⊢
        rw [Finset.pair_comm]
        exact (memA ax).2.2.trans ce.symm
      · have yv := (memA ay).1
        simp only [if_neg xv,if_neg yv] at ce ⊢
        exact edges x ax y ay ne ce

/-- An explicit bound for ordinary graph Ramsey with four colours, valid on
an arbitrary finite set. -/
private theorem graph_four {V : Type*} [DecidableEq V] (k : ℕ) (U : Finset V)
    (g : Finset V → Fin 4) (size : 8^(4*k) ≤ U.card) :
    ∃ S ⊆ U, S.card=k ∧ ∃ b : Fin 4, ∀ x ∈ S, ∀ y ∈ S, x≠y → g {x,y}=b := by
  obtain ⟨A,sub,ac,c,edges⟩ := select_vertices (4*k) U g size
  have cap : (univ : Finset (Fin 4)).card*k ≤ A.card := by simp [ac]
  obtain ⟨b,_,cf⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun w (_ : w∈A) => mem_univ (c w)) univ_nonempty cap
  obtain ⟨S,ss,sc⟩ := exists_subset_card_eq cf
  have each {x} (hx : x∈S) : x∈A ∧ c x=b := mem_filter.mp (ss hx)
  exact ⟨S,fun _ m => sub (each m).1,sc,b,fun x mx y my ne =>
    (edges x (each mx).1 y (each my).1 ne ((each mx).2.trans (each my).2.symm)).trans (each mx).2⟩

private theorem enough_space (l : ℕ) (hl : 1 ≤ l) :
    let M := 8^(4*l)
    (4^M+1)^M ≤ 2 ^ 2 ^ (26*l) := by
  let M := 8^(4*l)
  change (4^M+1)^M ≤ 2 ^ 2 ^ (26*l)
  have hm : 0 < M := pow_pos (by decide) _
  have e : 4^M = (2:ℕ)^(2*M) := by rw [pow_mul]; norm_num
  have he : 4^M+1 ≤ (2:ℕ)^(2*M+1) := by
    rw [pow_succ, ← e]
    have : 0 < (4:ℕ)^M := pow_pos (by decide) _
    omega
  have hM : M = 2^(12*l) := by
    change (2^3 : ℕ)^(4*l) = _
    rw [← pow_mul]; congr 1; omega
  calc
    (4^M+1)^M ≤ (2^(2*M+1))^M := Nat.pow_le_pow_left he _
    _ = 2^((2*M+1)*M) := (pow_mul _ _ _).symm
    _ ≤ 2^(4*M^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ 2^(2^(26*l)) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [hM, ← pow_mul, show (4:ℕ) = 2^2 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem four_colour (l : ℕ) (hl : 1 ≤ l)
    (f : Finset (Fin (2^(2^(26*l)))) → Fin 4) :
    ∃ S : Finset (Fin (2^(2^(26*l)))), l ≤ S.card ∧
      ∃ b : Fin 4, ∀ e : Finset (Fin (2^(2^(26*l)))), e ⊆ S → e.card = 3 → f e = b := by
  classical
  let V := Fin (2^(2^(26*l)))
  let M := 8^(4*l)
  have room : (4^M+1)^M ≤ (univ : Finset V).card := by simpa [V, M] using enough_space l hl
  obtain ⟨B,T,hB,hT,_,stable⟩ := grow f M M ∅ univ (by simp) room (by simp [Before])
    (by simp [Stable])
  obtain ⟨w,hw⟩ := hT
  obtain ⟨S,hS,hcard,b,edges⟩ := graph_four l B (fun e => f (insert w e)) (by simpa [M] using hB.ge)
  refine ⟨S,hcard.ge,b,?_⟩
  intro e he hc
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  have xs : x ∈ S := he (by simp)
  have ys : y ∈ S := he (by simp)
  have zs : z ∈ S := he (by simp)
  have ordered {a b' c : V} (ha : a ∈ S) (hb : b' ∈ S) (hc : c ∈ S) (hab : a < b')
      (hbc : b' < c) : f {a,b',c} = b := by
    calc f {a,b',c} = f {a,b',w} :=
           stable a (hS ha) b' (hS hb) hab c (mem_union_left _ (hS hc)) hbc w hw
         _ = b := by
           rw [show ({a,b',w} : Finset V) = insert w {a,b'} by
             ext u; simp [or_comm, or_left_comm]]
           exact edges a ha b' hb hab.ne
  rcases lt_or_gt_of_ne hxy with h | h
  · rcases lt_or_gt_of_ne hyz with h' | h'
    · exact ordered xs ys zs h h'
    · rcases lt_or_gt_of_ne hxz with h'' | h''
      · rw [show ({x,y,z} : Finset V) = {x,z,y} by ext u; simp [or_comm]]
        exact ordered xs zs ys h'' h'
      · rw [show ({x,y,z} : Finset V) = {z,x,y} by ext u; simp [or_comm, or_left_comm]]
        exact ordered zs xs ys h'' h
  · rcases lt_or_gt_of_ne hxz with h' | h'
    · rw [show ({x,y,z} : Finset V) = {y,x,z} by ext u; simp [or_left_comm]]
      exact ordered ys xs zs h h'
    · rcases lt_or_gt_of_ne hyz with h'' | h''
      · rw [show ({x,y,z} : Finset V) = {y,z,x} by ext u; simp [or_comm, or_left_comm]]
        exact ordered ys zs xs h'' h'
      · rw [show ({x,y,z} : Finset V) = {z,y,x} by ext u; simp [or_comm, or_left_comm]]
        exact ordered zs ys xs h'' h

end OMA.Erdos564TripleUpper

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1.H2 := by
  exact ⟨26, 1, by decide, OMA.Erdos564TripleUpper.four_colour⟩
