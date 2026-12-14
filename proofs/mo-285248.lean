import OMAStatements.S_mo_285248
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

namespace OMA

open OMA.S_mo_285248

/-! ### Part 1 helpers: central extensions, lifts, and bar 2-cocycle pairing -/

private lemma exists_lift_fin {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) :
    ∀ (g : Nat) (f : Fin g → G), ∃ ftilde : Fin g → Gtilde, ∀ i, E.p (ftilde i) = f i
  | 0, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | g + 1, f => by
      obtain ⟨ftilde, hft⟩ := exists_lift_fin E g (fun i => f i.castSucc)
      obtain ⟨x, hx⟩ := E.surj (f (Fin.last g))
      refine ⟨Fin.lastCases x ftilde, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hx]
      · simp [hft j]

private lemma central_ker_inv {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) {z : Gtilde} (hz : E.p z = 1) (x : Gtilde) :
    z⁻¹ * x = x * z⁻¹ := by
  apply E.central_ker
  rw [map_inv, hz, inv_one]

private lemma commutator_lift_eq {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) {a₁ a₂ b₁ b₂ : Gtilde}
    (ha : E.p a₁ = E.p a₂) (hb : E.p b₁ = E.p b₂) :
    commutator a₁ b₁ = commutator a₂ b₂ := by
  let u : Gtilde := a₁ * a₂⁻¹
  let v : Gtilde := b₁ * b₂⁻¹
  have hu : E.p u = 1 := by
    show E.p (a₁ * a₂⁻¹) = 1
    rw [map_mul, map_inv, ha, mul_inv_cancel]
  have hv : E.p v = 1 := by
    show E.p (b₁ * b₂⁻¹) = 1
    rw [map_mul, map_inv, hb, mul_inv_cancel]
  have ha1 : a₁ = u * a₂ := by simp [u]
  have hb1 : b₁ = v * b₂ := by simp [v]
  rw [ha1, hb1]
  unfold commutator
  rw [mul_inv_rev u a₂, mul_inv_rev v b₂]
  have h1 : u * a₂ * (v * b₂) = u * v * (a₂ * b₂) := by
    calc
      u * a₂ * (v * b₂) = u * (a₂ * v) * b₂ := by group
      _ = u * (v * a₂) * b₂ := by rw [← E.central_ker v hv a₂]
      _ = u * v * (a₂ * b₂) := by group
  rw [h1]
  have h2 : u * v * (a₂ * b₂) * (a₂⁻¹ * u⁻¹) = v * (a₂ * b₂ * a₂⁻¹) := by
    calc
      u * v * (a₂ * b₂) * (a₂⁻¹ * u⁻¹)
          = v * (u * (a₂ * b₂ * a₂⁻¹)) * u⁻¹ := by
              rw [E.central_ker u hu v]
              group
      _ = v * ((a₂ * b₂ * a₂⁻¹) * u) * u⁻¹ := by rw [E.central_ker u hu (a₂ * b₂ * a₂⁻¹)]
      _ = v * (a₂ * b₂ * a₂⁻¹) := by group
  rw [h2]
  calc
    v * (a₂ * b₂ * a₂⁻¹) * (b₂⁻¹ * v⁻¹)
        = (a₂ * b₂ * a₂⁻¹) * v * b₂⁻¹ * v⁻¹ := by rw [E.central_ker v hv (a₂ * b₂ * a₂⁻¹)]; group
    _ = (a₂ * b₂ * a₂⁻¹) * (b₂⁻¹ * v) * v⁻¹ := by rw [← E.central_ker v hv b₂⁻¹]; group
    _ = a₂ * b₂ * a₂⁻¹ * b₂⁻¹ := by group

private lemma commProd_lift_eq {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) :
    ∀ (g : Nat) (a₁ b₁ a₂ b₂ : Fin g → Gtilde),
      (∀ i, E.p (a₁ i) = E.p (a₂ i)) → (∀ i, E.p (b₁ i) = E.p (b₂ i)) →
      commProd g a₁ b₁ = commProd g a₂ b₂
  | 0, _, _, _, _, _, _ => rfl
  | g + 1, a₁, b₁, a₂, b₂, ha, hb => by
      simp only [commProd]
      rw [commProd_lift_eq E g _ _ _ _ (fun i => ha i.castSucc) (fun i => hb i.castSucc)]
      rw [commutator_lift_eq E (ha (Fin.last g)) (hb (Fin.last g))]

private lemma map_commutator {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (x y : G₁) :
    φ (commutator x y) = commutator (φ x) (φ y) := by
  simp [commutator, map_mul, map_inv]

private lemma map_commProd {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) :
    ∀ (g : Nat) (a b : Fin g → G₁),
      φ (commProd g a b) = commProd g (fun i => φ (a i)) (fun i => φ (b i))
  | 0, _, _ => map_one φ
  | g + 1, a, b => by
      simp only [commProd, map_mul, map_commutator]
      rw [map_commProd φ g]

private lemma sectionCocycle_ker {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (s : G → Gtilde) (hs : ∀ x, E.p (s x) = x) (x y : G) :
    E.p (sectionCocycle s x y) = 1 := by
  unfold sectionCocycle
  rw [map_mul, map_mul, map_inv, hs, hs, hs, mul_inv_cancel]

private lemma sectionCocycle_cocycle {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (s : G → Gtilde) (hs : ∀ x, E.p (s x) = x) (x y z : G) :
    sectionCocycle s x y * sectionCocycle s (x * y) z =
      sectionCocycle s y z * sectionCocycle s x (y * z) := by
  have hmul : ∀ u v : G, sectionCocycle s u v * s (u * v) = s u * s v := by
    intro u v
    unfold sectionCocycle
    group
  apply mul_right_cancel (b := s (x * y * z))
  have hL :
      sectionCocycle s x y * sectionCocycle s (x * y) z * s (x * y * z) = s x * s y * s z := by
    calc
      sectionCocycle s x y * sectionCocycle s (x * y) z * s (x * y * z)
          = sectionCocycle s x y * (sectionCocycle s (x * y) z * s (x * y * z)) := by group
      _ = sectionCocycle s x y * (s (x * y) * s z) := by rw [hmul (x * y) z]
      _ = (sectionCocycle s x y * s (x * y)) * s z := by group
      _ = s x * s y * s z := by rw [hmul x y]
  have hR :
      sectionCocycle s y z * sectionCocycle s x (y * z) * s (x * y * z) = s x * s y * s z := by
    calc
      sectionCocycle s y z * sectionCocycle s x (y * z) * s (x * y * z)
          = sectionCocycle s y z * (sectionCocycle s x (y * z) * s (x * (y * z))) := by
              rw [mul_assoc x y z]; group
      _ = sectionCocycle s y z * (s x * s (y * z)) := by rw [hmul x (y * z)]
      _ = (sectionCocycle s y z * s x) * s (y * z) := by group
      _ = (s x * sectionCocycle s y z) * s (y * z) := by
            rw [E.central_ker _ (sectionCocycle_ker E s hs y z) (s x)]
      _ = s x * (sectionCocycle s y z * s (y * z)) := by group
      _ = s x * (s y * s z) := by rw [hmul y z]
      _ = s x * s y * s z := by group
  rw [hL, hR]

private def listProd {G : Type*} [Group G] : List G → G
  | [] => 1
  | x :: xs => x * listProd xs

private lemma listProd_append {G : Type*} [Group G] :
    ∀ (l₁ l₂ : List G), listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂
  | [], l₂ => by simp [listProd]
  | x :: xs, l₂ => by simp [listProd, listProd_append xs l₂, mul_assoc]

private lemma listProd_boundaryWord {G : Type*} [Group G] :
    ∀ (g : Nat) (a b : Fin g → G), listProd (boundaryWord g a b) = commProd g a b
  | 0, _, _ => rfl
  | g + 1, a, b => by
      simp only [boundaryWord, commProd, listProd_append, listProd_boundaryWord g]
      simp [listProd, commutator, mul_assoc]

private lemma barPrefixEval_sectionCocycle {Gtilde G : Type*} [Group Gtilde] [Group G]
    (s : G → Gtilde) :
    ∀ (xs : List G) (acc : G),
      barPrefixEval (sectionCocycle s) acc xs =
        s acc * listProd (xs.map s) * (s (acc * listProd xs))⁻¹
  | [], acc => by simp [barPrefixEval, listProd]
  | x :: xs, acc => by
      simp only [barPrefixEval, List.map_cons, listProd]
      rw [barPrefixEval_sectionCocycle s xs (acc * x)]
      unfold sectionCocycle
      rw [mul_assoc acc x (listProd xs)]
      group

private lemma invPairEval_ker {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (ω : G → G → Gtilde) (hω : ∀ x y, E.p (ω x y) = 1) :
    ∀ (g : Nat) (a b : Fin g → G), E.p (invPairEval ω g a b) = 1
  | 0, _, _ => map_one E.p
  | g + 1, a, b => by
      simp only [invPairEval, map_mul, hω, mul_one]
      exact invPairEval_ker E ω hω g _ _

private lemma listProd_map_s_boundaryWord {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (s : G → Gtilde) (hs : ∀ x, E.p (s x) = x) (hs1 : s 1 = 1) :
    ∀ (g : Nat) (a b : Fin g → G),
      listProd ((boundaryWord g a b).map s) =
        commProd g (fun i => s (a i)) (fun i => s (b i)) *
          invPairEval (sectionCocycle s) g a b
  | 0, _, _ => by simp [boundaryWord, listProd, commProd, invPairEval]
  | g + 1, a, b => by
      simp only [boundaryWord, List.map_append, listProd_append, commProd, invPairEval]
      rw [listProd_map_s_boundaryWord E s hs hs1 g]
      have hinv : ∀ x : G, s x⁻¹ = (s x)⁻¹ * sectionCocycle s x x⁻¹ := by
        intro x
        unfold sectionCocycle
        rw [mul_inv_cancel, hs1, inv_one, mul_one]
        group
      have hhandle :
          listProd ([a (Fin.last g), b (Fin.last g), (a (Fin.last g))⁻¹, (b (Fin.last g))⁻¹].map s) =
            commutator (s (a (Fin.last g))) (s (b (Fin.last g))) *
              (sectionCocycle s (a (Fin.last g)) (a (Fin.last g))⁻¹ *
                sectionCocycle s (b (Fin.last g)) (b (Fin.last g))⁻¹) := by
        simp only [List.map_cons, List.map_nil, listProd, mul_one]
        rw [hinv (a (Fin.last g)), hinv (b (Fin.last g))]
        have hc1 := E.central_ker _ (sectionCocycle_ker E s hs (a (Fin.last g)) (a (Fin.last g))⁻¹)
          (s (b (Fin.last g)))⁻¹
        unfold commutator
        calc
          s (a (Fin.last g)) * (s (b (Fin.last g)) *
              ((s (a (Fin.last g)))⁻¹ * sectionCocycle s (a (Fin.last g)) (a (Fin.last g))⁻¹ *
                ((s (b (Fin.last g)))⁻¹ * sectionCocycle s (b (Fin.last g)) (b (Fin.last g))⁻¹)))
              = s (a (Fin.last g)) * s (b (Fin.last g)) * (s (a (Fin.last g)))⁻¹ *
                  (sectionCocycle s (a (Fin.last g)) (a (Fin.last g))⁻¹ * (s (b (Fin.last g)))⁻¹) *
                  sectionCocycle s (b (Fin.last g)) (b (Fin.last g))⁻¹ := by group
          _ = s (a (Fin.last g)) * s (b (Fin.last g)) * (s (a (Fin.last g)))⁻¹ *
                  ((s (b (Fin.last g)))⁻¹ * sectionCocycle s (a (Fin.last g)) (a (Fin.last g))⁻¹) *
                  sectionCocycle s (b (Fin.last g)) (b (Fin.last g))⁻¹ := by rw [hc1]
          _ = s (a (Fin.last g)) * s (b (Fin.last g)) * (s (a (Fin.last g)))⁻¹ *
                  (s (b (Fin.last g)))⁻¹ *
                  (sectionCocycle s (a (Fin.last g)) (a (Fin.last g))⁻¹ *
                    sectionCocycle s (b (Fin.last g)) (b (Fin.last g))⁻¹) := by group
      rw [hhandle]
      have hc2 := E.central_ker _
        (invPairEval_ker E (sectionCocycle s) (sectionCocycle_ker E s hs) g
          (fun i => a i.castSucc) (fun i => b i.castSucc))
        (commutator (s (a (Fin.last g))) (s (b (Fin.last g))))
      calc
        commProd g (fun i => s (a i.castSucc)) (fun i => s (b i.castSucc)) *
            invPairEval (sectionCocycle s) g (fun i => a i.castSucc) (fun i => b i.castSucc) *
            (commutator (s (a (Fin.last g))) (s (b (Fin.last g))) *
              (sectionCocycle s (a (Fin.last g)) (a (Fin.last g))⁻¹ *
                sectionCocycle s (b (Fin.last g)) (b (Fin.last g))⁻¹))
            = commProd g (fun i => s (a i.castSucc)) (fun i => s (b i.castSucc)) *
                (invPairEval (sectionCocycle s) g (fun i => a i.castSucc) (fun i => b i.castSucc) *
                  commutator (s (a (Fin.last g))) (s (b (Fin.last g)))) *
                (sectionCocycle s (a (Fin.last g)) (a (Fin.last g))⁻¹ *
                  sectionCocycle s (b (Fin.last g)) (b (Fin.last g))⁻¹) := by group
        _ = commProd g (fun i => s (a i.castSucc)) (fun i => s (b i.castSucc)) *
                (commutator (s (a (Fin.last g))) (s (b (Fin.last g))) *
                  invPairEval (sectionCocycle s) g (fun i => a i.castSucc) (fun i => b i.castSucc)) *
                (sectionCocycle s (a (Fin.last g)) (a (Fin.last g))⁻¹ *
                  sectionCocycle s (b (Fin.last g)) (b (Fin.last g))⁻¹) := by rw [hc2]
        _ = commProd g (fun i => s (a i.castSucc)) (fun i => s (b i.castSucc)) *
                commutator (s (a (Fin.last g))) (s (b (Fin.last g))) *
                (invPairEval (sectionCocycle s) g (fun i => a i.castSucc) (fun i => b i.castSucc) *
                  (sectionCocycle s (a (Fin.last g)) (a (Fin.last g))⁻¹ *
                    sectionCocycle s (b (Fin.last g)) (b (Fin.last g))⁻¹)) := by group

private lemma listProd_map_ker {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (f : G → Gtilde) (hf : ∀ x, E.p (f x) = 1) :
    ∀ xs : List G, E.p (listProd (xs.map f)) = 1
  | [] => map_one E.p
  | x :: xs => by
      simp only [List.map_cons, listProd, map_mul, hf, one_mul]
      exact listProd_map_ker E f hf xs

private lemma barPrefixEval_coboundary2 {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (f : G → Gtilde) (hf : ∀ x, E.p (f x) = 1) :
    ∀ (xs : List G) (acc : G),
      barPrefixEval (coboundary2 f) acc xs =
        listProd (xs.map f) * f acc * (f (acc * listProd xs))⁻¹
  | [], acc => by simp [barPrefixEval, listProd]
  | x :: xs, acc => by
      simp only [barPrefixEval, List.map_cons, listProd]
      rw [barPrefixEval_coboundary2 E f hf xs (acc * x)]
      unfold coboundary2
      rw [mul_assoc acc x (listProd xs)]
      have hc1 := E.central_ker _ (hf acc) (listProd (xs.map f))
      have hc2 := central_ker_inv E (hf (acc * x)) (f acc * listProd (xs.map f))
      calc
        f x * (f (acc * x))⁻¹ * f acc *
            (listProd (xs.map f) * f (acc * x) * (f (acc * (x * listProd xs)))⁻¹)
            = f x * ((f (acc * x))⁻¹ * (f acc * listProd (xs.map f))) *
                f (acc * x) * (f (acc * (x * listProd xs)))⁻¹ := by group
        _ = f x * ((f acc * listProd (xs.map f)) * (f (acc * x))⁻¹) *
                f (acc * x) * (f (acc * (x * listProd xs)))⁻¹ := by rw [hc2]
        _ = f x * (f acc * listProd (xs.map f)) * (f (acc * (x * listProd xs)))⁻¹ := by group
        _ = f x * (listProd (xs.map f) * f acc) * (f (acc * (x * listProd xs)))⁻¹ := by rw [hc1]
        _ = f x * listProd (xs.map f) * f acc * (f (acc * (x * listProd xs)))⁻¹ := by group

private lemma listProd_map_f_boundaryWord {Gtilde G : Type*} [Group Gtilde] [Group G]
    (E : CentralExtension Gtilde G) (f : G → Gtilde) (hf1 : f 1 = 1) (hf : ∀ x, E.p (f x) = 1) :
    ∀ (g : Nat) (a b : Fin g → G),
      listProd ((boundaryWord g a b).map f) = invPairEval (coboundary2 f) g a b
  | 0, _, _ => rfl
  | g + 1, a, b => by
      simp only [boundaryWord, List.map_append, listProd_append, invPairEval]
      rw [listProd_map_f_boundaryWord E f hf1 hf g]
      congr 1
      simp only [List.map_cons, List.map_nil, listProd, mul_one, coboundary2,
        mul_inv_cancel, hf1, inv_one, mul_one]
      have hc1 := E.central_ker _ (hf (b (Fin.last g))) (f (a (Fin.last g))⁻¹)
      have hc2 := E.central_ker _ (hf (a (Fin.last g))) (f (a (Fin.last g))⁻¹)
      have hc3 := E.central_ker _ (hf (b (Fin.last g))) (f (b (Fin.last g))⁻¹)
      calc
        f (a (Fin.last g)) * (f (b (Fin.last g)) * (f (a (Fin.last g))⁻¹ * f (b (Fin.last g))⁻¹))
            = f (a (Fin.last g)) * ((f (b (Fin.last g)) * f (a (Fin.last g))⁻¹) * f (b (Fin.last g))⁻¹) := by group
        _ = f (a (Fin.last g)) * ((f (a (Fin.last g))⁻¹ * f (b (Fin.last g))) * f (b (Fin.last g))⁻¹) := by rw [hc1]
        _ = (f (a (Fin.last g)) * f (a (Fin.last g))⁻¹) * (f (b (Fin.last g)) * f (b (Fin.last g))⁻¹) := by group
        _ = (f (a (Fin.last g))⁻¹ * f (a (Fin.last g))) * (f (b (Fin.last g))⁻¹ * f (b (Fin.last g))) := by
              rw [hc2, hc3]

private theorem prove_part1 : Part1 := by
  intro Gtilde G _ _ E g β
  obtain ⟨atilde0, hat0⟩ := exists_lift_fin E g β.a
  obtain ⟨btilde0, hbt0⟩ := exists_lift_fin E g β.b
  let c0 : Gtilde := commProd g atilde0 btilde0
  have hc0 : IsCharClass E β c0 := by
    refine ⟨?_, ?_⟩
    · show E.p (commProd g atilde0 btilde0) = 1
      rw [map_commProd]
      have ha : (fun i => E.p (atilde0 i)) = β.a := funext hat0
      have hb : (fun i => E.p (btilde0 i)) = β.b := funext hbt0
      rw [ha, hb, β.rel]
    · intro atilde btilde ha hb
      exact commProd_lift_eq E g atilde btilde atilde0 btilde0
        (fun i => (ha i).trans (hat0 i).symm) (fun i => (hb i).trans (hbt0 i).symm)
  refine ⟨⟨c0, hc0, fun c hc => ?_⟩, fun c hc => ?_⟩
  · exact (hc.2 atilde0 btilde0 hat0 hbt0).symm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨⟨⟨atilde0, btilde0, hat0, hbt0, ?_, ?_⟩⟩, fun L => hc.2 L.atilde L.btilde L.covers_a L.covers_b⟩
      · intro i
        exact E.central_ker _ hc0.1 (atilde0 i)
      · intro i
        exact E.central_ker _ hc0.1 (btilde0 i)
    · constructor
      · rintro ⟨betaTilde, ha, hb⟩
        rw [← hc.2 betaTilde.a betaTilde.b ha hb, betaTilde.rel]
      · intro hc1
        refine ⟨⟨atilde0, btilde0, ?_⟩, hat0, hbt0⟩
        rw [hc.2 atilde0 btilde0 hat0 hbt0, hc1]
    · intro s hs hs1
      refine ⟨sectionCocycle_ker E s hs, sectionCocycle_cocycle E s hs, ?_⟩
      unfold fundamentalCycleEval
      rw [barPrefixEval_sectionCocycle s (boundaryWord g β.a β.b) 1]
      rw [listProd_boundaryWord g β.a β.b, β.rel, mul_one, hs1, one_mul, inv_one, mul_one]
      rw [listProd_map_s_boundaryWord E s hs hs1 g β.a β.b]
      rw [mul_inv_cancel_right]
      exact hc.2 (fun i => s (β.a i)) (fun i => s (β.b i)) (fun i => hs (β.a i)) (fun i => hs (β.b i))
    · intro f hf1 hf
      unfold fundamentalCycleEval
      rw [barPrefixEval_coboundary2 E f hf (boundaryWord g β.a β.b) 1]
      rw [listProd_boundaryWord g β.a β.b, β.rel, mul_one, hf1, mul_one, inv_one, mul_one]
      rw [listProd_map_f_boundaryWord E f hf1 hf g β.a β.b, mul_inv_cancel]

/-! ### Part 2 helpers: conjugation, functoriality, connected sum, Dehn twists, orientation reversal -/

private lemma commutator_conj {G : Type*} [Group G] (h x y : G) :
    commutator (h * x * h⁻¹) (h * y * h⁻¹) = h * commutator x y * h⁻¹ := by
  unfold commutator
  group

private lemma commProd_conj {G : Type*} [Group G] (h : G) :
    ∀ (g : Nat) (a b : Fin g → G),
      commProd g (fun i => h * a i * h⁻¹) (fun i => h * b i * h⁻¹) = h * commProd g a b * h⁻¹
  | 0, _, _ => by simp [commProd]
  | g + 1, a, b => by
      simp only [commProd, commutator_conj]
      rw [commProd_conj h g]
      group

private lemma commProd_add {G : Type*} [Group G] (g₁ : Nat) :
    ∀ (g₂ : Nat) (a b : Fin (g₁ + g₂) → G),
      commProd (g₁ + g₂) a b =
        commProd g₁ (fun i => a (Fin.castAdd g₂ i)) (fun i => b (Fin.castAdd g₂ i)) *
          commProd g₂ (fun j => a (Fin.natAdd g₁ j)) (fun j => b (Fin.natAdd g₁ j))
  | 0, a, b => by
      simp only [commProd, mul_one]
      rfl
  | g₂ + 1, a, b => by
      change commProd (g₁ + g₂) (fun i => a i.castSucc) (fun i => b i.castSucc) *
          commutator (a (Fin.last (g₁ + g₂))) (b (Fin.last (g₁ + g₂))) = _
      rw [commProd_add g₁ g₂ (fun i => a i.castSucc) (fun i => b i.castSucc)]
      simp only [commProd]
      rw [mul_assoc]
      rfl

private lemma commutator_dehn1 {G : Type*} [Group G] (x y : G) :
    commutator (x * y) y = commutator x y := by
  unfold commutator
  group

private lemma commutator_dehn2 {G : Type*} [Group G] (x y : G) :
    commutator x (y * x) = commutator x y := by
  unfold commutator
  group

private lemma commProd_congr_commutator {G : Type*} [Group G] :
    ∀ (g : Nat) (a₁ b₁ a₂ b₂ : Fin g → G),
      (∀ i, commutator (a₁ i) (b₁ i) = commutator (a₂ i) (b₂ i)) →
      commProd g a₁ b₁ = commProd g a₂ b₂
  | 0, _, _, _, _, _ => rfl
  | g + 1, a₁, b₁, a₂, b₂, h => by
      simp only [commProd]
      rw [commProd_congr_commutator g _ _ _ _ (fun i => h i.castSucc), h (Fin.last g)]

private lemma commProd_succ_zero {G : Type*} [Group G] :
    ∀ (g : Nat) (a b : Fin (g + 1) → G),
      commProd (g + 1) a b =
        commutator (a 0) (b 0) * commProd g (fun i => a i.succ) (fun i => b i.succ)
  | 0, a, b => by
      simp only [commProd, one_mul, mul_one]
      rfl
  | g + 1, a, b => by
      change commProd (g + 1) (fun i => a i.castSucc) (fun i => b i.castSucc) *
          commutator (a (Fin.last (g + 1))) (b (Fin.last (g + 1))) = _
      rw [commProd_succ_zero g (fun i => a i.castSucc) (fun i => b i.castSucc)]
      simp only [commProd, mul_assoc]
      rfl

private lemma commutator_swap_inv {G : Type*} [Group G] (x y : G) :
    commutator y x = (commutator x y)⁻¹ := by
  unfold commutator
  group

private lemma commProd_rev {G : Type*} [Group G] :
    ∀ (g : Nat) (a b : Fin g → G),
      commProd g (fun i => b i.rev) (fun i => a i.rev) = (commProd g a b)⁻¹
  | 0, _, _ => by simp [commProd]
  | g + 1, a, b => by
      change commProd g (fun i => b i.castSucc.rev) (fun i => a i.castSucc.rev) *
          commutator (b (Fin.last g).rev) (a (Fin.last g).rev) = (commProd (g + 1) a b)⁻¹
      have hcast : ∀ i : Fin g, i.castSucc.rev = i.rev.succ := by
        intro i; apply Fin.ext; simp [Fin.rev]; omega
      have hlast : (Fin.last g).rev = (0 : Fin (g + 1)) := by
        apply Fin.ext; simp [Fin.rev]
      have h1 :
          commProd g (fun i => b i.castSucc.rev) (fun i => a i.castSucc.rev) =
            (commProd g (fun i => a i.succ) (fun i => b i.succ))⁻¹ := by
        calc
          commProd g (fun i => b i.castSucc.rev) (fun i => a i.castSucc.rev)
              = commProd g (fun i => b i.rev.succ) (fun i => a i.rev.succ) := by
                  congr 1 <;> (funext i; rw [hcast i])
          _ = (commProd g (fun i => a i.succ) (fun i => b i.succ))⁻¹ :=
                commProd_rev g (fun i => a i.succ) (fun i => b i.succ)
      rw [h1, hlast, commutator_swap_inv, ← mul_inv_rev, ← commProd_succ_zero g a b]

private theorem prove_part2 : Part2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Conjugation invariance
    intro Gtilde G _ _ E g β c h hc
    have hrel : commProd g (fun i => h * β.a i * h⁻¹) (fun i => h * β.b i * h⁻¹) = 1 := by
      rw [commProd_conj, β.rel, mul_one, mul_inv_cancel]
    refine ⟨⟨fun i => h * β.a i * h⁻¹, fun i => h * β.b i * h⁻¹, hrel⟩,
      fun _ => rfl, fun _ => rfl, ?_⟩
    refine ⟨hc.1, fun atilde btilde ha hb => ?_⟩
    obtain ⟨htilde, hht⟩ := E.surj h
    obtain ⟨at0, hat0⟩ := exists_lift_fin E g β.a
    obtain ⟨bt0, hbt0⟩ := exists_lift_fin E g β.b
    have h1 := commProd_lift_eq E g atilde btilde
      (fun i => htilde * at0 i * htilde⁻¹) (fun i => htilde * bt0 i * htilde⁻¹)
      (fun i => by simp [ha i, map_mul, map_inv, hht, hat0 i])
      (fun i => by simp [hb i, map_mul, map_inv, hht, hbt0 i])
    rw [h1, commProd_conj, hc.2 at0 bt0 hat0 hbt0, ← E.central_ker c hc.1 htilde]
    group
  · -- Functoriality
    intro Gtilde₁ G₁ Gtilde₂ G₂ _ _ _ _ E₁ E₂ φtilde φ hcomm g β c hc
    have hrel : commProd g (fun i => φ (β.a i)) (fun i => φ (β.b i)) = 1 := by
      rw [← map_commProd, β.rel, map_one]
    refine ⟨⟨fun i => φ (β.a i), fun i => φ (β.b i), hrel⟩, fun _ => rfl, fun _ => rfl, ?_⟩
    refine ⟨?_, fun atilde btilde ha hb => ?_⟩
    · rw [hcomm, hc.1, map_one]
    · obtain ⟨at0, hat0⟩ := exists_lift_fin E₁ g β.a
      obtain ⟨bt0, hbt0⟩ := exists_lift_fin E₁ g β.b
      have h1 := commProd_lift_eq E₂ g atilde btilde
        (fun i => φtilde (at0 i)) (fun i => φtilde (bt0 i))
        (fun i => by rw [ha i, hcomm, hat0 i])
        (fun i => by rw [hb i, hcomm, hbt0 i])
      rw [h1, ← map_commProd, hc.2 at0 bt0 hat0 hbt0]
  · -- Additivity under connected sum
    intro Gtilde G _ _ E g₁ g₂ β₁ β₂ c₁ c₂ hc₁ hc₂
    let a : Fin (g₁ + g₂) → G := Fin.addCases β₁.a β₂.a
    let b : Fin (g₁ + g₂) → G := Fin.addCases β₁.b β₂.b
    have ha1 : ∀ i : Fin g₁, a (Fin.castAdd g₂ i) = β₁.a i := fun i => Fin.addCases_left i
    have hb1 : ∀ i : Fin g₁, b (Fin.castAdd g₂ i) = β₁.b i := fun i => Fin.addCases_left i
    have ha2 : ∀ j : Fin g₂, a (Fin.natAdd g₁ j) = β₂.a j := fun j => Fin.addCases_right j
    have hb2 : ∀ j : Fin g₂, b (Fin.natAdd g₁ j) = β₂.b j := fun j => Fin.addCases_right j
    have hrel : commProd (g₁ + g₂) a b = 1 := by
      rw [commProd_add]
      have hfa1 : (fun i => a (Fin.castAdd g₂ i)) = β₁.a := funext ha1
      have hfb1 : (fun i => b (Fin.castAdd g₂ i)) = β₁.b := funext hb1
      have hfa2 : (fun j => a (Fin.natAdd g₁ j)) = β₂.a := funext ha2
      have hfb2 : (fun j => b (Fin.natAdd g₁ j)) = β₂.b := funext hb2
      rw [hfa1, hfb1, hfa2, hfb2, β₁.rel, β₂.rel, mul_one]
    refine ⟨⟨a, b, hrel⟩, fun i => ⟨ha1 i, hb1 i⟩, fun j => ⟨ha2 j, hb2 j⟩, ?_⟩
    refine ⟨by rw [map_mul, hc₁.1, hc₂.1, mul_one], fun atilde btilde ha hb => ?_⟩
    rw [commProd_add]
    rw [hc₁.2 (fun i => atilde (Fin.castAdd g₂ i)) (fun i => btilde (Fin.castAdd g₂ i))
          (fun i => (ha _).trans (ha1 i)) (fun i => (hb _).trans (hb1 i))]
    rw [hc₂.2 (fun j => atilde (Fin.natAdd g₁ j)) (fun j => btilde (Fin.natAdd g₁ j))
          (fun j => (ha _).trans (ha2 j)) (fun j => (hb _).trans (hb2 j))]
  · -- Handle Dehn twist invariance
    intro Gtilde G _ _ E g β c k hc
    constructor
    · let a₁ : Fin g → G := fun i => if i = k then β.a i * β.b i else β.a i
      have hrel₁ : commProd g a₁ β.b = 1 := by
        rw [commProd_congr_commutator g a₁ β.b β.a β.b, β.rel]
        intro i
        dsimp [a₁]
        split_ifs
        · exact commutator_dehn1 (β.a i) (β.b i)
        · rfl
      refine ⟨⟨a₁, β.b, hrel₁⟩, fun _ => rfl, fun _ => rfl, ⟨hc.1, fun atilde btilde ha hb => ?_⟩⟩
      obtain ⟨at0, hat0⟩ := exists_lift_fin E g β.a
      obtain ⟨bt0, hbt0⟩ := exists_lift_fin E g β.b
      let at1 : Fin g → Gtilde := fun i => if i = k then at0 i * bt0 i else at0 i
      have h1 := commProd_lift_eq E g atilde btilde at1 bt0
        (fun i => by
          rw [ha i]
          dsimp [a₁, at1]
          split_ifs
          · rw [map_mul, hat0 i, hbt0 i]
          · rw [hat0 i])
        (fun i => (hb i).trans (hbt0 i).symm)
      rw [h1, commProd_congr_commutator g at1 bt0 at0 bt0, hc.2 at0 bt0 hat0 hbt0]
      intro i
      dsimp [at1]
      split_ifs
      · exact commutator_dehn1 (at0 i) (bt0 i)
      · rfl
    · let b₂ : Fin g → G := fun i => if i = k then β.b i * β.a i else β.b i
      have hrel₂ : commProd g β.a b₂ = 1 := by
        rw [commProd_congr_commutator g β.a b₂ β.a β.b, β.rel]
        intro i
        dsimp [b₂]
        split_ifs
        · exact commutator_dehn2 (β.a i) (β.b i)
        · rfl
      refine ⟨⟨β.a, b₂, hrel₂⟩, fun _ => rfl, fun _ => rfl, ⟨hc.1, fun atilde btilde ha hb => ?_⟩⟩
      obtain ⟨at0, hat0⟩ := exists_lift_fin E g β.a
      obtain ⟨bt0, hbt0⟩ := exists_lift_fin E g β.b
      let bt2 : Fin g → Gtilde := fun i => if i = k then bt0 i * at0 i else bt0 i
      have h1 := commProd_lift_eq E g atilde btilde at0 bt2
        (fun i => (ha i).trans (hat0 i).symm)
        (fun i => by
          rw [hb i]
          dsimp [b₂, bt2]
          split_ifs
          · rw [map_mul, hbt0 i, hat0 i]
          · rw [hbt0 i])
      rw [h1, commProd_congr_commutator g at0 bt2 at0 bt0, hc.2 at0 bt0 hat0 hbt0]
      intro i
      dsimp [bt2]
      split_ifs
      · exact commutator_dehn2 (at0 i) (bt0 i)
      · rfl
  · -- Orientation reversal
    intro Gtilde G _ _ E g β c hc
    have hrel : commProd g (fun i => β.b i.rev) (fun i => β.a i.rev) = 1 := by
      rw [commProd_rev, β.rel, inv_one]
    refine ⟨⟨fun i => β.b i.rev, fun i => β.a i.rev, hrel⟩, fun _ => ⟨rfl, rfl⟩, ?_⟩
    refine ⟨by rw [map_inv, hc.1, inv_one], fun atilde btilde ha hb => ?_⟩
    have h1 : commProd g atilde btilde =
        commProd g (fun i => (fun j => atilde j.rev) i.rev)
          (fun i => (fun j => btilde j.rev) i.rev) := by
      congr 1 <;> (funext i; simp)
    rw [h1, commProd_rev g (fun j => btilde j.rev) (fun j => atilde j.rev)]
    congr 1
    exact hc.2 (fun j => btilde j.rev) (fun j => atilde j.rev)
      (fun j => by simpa using hb j.rev) (fun j => by simpa using ha j.rev)

/-! ### Part 3 helpers: `S³(ℚ) → SO(3, ℚ)` spin double cover and Stiefel-Whitney realization -/

private lemma so3Ad_diag0 (q : UnitQuat) :
    (so3Ad q).m00 = q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z := by
  have h := q.norm_sq
  simp only [so3Ad]
  linarith

private lemma so3Ad_diag1 (q : UnitQuat) :
    (so3Ad q).m11 = q.w * q.w - q.x * q.x + q.y * q.y - q.z * q.z := by
  have h := q.norm_sq
  simp only [so3Ad]
  linarith

private lemma so3Ad_diag2 (q : UnitQuat) :
    (so3Ad q).m22 = q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z := by
  have h := q.norm_sq
  simp only [so3Ad]
  linarith

private lemma matMul_assoc (A B C : Mat3) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  rcases A with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases B with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases C with ⟨_, _, _, _, _, _, _, _, _⟩
  simp only [matMul, Mat3.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma matMul_one_left (A : Mat3) : matMul matOne A = A := by
  rcases A with ⟨_, _, _, _, _, _, _, _, _⟩
  simp only [matMul, matOne, Mat3.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma matMul_one_right (A : Mat3) : matMul A matOne = A := by
  rcases A with ⟨_, _, _, _, _, _, _, _, _⟩
  simp only [matMul, matOne, Mat3.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma so3Ad_one : so3Ad qOne = matOne := by
  simp only [so3Ad, qOne, matOne, Mat3.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma so3Ad_inv (q : UnitQuat) : so3Ad (qInv q) = matTranspose (so3Ad q) := by
  rcases q with ⟨w, x, y, z, _⟩
  simp only [so3Ad, qInv, matTranspose, Mat3.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma so3Ad_mul (p q : UnitQuat) :
    so3Ad (qMul p q) = matMul (so3Ad p) (so3Ad q) := by
  have hp := p.norm_sq
  have hq := q.norm_sq
  have hpq := (qMul p q).norm_sq
  have h00 := so3Ad_diag0 (qMul p q)
  have h11 := so3Ad_diag1 (qMul p q)
  have h22 := so3Ad_diag2 (qMul p q)
  have hp0 := so3Ad_diag0 p
  have hp1 := so3Ad_diag1 p
  have hp2 := so3Ad_diag2 p
  have hq0 := so3Ad_diag0 q
  have hq1 := so3Ad_diag1 q
  have hq2 := so3Ad_diag2 q
  have h_eq : ∀ a b : Mat3,
      a.m00 = b.m00 → a.m01 = b.m01 → a.m02 = b.m02 →
      a.m10 = b.m10 → a.m11 = b.m11 → a.m12 = b.m12 →
      a.m20 = b.m20 → a.m21 = b.m21 → a.m22 = b.m22 → a = b := by
    intro a b
    rcases a with ⟨_, _, _, _, _, _, _, _, _⟩
    rcases b with ⟨_, _, _, _, _, _, _, _, _⟩
    simp only [Mat3.mk.injEq]
    intro h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  apply h_eq
  · change (so3Ad (qMul p q)).m00 = (so3Ad p).m00 * (so3Ad q).m00 +
      (so3Ad p).m01 * (so3Ad q).m10 + (so3Ad p).m02 * (so3Ad q).m20
    rw [h00, hp0, hq0]; simp only [so3Ad, qMul]; ring
  · change (so3Ad (qMul p q)).m01 = (so3Ad p).m00 * (so3Ad q).m01 +
      (so3Ad p).m01 * (so3Ad q).m11 + (so3Ad p).m02 * (so3Ad q).m21
    rw [hp0, hq1]; simp only [so3Ad, qMul]; ring
  · change (so3Ad (qMul p q)).m02 = (so3Ad p).m00 * (so3Ad q).m02 +
      (so3Ad p).m01 * (so3Ad q).m12 + (so3Ad p).m02 * (so3Ad q).m22
    rw [hp0, hq2]; simp only [so3Ad, qMul]; ring
  · change (so3Ad (qMul p q)).m10 = (so3Ad p).m10 * (so3Ad q).m00 +
      (so3Ad p).m11 * (so3Ad q).m10 + (so3Ad p).m12 * (so3Ad q).m20
    rw [hp1, hq0]; simp only [so3Ad, qMul]; ring
  · change (so3Ad (qMul p q)).m11 = (so3Ad p).m10 * (so3Ad q).m01 +
      (so3Ad p).m11 * (so3Ad q).m11 + (so3Ad p).m12 * (so3Ad q).m21
    rw [h11, hp1, hq1]; simp only [so3Ad, qMul]; ring
  · change (so3Ad (qMul p q)).m12 = (so3Ad p).m10 * (so3Ad q).m02 +
      (so3Ad p).m11 * (so3Ad q).m12 + (so3Ad p).m12 * (so3Ad q).m22
    rw [hp1, hq2]; simp only [so3Ad, qMul]; ring
  · change (so3Ad (qMul p q)).m20 = (so3Ad p).m20 * (so3Ad q).m00 +
      (so3Ad p).m21 * (so3Ad q).m10 + (so3Ad p).m22 * (so3Ad q).m20
    rw [hp2, hq0]; simp only [so3Ad, qMul]; ring
  · change (so3Ad (qMul p q)).m21 = (so3Ad p).m20 * (so3Ad q).m01 +
      (so3Ad p).m21 * (so3Ad q).m11 + (so3Ad p).m22 * (so3Ad q).m21
    rw [hp2, hq1]; simp only [so3Ad, qMul]; ring
  · change (so3Ad (qMul p q)).m22 = (so3Ad p).m20 * (so3Ad q).m02 +
      (so3Ad p).m21 * (so3Ad q).m12 + (so3Ad p).m22 * (so3Ad q).m22
    rw [h22, hp2, hq2]; simp only [so3Ad, qMul]; ring

private lemma so3Ad_orth (q : UnitQuat) :
    matMul (matTranspose (so3Ad q)) (so3Ad q) = matOne := by
  rw [← so3Ad_inv q, ← so3Ad_mul (qInv q) q]
  have h : qMul (qInv q) q = qOne := inv_mul_cancel q
  rw [h, so3Ad_one]

private lemma so3Ad_det (q : UnitQuat) : matDet (so3Ad q) = 1 := by
  have h := q.norm_sq
  have h0 := so3Ad_diag0 q
  have h1 := so3Ad_diag1 q
  have h2 := so3Ad_diag2 q
  unfold matDet
  rw [h0, h1, h2]
  simp only [so3Ad]
  have hpoly :
      (q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z) *
          ((q.w * q.w - q.x * q.x + q.y * q.y - q.z * q.z) *
              (q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z) -
            2 * (q.y * q.z - q.w * q.x) * (2 * (q.y * q.z + q.w * q.x))) -
        2 * (q.x * q.y - q.w * q.z) *
          (2 * (q.x * q.y + q.w * q.z) *
              (q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z) -
            2 * (q.y * q.z - q.w * q.x) * (2 * (q.x * q.z - q.w * q.y))) +
        2 * (q.x * q.z + q.w * q.y) *
          (2 * (q.x * q.y + q.w * q.z) * (2 * (q.y * q.z + q.w * q.x)) -
            (q.w * q.w - q.x * q.x + q.y * q.y - q.z * q.z) *
              (2 * (q.x * q.z - q.w * q.y))) =
        (q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z) ^ 3 := by ring
  rw [hpoly, h]
  ring

private lemma so3Ad_eq_one_iff (q : UnitQuat) :
    so3Ad q = matOne ↔ q = qOne ∨ q = qNegOne := by
  constructor
  · intro h
    have h00 : 1 - 2 * (q.y * q.y + q.z * q.z) = 1 := congrArg Mat3.m00 h
    have h11 : 1 - 2 * (q.x * q.x + q.z * q.z) = 1 := congrArg Mat3.m11 h
    have h22 : 1 - 2 * (q.x * q.x + q.y * q.y) = 1 := congrArg Mat3.m22 h
    have hx2 : q.x * q.x = 0 := by linarith
    have hy2 : q.y * q.y = 0 := by linarith
    have hz2 : q.z * q.z = 0 := by linarith
    have hx : q.x = 0 := mul_self_eq_zero.mp hx2
    have hy : q.y = 0 := mul_self_eq_zero.mp hy2
    have hz : q.z = 0 := mul_self_eq_zero.mp hz2
    have hw2 : q.w * q.w = 1 := by
      have hn := q.norm_sq
      rw [hx2, hy2, hz2] at hn
      linarith
    have hfac : (q.w - 1) * (q.w + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hw1 | hwm1
    · left
      rcases q with ⟨w, x, y, z, _⟩
      simp only [qOne, UnitQuat.mk.injEq]
      exact ⟨by linarith, hx, hy, hz⟩
    · right
      rcases q with ⟨w, x, y, z, _⟩
      simp only [qNegOne, UnitQuat.mk.injEq]
      exact ⟨by linarith, hx, hy, hz⟩
  · rintro (rfl | rfl)
    · exact so3Ad_one
    · simp only [so3Ad, qNegOne, matOne, Mat3.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private def qI : UnitQuat := ⟨0, 1, 0, 0, by ring⟩
private def qJ : UnitQuat := ⟨0, 0, 1, 0, by ring⟩

private lemma commutator_qI_qJ : commutator qI qJ = qNegOne := by
  change qMul (qMul (qMul qI qJ) (qInv qI)) (qInv qJ) = qNegOne
  simp only [qMul, qInv, qI, qJ, qNegOne, UnitQuat.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma commProd_ones {G : Type*} [Group G] :
    ∀ g : Nat, commProd g (fun _ : Fin g => (1 : G)) (fun _ : Fin g => (1 : G)) = 1
  | 0 => rfl
  | g + 1 => by
      simp only [commProd, commProd_ones g, commutator, one_mul, inv_one]

private lemma commProd_first_only {G : Type*} [Group G] (x y : G) :
    ∀ g : Nat,
      commProd (g + 1)
        (fun i : Fin (g + 1) => if i.val = 0 then x else 1)
        (fun i : Fin (g + 1) => if i.val = 0 then y else 1) = commutator x y
  | 0 => by simp [commProd]
  | g + 1 => by
      change commProd (g + 1)
          (fun i : Fin (g + 1) => if i.castSucc.val = 0 then x else 1)
          (fun i : Fin (g + 1) => if i.castSucc.val = 0 then y else 1) *
        commutator (if (Fin.last (g + 1)).val = 0 then x else 1)
          (if (Fin.last (g + 1)).val = 0 then y else 1) = commutator x y
      have hcast :
          (fun i : Fin (g + 1) => if i.castSucc.val = 0 then x else (1 : G)) =
            (fun i : Fin (g + 1) => if i.val = 0 then x else 1) := by
        funext i; simp
      have hcast2 :
          (fun i : Fin (g + 1) => if i.castSucc.val = 0 then y else (1 : G)) =
            (fun i : Fin (g + 1) => if i.val = 0 then y else 1) := by
        funext i; simp
      rw [hcast, hcast2, commProd_first_only x y g]
      simp [commutator]

private theorem prove_part3 : Part3 := by
  refine ⟨fun q => ⟨so3Ad_orth q, so3Ad_det q⟩, ?_⟩
  let so3SpinGroup : Group SO3SpinImage :=
    { mul := fun A B => ⟨matMul A.val B.val, by
        rcases A.property with ⟨p, hp⟩
        rcases B.property with ⟨q, hq⟩
        rw [← hp, ← hq]
        exact ⟨qMul p q, so3Ad_mul p q⟩⟩
      one := ⟨matOne, ⟨qOne, so3Ad_one⟩⟩
      inv := fun A => ⟨matTranspose A.val, by
        rcases A.property with ⟨q, hq⟩
        rw [← hq]
        exact ⟨qInv q, so3Ad_inv q⟩⟩
      mul_assoc := fun A B C => Subtype.ext (matMul_assoc A.val B.val C.val)
      one_mul := fun A => Subtype.ext (matMul_one_left A.val)
      mul_one := fun A => Subtype.ext (matMul_one_right A.val)
      inv_mul_cancel := fun A => by
        rcases A with ⟨M, ⟨q, rfl⟩⟩
        exact Subtype.ext (so3Ad_orth q) }
  let _ : Group SO3SpinImage := so3SpinGroup
  let pHom : UnitQuat →* SO3SpinImage :=
    { toFun := fun q => ⟨so3Ad q, ⟨q, rfl⟩⟩
      map_one' := Subtype.ext so3Ad_one
      map_mul' := fun p q => Subtype.ext (so3Ad_mul p q) }
  let E : CentralExtension UnitQuat SO3SpinImage :=
    { p := pHom
      surj := fun M => by
        rcases M with ⟨mat, ⟨q, rfl⟩⟩
        exact ⟨q, rfl⟩
      central_ker := fun z hz x => by
        have hz' : so3Ad z = matOne := congrArg Subtype.val hz
        rcases (so3Ad_eq_one_iff z).mp hz' with rfl | rfl
        · change qMul qOne x = qMul x qOne
          rcases x with ⟨w, a, b, c, _⟩
          simp only [qMul, qOne, UnitQuat.mk.injEq]
          refine ⟨by ring, by ring, by ring, by ring⟩
        · change qMul qNegOne x = qMul x qNegOne
          rcases x with ⟨w, a, b, c, _⟩
          simp only [qMul, qNegOne, UnitQuat.mk.injEq]
          refine ⟨by ring, by ring, by ring, by ring⟩ }
  have hneg_ne : qNegOne ≠ qOne := by
    intro h
    have hw : (-1 : Rat) = 1 := congrArg UnitQuat.w h
    linarith
  have hker : ∀ q : UnitQuat, E.p q = 1 ↔ q = qOne ∨ q = qNegOne := by
    intro q
    constructor
    · intro h
      exact (so3Ad_eq_one_iff q).mp (congrArg Subtype.val h)
    · intro h
      exact Subtype.ext ((so3Ad_eq_one_iff q).mpr h)
  refine ⟨so3SpinGroup, E, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, hneg_ne, hker, ?_⟩
  intro g hg
  cases g with
  | zero => exact absurd hg (by decide)
  | succ g =>
      constructor
      · -- Trivial bundle w₂ = 0
        let betaTilde₀ : SurfaceRep (g + 1) UnitQuat :=
          ⟨fun _ => 1, fun _ => 1, commProd_ones (g + 1)⟩
        let β₀ : SurfaceRep (g + 1) SO3SpinImage :=
          ⟨fun _ => 1, fun _ => 1, commProd_ones (g + 1)⟩
        refine ⟨β₀, ?_, betaTilde₀, fun _ => map_one E.p, fun _ => map_one E.p⟩
        refine ⟨map_one E.p, fun atilde btilde ha hb => ?_⟩
        have h1 := commProd_lift_eq E (g + 1) atilde btilde (fun _ => 1) (fun _ => 1)
          (fun i => (ha i).trans (map_one E.p).symm)
          (fun i => (hb i).trans (map_one E.p).symm)
        rw [h1, commProd_ones (g + 1)]
        rfl
      · -- Non-trivial bundle w₂ = 1
        let at1 : Fin (g + 1) → UnitQuat := fun i => if i.val = 0 then qI else 1
        let bt1 : Fin (g + 1) → UnitQuat := fun i => if i.val = 0 then qJ else 1
        have hcp : commProd (g + 1) at1 bt1 = qNegOne := by
          dsimp [at1, bt1]
          rw [commProd_first_only qI qJ g, commutator_qI_qJ]
        have hrel₁ : commProd (g + 1) (fun i => E.p (at1 i)) (fun i => E.p (bt1 i)) = 1 := by
          rw [← map_commProd, hcp]
          exact (hker qNegOne).mpr (Or.inr rfl)
        let β₁ : SurfaceRep (g + 1) SO3SpinImage :=
          ⟨fun i => E.p (at1 i), fun i => E.p (bt1 i), hrel₁⟩
        have hc₁ : IsCharClass E β₁ qNegOne := by
          refine ⟨(hker qNegOne).mpr (Or.inr rfl), fun atilde btilde ha hb => ?_⟩
          rw [commProd_lift_eq E (g + 1) atilde btilde at1 bt1 ha hb, hcp]
        refine ⟨β₁, hc₁, ?_⟩
        rintro ⟨betaTilde₁, ha, hb⟩
        have hcontra : qNegOne = qOne := by
          have h1 := hc₁.2 betaTilde₁.a betaTilde₁.b ha hb
          rw [betaTilde₁.rel] at h1
          exact h1.symm
        exact hneg_ne hcontra

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_285248.main :=
  ⟨OMA.prove_part1, OMA.prove_part2, OMA.prove_part3⟩
