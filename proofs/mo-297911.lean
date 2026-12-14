import OMAStatements.S_mo_297911

/- References:
Joseph O'Rourke, Longest simple path through hypercube corners, 2018, https://mathoverflow.net/questions/297911
Adam P. Goucher and Gerhard Paseman, comments on Longest simple path through hypercube corners, 2018, https://mathoverflow.net/questions/297911
-/

-- Problem: mo-297911 (statement written in this run, statements/mo-297911.lean)
-- Credit: @julianibarz

namespace HypercubeProof
open OMA.S_mo_297911 CubeUpper CubeGeometry
open Finset
variable {d m : ℕ}

def bit (v : Vertex d) (i : Fin d) : ℝ := if v i then 1 else 0

lemma coordinate {x y : Vertex d} (t : ℝ) (i : Fin d) :
    ((1-t) • point x + t • point y).ofLp i = (1-t) * bit x i + t * bit y i := rfl

lemma coordinate_zero (x y : Vertex d) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (i : Fin d) :
    ((1-t) • point x + t • point y).ofLp i = 0 ↔ face x y i = some false := by
  rw [coordinate]
  unfold bit face
  cases hx : x i <;> cases hy : y i <;> simp <;> (intro h; linarith)

lemma coordinate_one (x y : Vertex d) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (i : Fin d) :
    ((1-t) • point x + t • point y).ofLp i = 1 ↔ face x y i = some true := by
  rw [coordinate]
  unfold bit face
  cases hx : x i <;> cases hy : y i <;> simp <;> (intro h; linarith)

lemma bit_injective (x y : Vertex d) (i : Fin d) (h : bit x i = bit y i) : x i = y i := by
  unfold bit at h
  cases hx : x i <;> cases hy : y i <;> simp_all

lemma point_injective : Function.Injective (point (d := d)) := by
  intro x y h
  funext i
  exact bit_injective x y i (congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp i) h)

lemma segment_cases {x y : Vertex d} {z : EuclideanSpace ℝ (Fin d)}
    (h : z ∈ segment ℝ (point x) (point y)) :
    z = point x ∨ z = point y ∨ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1-t) • point x + t • point y = z := by
  rw [segment_eq_image] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  rcases eq_or_lt_of_le h0 with rfl | h0
  · exact Or.inl (by simp)
  rcases eq_or_lt_of_le h1 with rfl | h1
  · exact Or.inr (Or.inl (by simp))
  exact Or.inr (Or.inr ⟨t, h0, h1, rfl⟩)

-- An interior point determines which coordinates of the face are fixed.
lemma face_same_at {x y u v : Vertex d} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : (1-s) • point x + s • point y = (1-t) • point u + t • point v) :
    face x y = face u v := by
  funext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp i) h
  have h0 := coordinate_zero x y hs0 hs1 i
  have h1 := coordinate_one x y hs0 hs1 i
  rw [hi, coordinate_zero u v ht0 ht1 i] at h0
  rw [hi, coordinate_one u v ht0 ht1 i] at h1
  cases ha : face x y i <;> cases hb : face u v i
  · rfl
  · rename_i b
    cases b <;> simp_all
  · rename_i a
    cases a <;> simp_all
  · rename_i a b
    cases a <;> cases b <;> simp_all

lemma interior_not_vertex {x y v : Vertex d} (hxy : x ≠ y) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) : (1-t) • point x + t • point y ≠ point v := by
  intro he
  apply hxy
  funext i
  have hi : ((1-t) • point x + t • point y).ofLp i = bit v i := congrArg
    (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp i) he
  have hf : face x y i = some (v i) := by
    cases hv : v i
    · exact (coordinate_zero x y h0 h1 i).1 (by simpa [bit, hv] using hi)
    · exact (coordinate_one x y h0 h1 i).1 (by simpa [bit, hv] using hi)
  unfold face at hf
  split at hf
  · assumption
  · contradiction

lemma center_eq {x y u v : Vertex d} (h : face x y = face u v) :
    (1-(1/2:ℝ)) • point x + (1/2:ℝ) • point y =
      (1-(1/2:ℝ)) • point u + (1/2:ℝ) • point v := by
  apply WithLp.ofLp_injective
  funext i
  rw [coordinate, coordinate]
  have hi := congrFun h i
  unfold face at hi
  unfold bit
  cases hx : x i <;> cases hy : y i <;> cases hu : u i <;> cases hv : v i <;>
    simp_all <;> norm_num

lemma ends_ne (p : Fin (m+1) → Vertex d) (hp : Function.Injective p) (i : Fin m) :
    p i.castSucc ≠ p i.succ := by
  intro h
  have := congrArg Fin.val (hp h)
  simp at this

lemma simple_iff (p : Fin (m+1) → Vertex d) (hp : Function.Injective p) :
    Simple p ↔ Function.Injective (edgeFaces p) := by
  constructor
  · intro h i j hij
    by_contra hn
    let z := (1-(1/2:ℝ)) • point (p i.castSucc) + (1/2:ℝ) • point (p i.succ)
    have hmem (a b : Vertex d) :
        (1-(1/2:ℝ)) • point a + (1/2:ℝ) • point b ∈ segment ℝ (point a) (point b) := by
      rw [segment_eq_image]
      exact ⟨1/2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hzi : z ∈ segment ℝ (point (p i.castSucc)) (point (p i.succ)) := hmem _ _
    have hzj : z ∈ segment ℝ (point (p j.castSucc)) (point (p j.succ)) := by
      change (1-(1/2:ℝ)) • point (p i.castSucc) + (1/2:ℝ) • point (p i.succ) ∈ _
      rw [center_eq hij]
      exact hmem _ _
    obtain ⟨k, _, _, hk⟩ := h i j hn z hzi hzj
    exact interior_not_vertex (ends_ne p hp i) (by norm_num) (by norm_num) hk
  · intro h i j hn z hzi hzj
    have hex {a b : Fin (m+1)} (ha : a = i.castSucc ∨ a = i.succ)
        (hb : b = j.castSucc ∨ b = j.succ)
        (hza : z = point (p a)) (hzb : z = point (p b)) :
        ∃ k : Fin (m+1), (k = i.castSucc ∨ k = i.succ) ∧
          (k = j.castSucc ∨ k = j.succ) ∧ z = point (p k) := by
      have hab : a = b := hp (point_injective (hza.symm.trans hzb))
      exact Exists.intro a ⟨ha, hab ▸ hb, hza⟩
    rcases segment_cases hzi with hi | hi | ⟨s, hs0, hs1, hs⟩ <;>
      rcases segment_cases hzj with hj | hj | ⟨t, ht0, ht1, ht⟩
    · exact hex (Or.inl rfl) (Or.inl rfl) hi hj
    · exact hex (Or.inl rfl) (Or.inr rfl) hi hj
    · exact (interior_not_vertex (ends_ne p hp j) ht0 ht1 (ht.trans hi)).elim
    · exact hex (Or.inr rfl) (Or.inl rfl) hi hj
    · exact hex (Or.inr rfl) (Or.inr rfl) hi hj
    · exact (interior_not_vertex (ends_ne p hp j) ht0 ht1 (ht.trans hi)).elim
    · exact (interior_not_vertex (ends_ne p hp i) hs0 hs1 (hs.trans hj)).elim
    · exact (interior_not_vertex (ends_ne p hp i) hs0 hs1 (hs.trans hj)).elim
    · exact (hn (h (face_same_at hs0 hs1 ht0 ht1 (hs.trans ht.symm)))).elim

lemma cube_dist (v w : Vertex d) : dist (point v) (point w) = Real.sqrt (dim (face v w)) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  unfold dim free
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  change dist (bit v i) (bit w i) ^ 2 = if face v w i = none then 1 else 0
  unfold bit face
  cases hv : v i <;> cases hw : w i <;> norm_num [hv, hw, Real.dist_eq, Option.some_ne_none]

end HypercubeProof

namespace HypercubeProof
open OMA.S_mo_297911 CubeUpper CubeGeometry
open Finset
variable {d m : ℕ}

lemma dim_le (f : Face d) : dim f ≤ d := by
  simpa [dim, free] using (Finset.card_filter_le (s := (univ : Finset (Fin d))) (fun i => f i = none))

lemma count_faces_bound (k : ℕ) :
    #((univ : Finset (Face d)).filter (fun f => dim f = k)) ≤ d.choose k * 2^(d-k) := by
  classical
  let A := (univ : Finset (Face d)).filter (fun f => dim f = k)
  let B := (univ : Finset (Fin d)).powersetCard k
  let e (f : A) : Σ s : B, (↥(s.valᶜ) → Bool) :=
    ⟨⟨free f, mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp f.property).2⟩⟩,
      fun i => (f.val i).getD false⟩
  have he : Function.Injective e := by
    intro f g h
    have hs : free f.val = free g.val :=
      congrArg (fun q : Σ s : B, (↥(s.valᶜ) → Bool) => q.1.val) h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ free f.val
    · have hj : i ∈ free g.val := hs ▸ hi
      simp only [free, mem_filter, mem_univ, true_and] at hi hj
      exact hi.trans hj.symm
    · have hget : (f.val i).getD false = (g.val i).getD false := by
        let eval (q : Σ s : B, (↥(s.valᶜ) → Bool)) : Bool :=
          if hq : i ∈ q.1.valᶜ then q.2 ⟨i, hq⟩ else false
        have hj : i ∉ free g.val := hs ▸ hi
        simpa [eval, e, hi, hj] using congrArg eval h
      have hj : i ∉ free g.val := hs ▸ hi
      simp only [free, mem_filter, mem_univ, true_and] at hi hj
      cases hf : f.val i <;> cases hg : g.val i <;> simp_all
  have hc := Fintype.card_le_of_injective e he
  rw [Fintype.card_coe, Fintype.card_sigma] at hc
  have hs (s : B) :
      Fintype.card (↥(s.valᶜ) → Bool) = 2^(d-k) := by
    have hk : #s.val = k := (mem_powersetCard.mp s.property).2
    simp [Fintype.card_coe, hk]
  simp only [hs, Finset.sum_const, nsmul_eq_mul, Fintype.card_coe,
    B, card_powersetCard, card_univ, Fintype.card_fin] at hc
  exact hc

lemma count_edges_bound (p : Fin (m+1) → Vertex d)
    (hp : Function.Injective (edgeFaces p)) (k : ℕ) :
    #(univ.filter (fun i => dim (edgeFaces p i) = k)) ≤ d.choose k * 2^(d-k) := by
  apply le_trans _ (count_faces_bound (d := d) k)
  exact Finset.card_le_card_of_injective (f := fun i =>
    ⟨edgeFaces p i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp i.property).2⟩⟩)
    (fun _ _ h => Subtype.ext (hp (congrArg Subtype.val h)))

lemma sum_dimensions (p : Fin (m+1) → Vertex d) (f : ℕ → ℝ) :
    (∑ i : Fin m, f (dim (edgeFaces p i))) =
      ∑ k ∈ range (d+1), (#(univ.filter (fun i => dim (edgeFaces p i) = k)) : ℝ) * f k := by
  symm
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin m)))
    (t := range (d+1)) (g := fun i => dim (edgeFaces p i))
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (dim_le _))) (fun i => f (dim (edgeFaces p i)))]
  apply sum_congr rfl
  intro k _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun i hi => congrArg f ((mem_filter.mp hi).2).symm)

lemma length_by_dimension (p : Fin (m+1) → Vertex d) :
    euclideanLength p = ∑ k ∈ range (d+1),
      (#(univ.filter (fun i => dim (edgeFaces p i) = k)) : ℝ) * Real.sqrt k := by
  unfold euclideanLength
  simp only [cube_dist]
  exact sum_dimensions p (fun k => Real.sqrt k)

-- Charge each edge at the threshold rate plus the excess for its face.
lemma upper (p : Fin (m+1) → Vertex d) (hp : Function.Injective p) (hs : Simple p)
    (t : ℕ) : euclideanLength p ≤ budget d t := by
  have hm' := Fintype.card_le_of_injective p hp
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hm'
  have hm : m ≤ 2^d-1 := by omega
  have hn : ∀ k, 0 ≤ extra t k := by
    intro k
    unfold extra
    split
    · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_lt ‹t < k›))
    · rfl
  calc
    euclideanLength p = ∑ i : Fin m, Real.sqrt (dim (edgeFaces p i)) := by
      unfold euclideanLength
      simp only [cube_dist, edgeFaces]
    _ ≤ ∑ i : Fin m, (Real.sqrt t + extra t (dim (edgeFaces p i))) := by
      apply sum_le_sum
      intro i _
      unfold extra
      split
      · linarith
      · rw [add_zero]
        apply Real.sqrt_le_sqrt
        exact_mod_cast (Nat.le_of_not_gt ‹¬ t < _›)
    _ = (m:ℝ)*Real.sqrt t + ∑ k ∈ range (d+1),
        (#(univ.filter (fun i => dim (edgeFaces p i) = k)) : ℝ) * extra t k := by
      rw [sum_add_distrib, sum_dimensions]
      simp
    _ ≤ budget d t := by
      unfold budget
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.sqrt_nonneg _)
      · exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast count_edges_bound p ((simple_iff p hp).mp hs) k) (hn k))

end HypercubeProof

namespace HypercubeProof
open OMA.S_mo_297911 CubeUpper CubeGeometry

-- The recursive state tracks the unused vertices and the faces already taken.
def allowed {V F : Type*} [DecidableEq V] [DecidableEq F] (f : V → V → F)
    (n : ℕ) (x : V) (U : Finset V) (S : Finset F) (p : List V) : Prop :=
  p.length = n ∧ (x :: p).Nodup ∧ (CubeDP.faces f x p).Nodup ∧
    (∀ y ∈ p, y ∈ U) ∧ (∀ c ∈ CubeDP.faces f x p, c ∉ S)

lemma allowed_cons {V F : Type*} [DecidableEq V] [DecidableEq F] {f : V → V → F}
    {n : ℕ} {x y : V} {U : Finset V} {S : Finset F} {p : List V} (hx : x ∉ U) :
    allowed f (n+1) x U S (y :: p) ↔
      y ∈ U ∧ f x y ∉ S ∧ allowed f n y (U.erase y) (insert (f x y) S) p := by
  simp only [allowed, List.length_cons, Nat.add_right_cancel_iff, List.nodup_cons,
    CubeDP.faces, List.mem_cons, forall_eq_or_imp, Finset.mem_erase, Finset.mem_insert,
    not_or]
  constructor
  · rintro ⟨hl, ⟨_, hy, hp⟩, ⟨hf, hn⟩, ⟨hu, hau⟩, hs, has⟩
    exact ⟨hu, hs, hl, ⟨hy, hp⟩, hn, fun a ha => ⟨fun e => hy (e ▸ ha), hau a ha⟩,
      fun a ha => ⟨fun e => hf (e ▸ ha), has a ha⟩⟩
  · rintro ⟨hu, hs, hl, ⟨hy, hp⟩, hn, hU, hS⟩
    refine ⟨hl, ⟨⟨fun e => hx (e ▸ hu), fun h => hx (hU x h).2⟩, hy, hp⟩,
      ⟨fun h => (hS _ h).1 rfl, hn⟩, ⟨hu, fun a ha => (hU a ha).2⟩,
      hs, fun a ha => (hS a ha).2⟩

lemma best_correct {V F : Type*} [DecidableEq V] [DecidableEq F]
    (f : V → V → F) (D : V → V → ℝ) (n : ℕ) (x : V) (U : Finset V)
    (S : Finset F) (hx : x ∉ U) :
    (∀ w, CubeDP.best f D n x U S = some w → allowed f n x U S w ∧
      ∀ v, allowed f n x U S v → CubeDP.weight D x v ≤ CubeDP.weight D x w) ∧
    (CubeDP.best f D n x U S = none ↔ ¬ ∃ v, allowed f n x U S v) := by
  induction n generalizing x U S with
  | zero =>
    constructor
    · intro w hw
      have h : w = [] := Option.some.inj hw.symm
      subst w
      constructor
      · simp [allowed, CubeDP.faces]
      · intro v hv
        have he : v = [] := List.length_eq_zero_iff.mp hv.1
        rw [he]
    · simp only [CubeDP.best, reduceCtorEq, false_iff, not_not]
      exact ⟨[], by simp [allowed, CubeDP.faces]⟩
  | succ n ih =>
    let C := U.toList.filterMap (fun y => if f x y ∈ S then none else
      (CubeDP.best f D n y (U.erase y) (insert (f x y) S)).map (y :: ·))
    change (∀ w, C.argmax (CubeDP.weight D x) = some w → _ ) ∧
      (C.argmax (CubeDP.weight D x) = none ↔ _)
    have recGood (y : V) := ih y (U.erase y) (insert (f x y) S) (by simp)
    have sound {w : List V} (hw : w ∈ C) : allowed f (n+1) x U S w := by
      obtain ⟨y, hy, eq⟩ := List.mem_filterMap.mp hw
      by_cases hc : f x y ∈ S
      · simp [hc] at eq
      · cases e : CubeDP.best f D n y (U.erase y) (insert (f x y) S) with
        | none => simp [hc, e] at eq
        | some p =>
          simp [hc, e] at eq
          subst w
          exact (allowed_cons hx).2 ⟨Finset.mem_toList.mp hy, hc, ((recGood y).1 p e).1⟩
    have dominate {v : List V} (hv : allowed f (n+1) x U S v) :
        ∃ w ∈ C, CubeDP.weight D x v ≤ CubeDP.weight D x w := by
      cases v with
      | nil => simp [allowed] at hv
      | cons y p =>
        obtain ⟨hy, hc, hp⟩ := (allowed_cons hx).1 hv
        cases e : CubeDP.best f D n y (U.erase y) (insert (f x y) S) with
        | none => exact ((recGood y).2.mp e ⟨p, hp⟩).elim
        | some q =>
          refine ⟨y :: q, List.mem_filterMap.mpr ⟨y, Finset.mem_toList.mpr hy, ?_⟩, ?_⟩
          · simp [hc, e]
          · simpa only [CubeDP.weight] using add_le_add_right (((recGood y).1 q e).2 p hp) (D x y)
    constructor
    · intro w hw
      have hm : w ∈ C.argmax (CubeDP.weight D x) := by rw [hw]; rfl
      refine ⟨sound (List.argmax_mem hm), fun v hv => ?_⟩
      obtain ⟨u, hu, hle⟩ := dominate hv
      exact hle.trans (List.le_of_mem_argmax hu hm)
    · rw [List.argmax_eq_none]
      constructor
      · rintro h ⟨v, hv⟩
        obtain ⟨w, hw, _⟩ := dominate hv
        simp [h] at hw
      · intro h
        cases e : C with
        | nil => rfl
        | cons w ws =>
          exact (h ⟨w, sound (by simp [e])⟩).elim

lemma tail_correct (d n : ℕ) (x : Vertex d) :
    (∀ w, bestTail n x = some w → legalTail n x w ∧
      ∀ v, legalTail n x v → tailLength x v ≤ tailLength x w) ∧
    (bestTail n x = none ↔ ¬ ∃ v, legalTail n x v) := by
  have h := best_correct face (fun a b => dist (point a) (point b)) n x
    (Finset.univ.erase x) ∅ (by simp)
  have hlegal (p : List (Vertex d)) :
      allowed face n x (Finset.univ.erase x) ∅ p ↔ legalTail n x p := by
    unfold allowed legalTail
    constructor
    · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩
    · rintro ⟨hl, hn, hf⟩
      refine ⟨hl, hn, hf, ?_, by simp⟩
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun e => (List.nodup_cons.mp hn).1 (e ▸ hy), Finset.mem_univ _⟩
  simpa only [bestTail, tailLength, hlegal] using h

end HypercubeProof

namespace HypercubeProof
open OMA.S_mo_297911 CubeUpper CubeGeometry
open Finset

lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  by_cases h : x.val = 0
  · exact Or.inl ((ZMod.val_eq_zero x).mp h)
  · right
    apply ZMod.val_injective 2
    rw [ZMod.val_one]
    have := ZMod.val_lt x
    omega

def binaryReduction (x : ZMod 2) : Bool := decide (x ≠ 0)

lemma binaryReduction_inj : Function.Injective binaryReduction := by
  intro x y h
  rcases zmod_two_cases x with rfl | rfl <;>
    rcases zmod_two_cases y with rfl | rfl <;> simp [binaryReduction] at h ⊢

section Coordinates
variable {K : Type*} [Field K] [Module (ZMod 2) K]
variable {d : ℕ}

def supportAt (E : K ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (x : K) : Finset (Fin d) :=
  univ.filter (fun j => E x j ≠ 0)

lemma supportAt_inj (E : K ≃ₗ[ZMod 2] (Fin d → ZMod 2)) :
    Function.Injective (supportAt E) := by
  intro x y h
  apply E.injective
  funext j
  apply binaryReduction_inj
  have hi := Finset.ext_iff.mp h j
  simp only [supportAt, mem_filter, mem_univ, true_and] at hi
  simp [binaryReduction, hi]

lemma supportAt_onto (E : K ≃ₗ[ZMod 2] (Fin d → ZMod 2)) :
    Function.Surjective (supportAt E) := by
  classical
  intro s
  refine ⟨E.symm (fun j => if j ∈ s then 1 else 0), ?_⟩
  ext j
  simp only [supportAt, mem_filter, mem_univ, true_and, LinearEquiv.apply_symm_apply]
  by_cases h : j ∈ s <;> simp [h]

lemma supportAt_zero (E : K ≃ₗ[ZMod 2] (Fin d → ZMod 2)) :
    supportAt E 0 = ∅ := by
  ext j
  simp [supportAt]

def coordVertex (E : K ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (x : K) : Vertex d :=
  fun j => binaryReduction (E x j)

lemma coordVertex_inj (E : K ≃ₗ[ZMod 2] (Fin d → ZMod 2)) :
    Function.Injective (coordVertex E) := by
  intro x y h
  apply E.injective
  funext j
  exact binaryReduction_inj (congrFun h j)

lemma face_none_iff (x y : Vertex d) (i : Fin d) :
    face x y i = none ↔ x i ≠ y i := by
  unfold face
  split <;> simp_all

lemma free_coordVertex (E : K ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (x y : K) :
    free (face (coordVertex E x) (coordVertex E y)) = supportAt E (x+y) := by
  ext j
  change j ∈ univ.filter (fun i => face (coordVertex E x) (coordVertex E y) i = none) ↔
    j ∈ univ.filter (fun i => E (x+y) i ≠ 0)
  simp only [mem_filter, mem_univ, true_and, face_none_iff, coordVertex,
    map_add, Pi.add_apply]
  have hzero : E x j + E y j = 0 ↔ E x j = E y j := CharTwo.add_eq_zero
  have hbit : binaryReduction (E x j) = binaryReduction (E y j) ↔ E x j = E y j :=
    ⟨fun h => binaryReduction_inj h, congrArg binaryReduction⟩
  exact (not_congr hbit).trans (not_congr hzero).symm

lemma basis_for_two [Finite K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) (hrank : Module.finrank (ZMod 2) K = d) :
    ∃ (E : K ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (i j : Fin d),
      supportAt E x = {i} ∧ supportAt E y = {j} := by
  classical
  let f : Fin 2 → K := ![x, y]
  have hf : LinearIndependent (ZMod 2) f := by
    rw [linearIndependent_fin2]
    refine ⟨hy, fun a => ?_⟩
    change a • y ≠ x
    rcases zmod_two_cases a with rfl | rfl
    · simpa using hx.symm
    · simpa using hxy.symm
  let h := hf.linearIndepOn_id
  let I := h.extend (Set.subset_univ _)
  let _ : Fintype I := Fintype.ofFinite _
  let B : Module.Basis I (ZMod 2) K := Module.Basis.extend h
  have hc : Fintype.card I = d := (Module.finrank_eq_card_basis B).symm.trans hrank
  let e : I ≃ Fin d := Fintype.equivOfCardEq (by simpa using hc)
  let B' := B.reindex e
  let i : I := ⟨x, h.subset_extend (Set.subset_univ _) (Set.mem_range_self (0 : Fin 2))⟩
  let j : I := ⟨y, h.subset_extend (Set.subset_univ _) (Set.mem_range_self (1 : Fin 2))⟩
  have b_i : B' (e i) = x := by
    rw [show B' (e i) = B i by simp [B']]
    exact Module.Basis.extend_apply_self h i
  have b_j : B' (e j) = y := by
    rw [show B' (e j) = B j by simp [B']]
    exact Module.Basis.extend_apply_self h j
  refine ⟨B'.equivFun, e i, e j, ?_, ?_⟩
  · rw [← b_i]
    ext k
    simp [supportAt, Module.Basis.equivFun_self, eq_comm]
  · rw [← b_j]
    ext k
    simp [supportAt, Module.Basis.equivFun_self, eq_comm]

end Coordinates

lemma one_bit_face {d : ℕ} (x y a b : Vertex d) (j : Fin d) (hx : ∀ i, x i = false)
    (h : face x y = face a b) (hf : free (face x y) = {j}) : x = a ∨ x = b := by
  have he (i : Fin d) (hi : i ≠ j) : x i = a i ∧ x i = b i := by
    have hne : face x y i ≠ none := by
      intro hnone
      have hm : i ∈ free (face x y) := mem_filter.mpr ⟨mem_univ _, hnone⟩
      rw [hf, mem_singleton] at hm
      exact hi hm
    have hcoord := congrFun h i
    have hxy : x i = y i := by
      by_contra hn
      exact hne ((face_none_iff x y i).2 hn)
    have hab : a i = b i := by
      by_contra hn
      exact hne (hcoord.trans ((face_none_iff a b i).2 hn))
    have hxa : x i = a i := Option.some.inj (by simpa only [face, if_pos hxy, if_pos hab] using hcoord)
    exact ⟨hxa, hxa.trans hab⟩
  have hne : a j ≠ b j := by
    have hm : j ∈ free (face a b) := by rw [← h, hf]; exact mem_singleton_self _
    have hnone := (mem_filter.mp hm).2
    intro heq
    simp [face, heq] at hnone
  by_cases hj : a j = false
  · left
    funext i
    by_cases hi : i = j
    · subst i
      exact (hx j).trans hj.symm
    · exact (he i hi).1
  · right
    have hbj : b j = false := by
      cases ha : a j <;> cases hb : b j <;> simp_all
    funext i
    by_cases hi : i = j
    · subst i
      exact (hx j).trans hbj.symm
    · exact (he i hi).2

lemma binomial_count {d m : ℕ} (p : Fin (m+1) → Vertex d)
    (s : Fin m → Finset (Fin d)) (hi : Function.Injective s)
    (hs : ∀ T : Finset (Fin d), T ≠ ∅ → ∃ i, s i = T)
    (hd : ∀ i, (s i).card = dim (edgeFaces p i)) (k : ℕ) (hk : 0 < k) :
    #(univ.filter (fun i => dim (edgeFaces p i) = k)) = d.choose k := by
  calc
    _ = #((univ : Finset (Fin d)).powersetCard k) := ?_
    _ = d.choose k := by simp
  apply card_bij (i := fun i _ => s i)
  · intro i hi'
    exact mem_powersetCard.mpr ⟨subset_univ _, (hd i).trans (mem_filter.mp hi').2⟩
  · intro i _ j _ hij
    exact hi hij
  · intro T hT
    have hTk := (mem_powersetCard.mp hT).2
    have hne : T ≠ ∅ := by
      intro h0
      rw [h0, card_empty] at hTk
      omega
    obtain ⟨i, h⟩ := hs T hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, (hd i).symm.trans (by rw [h, hTk])⟩, h⟩

lemma length_binomial {d m : ℕ} (p : Fin (m+1) → Vertex d)
    (h : ∀ k : ℕ, 0 < k →
      #(univ.filter (fun i => dim (edgeFaces p i) = k)) = d.choose k) :
    euclideanLength p = ∑ k ∈ range (d+1), (d.choose k : ℝ) * Real.sqrt k := by
  rw [length_by_dimension]
  apply sum_congr rfl
  intro k _
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp
  · rw [h _ hk]

-- The finite-field power cycle has each nonzero difference once. Replacing
-- its closing edge by an edge from zero preserves the histogram in the chosen basis.
lemma field_path (d : ℕ) (hd : 2 ≤ d) :
    ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧ Simple p ∧
      (∀ k : ℕ, 0 < k → #(univ.filter (fun i => dim (edgeFaces p i) = k)) = d.choose k) ∧
      euclideanLength p = ∑ k ∈ range (d+1), (d.choose k : ℝ) * Real.sqrt k := by
  classical
  let K := GaloisField 2 d
  let _ : Fintype K := Fintype.ofFinite K
  let n := 2^d-1
  have hd0 : d ≠ 0 := by omega
  have hn : 1 < n := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd
    change 4 ≤ 2^d at hpow
    omega
  have hcK : Fintype.card K = 2^d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 d hd0
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have horder : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hcK]
  let a : K := g
  have ha0 : a ≠ 0 := g.ne_zero
  have ha1 : a ≠ 1 := by
    intro he
    have heg : g = 1 := Units.val_injective he
    rw [heg, orderOf_one] at horder
    omega
  have powinj {i j : ℕ} (hi : i < n) (hj : j < n) (h : a^i = a^j) : i = j := by
    apply pow_injOn_Iio_orderOf (x := g) (show i < orderOf g by rwa [horder])
      (show j < orderOf g by rwa [horder])
    apply Units.val_injective
    simpa [Units.val_pow_eq_pow_val, a] using h
  let c : K := 1+a
  have hc : c ≠ 0 := fun h => ha1 (CharTwo.add_eq_zero.mp h).symm
  let z : K := c*a^(n-1)
  have hz0 : z ≠ 0 := mul_ne_zero hc (pow_ne_zero _ ha0)
  have hz1 : (1:K) ≠ z := by
    intro he
    have ha : a^n = 1 := by
      rw [← horder]
      have h := congrArg (fun u : Kˣ => (u : K)) (pow_orderOf_eq_one g)
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, a] using h
    have haz : a^(n-1) * a = 1 := by rw [← pow_succ, show n-1+1=n by omega, ha]
    have hzmul : z*a = c := by simp [z, mul_assoc, haz]
    rw [← he, one_mul] at hzmul
    have h0 : (0:K) + a = 1 + a := by rw [zero_add]; exact hzmul
    exact zero_ne_one (add_right_cancel h0)
  obtain ⟨E, i0, i1, hs0, hs1⟩ :=
    basis_for_two (1 : K) z one_ne_zero hz0 hz1 (GaloisField.finrank 2 hd0)
  let w : Fin (n+1) → K := Fin.cases 0 (fun i : Fin n => a^i.val)
  let p : Fin (n+1) → Vertex d := coordVertex E ∘ w
  have hw : Function.Injective w := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro _; rfl
    · intro h
      exact (pow_ne_zero j'.val ha0 (by simpa [w] using h.symm)).elim
    · intro h
      exact (pow_ne_zero i'.val ha0 (by simpa [w] using h)).elim
    · intro h
      have he := powinj i'.isLt j'.isLt (by simpa [w] using h)
      exact congrArg Fin.succ (Fin.ext he)
  have hp := (coordVertex_inj E).comp hw
  let v (i : Fin n) : ℕ := if i.val = 0 then n-1 else i.val-1
  have hv (i : Fin n) : v i < n := by unfold v; split <;> have := i.isLt <;> omega
  have hvi : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    unfold v at hij
    split at hij <;> split at hij <;> have := i.isLt <;> have := j.isLt <;> omega
  let b (i : Fin n) : K := c*a^(v i)
  have hbi : Function.Injective b := by
    intro i j h
    exact hvi (powinj (hv i) (hv j) (mul_left_cancel₀ hc h))
  have hbn (i : Fin n) : b i ≠ 0 := mul_ne_zero hc (pow_ne_zero _ ha0)
  have hbonto : ∀ x : K, x ≠ 0 → ∃ i, b i = x := by
    intro x hx
    let f (i : Fin n) : {x : K // x ≠ 0} := ⟨b i, hbn i⟩
    have hcard : Fintype.card (Fin n) = Fintype.card {x : K // x ≠ 0} := by
      rw [Fintype.card_subtype_compl (fun x : K => x = 0), hcK,
        Fintype.card_subtype_eq, Fintype.card_fin]
    obtain ⟨i, hi⟩ := (Fintype.bijective_iff_injective_and_card f).2
      ⟨fun u v h => hbi (congrArg Subtype.val h), hcard⟩ |>.2 ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have edge0 (i : Fin n) (hi : i.val = 0) :
      w i.castSucc = 0 ∧ w i.succ = 1 ∧ b i = z := by
    have hcast : i.castSucc = 0 := Fin.ext hi
    simp [w, hcast, hi, b, v, z]
  have edgeN (i : Fin n) (hi : i.val ≠ 0) :
      w i.castSucc + w i.succ = b i := by
    obtain h | ⟨j, h⟩ := Fin.eq_zero_or_eq_succ i.castSucc
    · exact (hi (congrArg Fin.val h)).elim
    have hj : j.val = i.val-1 := by
      have h' := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at h'
      omega
    simp only [w, h, Fin.cases_succ, b, v, if_neg hi]
    rw [← hj, show i.val = j.val+1 by omega, pow_succ]
    dsimp [c]
    ring
  have hfree (i : Fin n) :
      free (edgeFaces p i) = supportAt E (w i.castSucc + w i.succ) :=
    free_coordVertex E _ _
  have hfirst (i : Fin n) (hi : i.val = 0) : free (edgeFaces p i) = {i0} := by
    obtain ⟨h0, h1, _⟩ := edge0 i hi
    rw [hfree, h0, h1, zero_add, hs0]
  have hF : Function.Injective (edgeFaces p) := by
    intro i j hij
    have forbid {i j : Fin n} (hi : i.val = 0) (hj : j.val ≠ 0)
        (he : edgeFaces p i = edgeFaces p j) : False := by
      have hz (k : Fin d) : p i.castSucc k = false := by
        change binaryReduction (E (w i.castSucc) k) = false
        rw [(edge0 i hi).1, map_zero]
        rfl
      rcases one_bit_face _ _ _ _ i0 hz he (hfirst i hi) with h | h
      · exact hj ((congrArg Fin.val (hp h)).symm.trans hi)
      · have e := congrArg Fin.val (hp h)
        simp only [Fin.val_succ, Fin.val_castSucc] at e
        omega
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · exact (forbid hi hj hij).elim
    · exact (forbid hj hi hij.symm).elim
    · apply hbi
      apply supportAt_inj E
      rw [← edgeN i hi, ← edgeN j hj, ← hfree, ← hfree, hij]
  let s (i : Fin n) := supportAt E (b i)
  have hdim (i : Fin n) : (s i).card = dim (edgeFaces p i) := by
    unfold dim s
    by_cases hi : i.val = 0
    · rw [(edge0 i hi).2.2, hs1, hfirst i hi]
      simp
    · rw [hfree, edgeN i hi]
  have hsonto (T : Finset (Fin d)) (ht : T ≠ ∅) : ∃ i, s i = T := by
    obtain ⟨x, hx⟩ := supportAt_onto E T
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact ht (hx.symm.trans (supportAt_zero E))
    obtain ⟨i, hi⟩ := hbonto x hx0
    exact ⟨i, (congrArg (supportAt E) hi).trans hx⟩
  have hcounts := binomial_count p s ((supportAt_inj E).comp hbi) hsonto hdim
  exact ⟨p, hp, (simple_iff p hp).2 hF, hcounts, length_binomial p hcounts⟩

end HypercubeProof

namespace HypercubeProof
open OMA.S_mo_297911 CubeUpper CubeGeometry
open Finset

-- Verify distinct codes using one bit per code.
def distinctBits : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, mask => !mask.testBit x && distinctBits xs (mask ||| (1 <<< x))

lemma distinctBits_sound {xs : List ℕ} {mask : ℕ} (h : distinctBits xs mask = true) :
    xs.Nodup ∧ ∀ x ∈ xs, mask.testBit x = false := by
  induction xs generalizing mask with
  | nil => simp
  | cons x xs ih =>
    rw [distinctBits, Bool.and_eq_true] at h
    obtain ⟨hn, hh⟩ := ih h.2
    have ha (a : ℕ) (ha : a ∈ xs) : mask.testBit a = false ∧ x ≠ a := by
      simpa [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] using hh a ha
    have hx : mask.testBit x = false := by simpa using h.1
    refine ⟨List.nodup_cons.mpr ⟨fun hm => (ha x hm).2 rfl, hn⟩, ?_⟩
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hx
    · exact (ha a hm).1

def vertexCode {d : ℕ} (a : ℕ) : Vertex d := fun i => a.testBit i

lemma encoded_vertex_injective {d a b : ℕ} (ha : a < 2^d) (hb : b < 2^d)
    (h : vertexCode (d := d) a = vertexCode b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · exact congrFun h ⟨i, hi⟩
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow), Nat.testBit_lt_two_pow (hb.trans_le hpow)]

def edgeCode (d a b : ℕ) : ℕ := ((a ^^^ b) <<< d) ||| (a &&& b)

lemma encoded_face_eq {d a b c e : ℕ}
    (ha : a < 2^d) (hb : b < 2^d) (hc : c < 2^d) (he : e < 2^d)
    (h : face (vertexCode (d := d) a) (vertexCode b) = face (vertexCode c) (vertexCode e)) :
    edgeCode d a b = edgeCode d c e := by
  have hx : a ^^^ b = c ^^^ e := by
    apply encoded_vertex_injective (Nat.xor_lt_two_pow ha hb) (Nat.xor_lt_two_pow hc he)
      (d := d)
    funext i
    have hi := congrFun h i
    simp only [face, vertexCode] at hi ⊢
    rw [Nat.testBit_xor, Nat.testBit_xor]
    cases h₁ : a.testBit i <;> cases h₂ : b.testBit i <;>
      cases h₃ : c.testBit i <;> cases h₄ : e.testBit i <;> simp_all
  have hy : a &&& b = c &&& e := by
    apply encoded_vertex_injective (Nat.and_lt_two_pow a hb) (Nat.and_lt_two_pow c he)
      (d := d)
    funext i
    have hi := congrFun h i
    simp only [face, vertexCode] at hi ⊢
    rw [Nat.testBit_and, Nat.testBit_and]
    cases h₁ : a.testBit i <;> cases h₂ : b.testBit i <;>
      cases h₃ : c.testBit i <;> cases h₄ : e.testBit i <;> simp_all
  simp [edgeCode, hx, hy]

lemma countP_ofFn {α : Type*} {n : ℕ} (p : α → Bool) (f : Fin n → α) :
    (List.ofFn f).countP p = ∑ i, if p (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih, add_comm]

def edgeDim (d a b : ℕ) : ℕ :=
  (List.ofFn fun i : Fin d => (a ^^^ b).testBit i).countP id

lemma encoded_dim (d a b : ℕ) :
    dim (face (vertexCode (d := d) a) (vertexCode b)) = edgeDim d a b := by
  unfold dim free edgeDim
  rw [Finset.card_filter, countP_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [id, face, vertexCode, Nat.testBit_xor]
  have h (x y : Bool) :
      (if (if x = y then some x else none) = none then (1:ℕ) else 0) =
        if (x ^^ y) = true then 1 else 0 := by
    cases x <;> cases y <;> rfl
  exact h (a.testBit i) (b.testBit i)

lemma ofFn_edges {α β : Type*} {m : ℕ} (l : List α) (hl : l.length = m+1)
    (f : α → α → β) :
    List.ofFn (fun i : Fin m => f (l.get (Fin.cast hl.symm i.castSucc))
      (l.get (Fin.cast hl.symm i.succ))) = l.zipWith f l.tail := by
  apply List.ext_getElem
  · simp [List.length_zipWith, List.length_tail, hl]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_zipWith, List.getElem_tail]
    rfl

def dimCounts (d : ℕ) (l : List ℕ) : List ℕ :=
  let dims := l.zipWith (edgeDim d) l.tail
  List.ofFn (fun k : Fin (d+1) => dims.countP (fun j => j == k.val))

lemma certificate {d m t : ℕ} {L : ℝ} (l : List ℕ) (hl : l.length = m+1)
    (hm : m+1 = 2^d) (hb : l.all (fun a => decide (a < 2^d)) = true)
    (hv : distinctBits l 0 = true)
    (hf : distinctBits (l.zipWith (edgeCode d) l.tail) 0 = true)
    (counts : Fin (d+1) → ℕ) (hd : dimCounts d l = List.ofFn counts)
    (hw : (∑ k : Fin (d+1), (counts k : ℝ) * Real.sqrt (k.val : ℝ)) = L)
    (ht : budget d t = L) : attained d L := by
  let v (i : Fin (m+1)) := l.get (Fin.cast hl.symm i)
  let p (i : Fin (m+1)) : Vertex d := vertexCode (v i)
  have hlt (i : Fin (m+1)) : v i < 2^d := by
    exact of_decide_eq_true (List.all_eq_true.mp hb (v i) (List.get_mem _ (Fin.cast hl.symm i)))
  have hv' : Function.Injective v := by
    have hl' : List.ofFn v = l := by
      apply List.ext_getElem (by simp [hl])
      intro i hi hj
      rw [List.getElem_ofFn]
      rfl
    exact List.nodup_ofFn.mp (hl' ▸ (distinctBits_sound hv).1)
  have hp : Function.Injective p := fun i j h =>
    hv' (encoded_vertex_injective (hlt i) (hlt j) h)
  have hpF : Function.Injective (edgeFaces p) := by
    have he := ofFn_edges l hl (edgeCode d)
    have hne := List.nodup_ofFn.mp (he ▸ (distinctBits_sound hf).1)
    intro i j h
    exact hne (encoded_face_eq (hlt i.castSucc) (hlt i.succ) (hlt j.castSucc) (hlt j.succ) h)
  refine ⟨m, p, hm, hp, (simple_iff p hp).2 hpF, ?_, ?_⟩
  · have hcount (k : Fin (d+1)) :
        #(univ.filter (fun i => dim (edgeFaces p i) = k.val)) = counts k := by
      have hlist :
          List.ofFn (fun k : Fin (d+1) =>
            #(univ.filter (fun i => dim (edgeFaces p i) = k.val))) = List.ofFn counts := by
        rw [← hd]
        unfold dimCounts
        congr 1
        funext k
        rw [← ofFn_edges l hl (edgeDim d), countP_ofFn, Finset.card_filter]
        simp only [edgeFaces, p, v, encoded_dim, beq_iff_eq]
      have he := congrArg (fun s : List ℕ => s[k.val]?) hlist
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using k.isLt),
        List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using k.isLt),
        List.getElem_ofFn, List.getElem_ofFn, Option.some.injEq] at he
      exact he
    rw [length_by_dimension, ← Fin.sum_univ_eq_sum_range]
    simpa only [hcount] using hw
  · intro j q hq hqs
    exact (upper q hq hqs t).trans_eq ht

end HypercubeProof

namespace HypercubeProof
open OMA.S_mo_297911 CubeUpper CubeGeometry
open Finset

-- Each witness is a permutation of binary vertex codes.
def path5 : List ℕ :=
[
  11, 17, 2, 24, 3, 26, 20, 13, 19, 28, 23, 8, 31, 10, 4, 15,
  25, 30, 7, 9, 16, 14, 1, 12, 22, 27, 6, 29, 0, 21, 18, 5
]

set_option maxRecDepth 4096 in
lemma attained5 : attained 5 (Real.sqrt 5 + 20 + 20*Real.sqrt 3) := by
  apply certificate (d := 5) (m := 31) (t := 3) path5 (by rfl) (by norm_num)
    (by rfl) (by rfl) (by rfl) ![0, 0, 0, 20, 10, 1] (by rfl)
  · norm_num [Fin.sum_univ_succ]
    ring
  · norm_num [budget, extra, Finset.sum_range_succ, Nat.choose]
    ring

def path6 : List ℕ :=
[
  62, 5, 43, 36, 15, 40, 21, 32, 59, 1, 61, 50, 45, 54, 29, 3,
  44, 25, 47, 56, 38, 31, 42, 22, 11, 16, 7, 28, 19, 46, 20, 51,
  30, 49, 14, 57, 0, 39, 10, 48, 6, 9, 58, 4, 55, 2, 41, 52,
  13, 26, 35, 24, 63, 34, 53, 27, 37, 18, 60, 17, 12, 33, 23, 8
]

set_option maxRecDepth 4096 in
lemma attained6 : attained 6 (Real.sqrt 6 + 12*Real.sqrt 5 + 100) := by
  apply certificate (d := 6) (m := 63) (t := 4) path6 (by rfl) (by norm_num)
    (by rfl) (by rfl) (by rfl) ![0, 0, 0, 0, 50, 12, 1] (by rfl)
  · norm_num [Fin.sum_univ_succ]
    ring
  · norm_num [budget, extra, Finset.sum_range_succ, Nat.choose]
    ring

def path7 : List ℕ :=
[
  47, 68, 30, 103, 10, 33, 110, 18, 100, 123, 5, 120, 69, 42, 82, 108,
  22, 98, 57, 7, 125, 34, 126, 35, 116, 41, 20, 127, 104, 87, 112, 21,
  66, 59, 92, 11, 80, 62, 64, 95, 0, 124, 73, 46, 24, 119, 89, 48,
  91, 53, 88, 45, 94, 51, 70, 55, 8, 85, 44, 1, 111, 52, 75, 60,
  107, 23, 12, 122, 77, 118, 17, 15, 121, 39, 56, 102, 81, 109, 67, 117,
  14, 32, 90, 4, 43, 28, 3, 76, 61, 114, 93, 99, 16, 101, 9, 115,
  78, 58, 65, 31, 38, 72, 37, 86, 13, 54, 27, 84, 19, 40, 113, 74,
  63, 2, 105, 83, 36, 26, 71, 49, 6, 97, 29, 50, 79, 96, 25, 106
]

set_option maxRecDepth 4096 in
lemma attained7 : attained 7 (Real.sqrt 7 + 14*Real.sqrt 6 + 84*Real.sqrt 5 + 56) := by
  apply certificate (d := 7) (m := 127) (t := 4) path7 (by rfl) (by norm_num)
    (by rfl) (by rfl) (by rfl) ![0, 0, 0, 0, 28, 84, 14, 1] (by rfl)
  · norm_num [Fin.sum_univ_succ]
    ring
  · norm_num [budget, extra, Finset.sum_range_succ, Nat.choose]
    ring

def path8 : List ℕ :=
[
  181, 138, 126, 4, 90, 132, 248, 151, 216, 118, 157, 2, 165, 64, 62, 133,
  219, 108, 129, 95, 48, 199, 16, 187, 198, 50, 139, 56, 119, 202, 145, 236,
  29, 225, 26, 201, 87, 105, 150, 232, 28, 161, 70, 173, 240, 38, 25, 196,
  10, 69, 27, 102, 209, 36, 255, 152, 127, 166, 124, 67, 228, 24, 235, 208,
  171, 180, 217, 101, 254, 0, 125, 179, 109, 144, 14, 245, 75, 146, 89, 55,
  137, 85, 224, 183, 80, 223, 58, 134, 91, 182, 207, 33, 238, 37, 156, 114,
  131, 110, 241, 74, 141, 32, 218, 45, 215, 1, 251, 52, 233, 158, 98, 252,
  163, 121, 222, 35, 86, 140, 107, 160, 213, 170, 100, 63, 68, 234, 60, 206,
  5, 246, 15, 212, 57, 242, 77, 247, 76, 162, 61, 154, 39, 214, 237, 20,
  11, 84, 123, 229, 88, 230, 73, 54, 204, 19, 92, 59, 194, 49, 66, 53,
  143, 65, 46, 203, 164, 122, 3, 172, 7, 192, 159, 41, 135, 72, 176, 103,
  177, 205, 120, 239, 23, 249, 12, 250, 21, 96, 188, 9, 210, 31, 200, 30,
  117, 34, 149, 226, 81, 47, 113, 136, 227, 220, 169, 18, 221, 43, 116, 130,
  94, 193, 51, 197, 190, 97, 142, 253, 82, 167, 78, 191, 104, 17, 106, 155,
  231, 153, 115, 168, 22, 185, 6, 244, 83, 184, 211, 189, 128, 175, 8, 99,
  174, 93, 42, 195, 40, 79, 186, 13, 243, 148, 71, 112, 147, 111, 178, 44
]

set_option maxRecDepth 4096 in
lemma attained8 : attained 8 (Real.sqrt 8 + 16*Real.sqrt 7 + 112*Real.sqrt 6 + 126*Real.sqrt 5) := by
  apply certificate (d := 8) (m := 255) (t := 5) path8 (by rfl) (by norm_num)
    (by rfl) (by rfl) (by rfl) ![0, 0, 0, 0, 0, 126, 112, 16, 1] (by rfl)
  · norm_num [Fin.sum_univ_succ]
    ring
  · norm_num [budget, extra, Finset.sum_range_succ, Nat.choose]
    ring

def path9 : List ℕ :=
[
  214, 273, 127, 176, 367, 256, 241, 260, 506, 17, 330, 49, 322, 412, 193, 279,
  73, 22, 289, 247, 410, 105, 286, 104, 262, 113, 393, 245, 257, 206, 272, 221,
  311, 476, 27, 396, 51, 300, 507, 264, 99, 405, 124, 450, 445, 128, 348, 416,
  379, 174, 217, 324, 175, 360, 29, 456, 190, 320, 239, 432, 87, 40, 401, 255,
  340, 238, 413, 288, 469, 57, 192, 427, 70, 297, 503, 280, 451, 100, 171, 68,
  312, 226, 12, 474, 225, 10, 293, 235, 374, 429, 212, 296, 21, 170, 347, 418,
  284, 435, 28, 426, 31, 240, 319, 162, 92, 258, 183, 464, 295, 213, 310, 25,
  452, 377, 131, 220, 359, 24, 437, 111, 177, 268, 167, 64, 317, 455, 59, 428,
  403, 37, 218, 303, 195, 436, 233, 502, 79, 52, 511, 35, 472, 302, 80, 383,
  194, 287, 108, 211, 110, 151, 380, 66, 477, 186, 353, 210, 63, 352, 61, 98,
  185, 422, 346, 493, 290, 468, 38, 478, 265, 188, 361, 181, 363, 164, 466, 161,
  335, 132, 483, 72, 486, 8, 481, 148, 331, 55, 484, 415, 196, 446, 208, 391,
  16, 358, 253, 19, 365, 404, 42, 388, 41, 463, 336, 155, 84, 315, 209, 382,
  179, 372, 15, 438, 33, 95, 96, 439, 216, 305, 366, 465, 94, 32, 333, 443,
  112, 494, 23, 237, 384, 381, 135, 60, 482, 1, 318, 219, 325, 282, 246, 459,
  182, 75, 501, 88, 261, 499, 285, 243, 142, 101, 498, 301, 199, 504, 323, 444,
  327, 242, 263, 228, 259, 460, 58, 471, 97, 470, 201, 309, 200, 291, 350, 485,
  26, 173, 83, 442, 461, 146, 13, 227, 344, 143, 115, 406, 369, 270, 433, 134,
  440, 86, 136, 308, 147, 492, 34, 500, 187, 329, 423, 0, 343, 202, 441, 204,
  53, 399, 337, 159, 488, 275, 424, 467, 141, 490, 5, 434, 364, 158, 376, 69,
  419, 248, 276, 91, 244, 313, 130, 508, 283, 357, 475, 14, 355, 236, 271, 480,
  222, 298, 449, 116, 425, 150, 299, 156, 339, 46, 281, 197, 250, 385, 50, 398,
  117, 390, 85, 395, 292, 145, 78, 497, 43, 277, 172, 278, 160, 326, 123, 332,
  251, 36, 407, 362, 137, 82, 389, 354, 154, 77, 294, 479, 3, 180, 338, 397,
  18, 457, 103, 458, 93, 487, 304, 198, 316, 231, 20, 431, 328, 7, 168, 274,
  229, 378, 207, 402, 102, 9, 509, 166, 153, 306, 495, 368, 138, 421, 334, 149,
  234, 307, 448, 189, 74, 373, 152, 375, 56, 133, 114, 473, 47, 345, 430, 125,
  411, 65, 447, 76, 496, 205, 122, 387, 249, 4, 203, 400, 351, 417, 223, 420,
  126, 386, 45, 90, 169, 454, 11, 254, 2, 191, 342, 505, 118, 266, 224, 269,
  106, 144, 107, 140, 119, 394, 109, 408, 6, 184, 321, 30, 356, 157, 230, 341,
  314, 165, 120, 453, 44, 81, 491, 54, 232, 349, 139, 510, 163, 89, 178, 71,
  252, 267, 48, 215, 489, 62, 67, 392, 121, 414, 371, 129, 370, 409, 39, 462
]

set_option maxRecDepth 4096 in
lemma attained9 : attained 9 (3 + 18*Real.sqrt 8 + 144*Real.sqrt 7 + 348*Real.sqrt 6) := by
  apply certificate (d := 9) (m := 511) (t := 6) path9 (by rfl) (by norm_num)
    (by rfl) (by rfl) (by rfl) ![0, 0, 0, 0, 0, 0, 348, 144, 18, 1] (by rfl)
  · norm_num [Fin.sum_univ_succ]
    ring
  · norm_num [budget, extra, Finset.sum_range_succ, Nat.choose]
    ring

end HypercubeProof

namespace HypercubeProof
open OMA.S_mo_297911 CubeUpper CubeGeometry
open Finset

lemma small_path (d : ℕ) (hd : d < 2) :
    ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧ Simple p ∧
      (∀ k : ℕ, 0 < k → #(univ.filter (fun i => dim (edgeFaces p i) = k)) = d.choose k) ∧
      euclideanLength p = ∑ k ∈ range (d+1), (d.choose k : ℝ) * Real.sqrt k := by
  interval_cases d
  · let p : Fin 1 → Vertex 0 := fun _ _ => false
    have hp : Function.Injective p := fun _ _ _ => Subsingleton.elim _ _
    have hc (k : ℕ) (hk : 0 < k) :
        #(univ.filter (fun i => dim (edgeFaces p i) = k)) = (0:ℕ).choose k := by
      cases k with
      | zero => omega
      | succ k => simp
    exact ⟨p, hp, (simple_iff p hp).2 (fun i => Fin.elim0 i), hc, length_binomial p hc⟩
  · let p : Fin 2 → Vertex 1 := fun i _ => (i.val == 1)
    have hp : Function.Injective p := by
      intro i j hh
      have h := congrFun hh 0
      fin_cases i <;> fin_cases j <;> first | rfl | contradiction
    have hl (i : Fin 1) : dim (edgeFaces p i) = 1 := by
      have h : i = 0 := Subsingleton.elim _ _
      subst i
      decide
    have hc (k : ℕ) (hk : 0 < k) :
        #(univ.filter (fun i => dim (edgeFaces p i) = k)) = (1:ℕ).choose k := by
      by_cases h : k = 1
      · subst k
        simp [hl]
      · have hgt : 1 < k := by omega
        simp [hl, Ne.symm h, Nat.choose_eq_zero_of_lt hgt]
    exact ⟨p, hp, (simple_iff p hp).2 (fun _ _ _ => Subsingleton.elim _ _), hc,
      length_binomial p hc⟩

end HypercubeProof

open OMA.S_mo_297911 CubeUpper CubeGeometry HypercubeProof

theorem OMA.solution : type_of% @OMA.S_mo_297911.main := by
  refine ⟨fun _ _ p hp => simple_iff p hp, fun _ _ p => upper p, tail_correct,
    fun d => ?_, attained5, attained6, attained7, attained8, attained9⟩
  by_cases h : d < 2
  · exact small_path d h
  · exact field_path d (Nat.le_of_not_gt h)
