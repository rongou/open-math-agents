import OMAStatements.S_mo_378886

-- Crux: ∀ t : G, t * t = 1 → ∀ v : G,
--   (∀ u : G, (∀ s : G, (Commute s t ∧
--     (∀ a : G, Commute a t → Commute s (a * s * a⁻¹))) → Commute u s) →
--       Commute v (u * u)) ↔
--   (∀ x : Cantor, x ∉ interior (closure {y : Cantor | t y ≠ y}) → v x = x).

open Set TopologicalSpace

namespace OMA.CantorReconstruction

open OMA.S_mo_378886 (Cantor G)

private abbrev C := Cantor

private lemma mul_at (a b : G) (x : C) : (a * b) x = a (b x) := rfl
private lemma one_at (x : C) : (1 : G) x = x := rfl
private lemma inv_at (a : G) (x : C) : (a⁻¹ : G) x = a.symm x := rfl

private lemma commute_at {a b : G} (h : Commute a b) (x : C) :
    a (b x) = b (a x) :=
  congrArg (fun v : G => v x) h.eq

private def moved (g : G) : Set C := {x | g x ≠ x}
private def rigid (U : Set C) : Set G := {g | ∀ x ∉ U, g x = x}

private lemma moved_open (g : G) : IsOpen (moved g) :=
  (isClosed_eq g.continuous continuous_id).isOpen_compl

private lemma rigid_mem_image {U : Set C} {g : G} (hg : g ∈ rigid U) {x : C} :
    g x ∈ U ↔ x ∈ U := by
  classical
  constructor
  · intro hx
    by_contra hn
    rw [hg x hn] at hx
    exact hn hx
  · intro hx
    by_contra hn
    have he := hg (g x) hn
    rw [g.injective he] at hn
    exact hn hx

private lemma rigid_inv {U : Set C} {g : G} (hg : g ∈ rigid U) :
    g⁻¹ ∈ rigid U := by
  intro x hx
  change g.symm x = x
  rw [← hg x hx, g.symm_apply_apply, hg x hx]

private lemma rigid_mono {U V : Set C} (h : U ⊆ V) : rigid U ⊆ rigid V :=
  fun _ hg x hx => hg x (fun hu => hx (h hu))

private lemma rigid_mul {U : Set C} {a b : G} (ha : a ∈ rigid U)
    (hb : b ∈ rigid U) : a * b ∈ rigid U := by
  intro x hx
  rw [mul_at, hb x hx, ha x hx]

private lemma rigid_commute {U V : Set C} {a b : G}
    (ha : a ∈ rigid U) (hb : b ∈ rigid V) (hUV : Disjoint U V) : Commute a b := by
  apply Homeomorph.ext
  intro x
  simp only [mul_at]
  by_cases hx : x ∈ U
  · have hn : x ∉ V := fun hv => Set.disjoint_left.mp hUV hx hv
    have han : a x ∉ V := fun hv =>
      Set.disjoint_left.mp hUV (rigid_mem_image ha |>.mpr hx) hv
    rw [hb x hn, hb (a x) han]
  · rw [ha x hx]
    by_cases hv : x ∈ V
    · exact ha (b x) (fun hu =>
        Set.disjoint_left.mp hUV hu (rigid_mem_image hb |>.mpr hv))
    · rw [hb x hv, ha x hx]

private def conj (a b : G) : G := a * b * a⁻¹

private lemma conj_at (a b : G) (x : C) : conj a b x = a (b (a.symm x)) := rfl

private lemma conj_rigid (a b : G) (U : Set C) :
    conj a b ∈ rigid (a '' U) ↔ b ∈ rigid U := by
  constructor
  · intro h x hx
    have hv := h (a x) (by simpa using hx)
    rw [conj_at, a.symm_apply_apply] at hv
    exact a.injective hv
  · intro h x hx
    rw [conj_at, h, a.apply_symm_apply]
    exact fun hy => hx ⟨a.symm x, hy, a.apply_symm_apply x⟩

private def cyl (x : C) (n : ℕ) : Set C := PiNat.cylinder x n

private lemma cyl_mem {x y : C} {n : ℕ} :
    y ∈ cyl x n ↔ ∀ i < n, y i = x i := PiNat.mem_cylinder_iff

private lemma cyl_self (x : C) (n : ℕ) : x ∈ cyl x n :=
  PiNat.self_mem_cylinder x n

private lemma cyl_clopen (x : C) (n : ℕ) : IsClopen (cyl x n) := by
  refine ⟨?_, PiNat.isOpen_cylinder (fun _ => Bool) x n⟩
  change IsClosed (PiNat.cylinder x n)
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi (fun _ _ => isClosed_singleton)

private lemma cyl_inside {U : Set C} (hU : IsOpen U) {x : C} (hx : x ∈ U) :
    ∃ n, cyl x n ⊆ U := by
  obtain ⟨I, W, hW, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨I.sup id + 1, fun y hy => hsub ?_⟩
  intro i hi
  have hn : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rw [cyl_mem.mp hy i hn]
  exact (hW i hi).2

private def involHomeo (f : C → C) (hf : Function.Involutive f)
    (hc : Continuous f) : G where
  toEquiv := hf.toPerm f
  continuous_toFun := hc
  continuous_invFun := hc

private lemma patched {U : Set C} (hU : IsClopen U) (t : G)
    (ht : ∀ x, t (t x) = x) (hpres : ∀ x, t x ∈ U ↔ x ∈ U) :
    ∃ s : G, (∀ x ∈ U, s x = t x) ∧ (∀ x ∉ U, s x = x) ∧ s * s = 1 := by
  classical
  let f : C → C := U.piecewise t id
  have hf : Function.Involutive f := by
    intro x
    by_cases hx : x ∈ U
    · have hy := (hpres x).mpr hx
      simpa [f, Set.piecewise, hx, hy] using ht x
    · simp [f, Set.piecewise, hx]
  have hc : Continuous f := by
    exact continuous_piecewise (fun x hx => by
      simp [frontier, hU.isClosed.closure_eq, hU.isOpen.interior_eq] at hx)
      t.continuous.continuousOn continuous_id.continuousOn
  refine ⟨involHomeo f hf hc, ?_, ?_, ?_⟩
  · intro x hx
    exact if_pos hx
  · intro x hx
    exact if_neg hx
  · exact Homeomorph.ext hf

private def toggle (a : C) : G :=
  involHomeo (fun x i => Bool.xor (a i) (x i))
    (by
      intro x
      funext i
      change Bool.xor (a i) (Bool.xor (a i) (x i)) = x i
      cases a i <;> cases x i <;> rfl)
    (continuous_pi fun i => (continuous_of_discreteTopology :
      Continuous (Bool.xor (a i))).comp (continuous_apply i))

private lemma toggle_at (a x : C) (i : ℕ) :
    toggle a x i = Bool.xor (a i) (x i) := rfl

private lemma toggle_swap (a x : C) : toggle a x = toggle x a := by
  funext i
  exact Bool.xor_comm _ _

private lemma toggle_twice (a x : C) : toggle a (toggle a x) = x := by
  funext i
  simp only [toggle_at]
  cases a i <;> cases x i <;> rfl

private def bit (n : ℕ) : G := toggle (fun i => decide (i = n))

private lemma bit_at (n : ℕ) (x : C) : bit n x n = !x n := by
  change Bool.xor (decide (n = n)) (x n) = !x n
  simp <;> cases x n <;> rfl

private lemma bit_off {n i : ℕ} (h : i ≠ n) (x : C) : bit n x i = x i := by
  change Bool.xor (decide (i = n)) (x i) = x i
  simp [h]

private lemma bit_ne (n : ℕ) (x : C) : bit n x ≠ x := by
  intro h
  have e := congrFun h n
  rw [bit_at] at e
  cases x n <;> simp_all

private lemma bit_pres_cyl (x y : C) {m n : ℕ} (hmn : m ≤ n) :
    bit n y ∈ cyl x m ↔ y ∈ cyl x m := by
  simp only [cyl_mem]
  exact forall₂_congr fun i hi => by rw [bit_off (Nat.ne_of_lt (hi.trans_le hmn))]

private lemma cyl_flip (x : C) (n : ℕ) :
    ∃ a : G, (∀ y ∈ cyl x n, a y = bit n y) ∧ a ∈ rigid (cyl x n) ∧ a * a = 1 :=
  patched (cyl_clopen x n) (bit n) (toggle_twice _) (fun y => bit_pres_cyl x y le_rfl)

private lemma local_move {U : Set C} (hU : IsOpen U) {x : C} (hx : x ∈ U) :
    ∃ a ∈ rigid U, a x ≠ x := by
  obtain ⟨n, hn⟩ := cyl_inside hU hx
  obtain ⟨a, ha, hs, _⟩ := cyl_flip x n
  exact ⟨a, rigid_mono hn hs, by simpa only [ha x (cyl_self x n)] using bit_ne n x⟩

private lemma local_noncommute {U : Set C} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ rigid U, ∃ b ∈ rigid U, a * a = 1 ∧ b * b = 1 ∧ ¬ Commute a b := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, hn⟩ := cyl_inside hU hx
  obtain ⟨a, ha, hsa, haa⟩ := cyl_flip x n
  obtain ⟨b, hb, hsb, hbb⟩ := cyl_flip x (n + 1)
  refine ⟨a, rigid_mono hn hsa, b, rigid_mono ((PiNat.cylinder_anti x (Nat.le_succ n)).trans hn) hsb,
    haa, hbb, fun h => ?_⟩
  have hab : a x ∉ cyl x (n + 1) := by
    intro hx'
    have e := cyl_mem.mp hx' n (Nat.lt_succ_self n)
    rw [ha x (cyl_self x n), bit_at] at e
    cases x n <;> simp_all
  have he := commute_at h x
  rw [hsb (a x) hab] at he
  exact bit_ne (n + 1) x (by simpa only [hb x (cyl_self x (n + 1))] using a.injective he)

private lemma rigid_le_iff {U V : Set C} (hU : IsOpen U) :
    rigid U ⊆ rigid V ↔ U ⊆ V := by
  refine ⟨fun h x hx => ?_, rigid_mono⟩
  by_contra hv
  obtain ⟨a, ha, ha'⟩ := local_move hU hx
  exact ha' (h ha x hv)

private def central (A : Set G) : Set G := {g | ∀ a ∈ A, Commute g a}
private def switches (t : G) : Set G :=
  {s | Commute s t ∧ ∀ a : G, Commute a t → Commute s (conj a s)}
private def detected (t : G) : Set G :=
  central ((fun u : G => u * u) '' central (switches t))
private def region (t : G) : Set C := interior (closure (moved t))

private lemma sq_apply {t : G} (ht : t * t = 1) (x : C) : t (t x) = x :=
  congrArg (fun v : G => v x) ht

private lemma separate {x y : C} (hne : y ≠ x) :
    ∃ A : Set C, IsClopen A ∧ x ∈ A ∧ y ∉ A := by
  classical
  have h : ¬ ∀ i, y i = x i := fun e => hne (funext e)
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact ⟨cyl x (i + 1), cyl_clopen x _, cyl_self x _,
    fun hy => hi (cyl_mem.mp hy i (Nat.lt_succ_self i))⟩

private lemma displace {g : G} {U : Set C} (hU : IsOpen U) {x : C} (hx : x ∈ U)
    (hne : g x ≠ x) :
    ∃ B : Set C, IsClopen B ∧ x ∈ B ∧ B ⊆ U ∧ Disjoint B (g '' B) := by
  obtain ⟨P, hP, hxP, hgP⟩ := separate hne
  let B := P ∩ g ⁻¹' Pᶜ
  obtain ⟨n, hn⟩ := cyl_inside
    (hU.inter (hP.isOpen.inter (hP.isClosed.isOpen_compl.preimage g.continuous)))
    (show x ∈ U ∩ B from ⟨hx, hxP, hgP⟩)
  refine ⟨cyl x n, cyl_clopen x n, cyl_self x n, fun z hz => (hn hz).1, ?_⟩
  rw [Set.disjoint_left]
  rintro _ hz ⟨w, hw, rfl⟩
  exact (hn hw).2.2 (hn hz).2.1

private lemma orbit_clopen {t : G} (ht : t * t = 1) {x y : C}
    (h₁ : y ≠ x) (h₂ : y ≠ t x) :
    ∃ A : Set C, IsClopen A ∧ x ∈ A ∧ y ∉ A ∧ (∀ z, t z ∈ A ↔ z ∈ A) := by
  obtain ⟨P, hP, hxP, hyP⟩ := separate h₁
  obtain ⟨Q, hQ, hxQ, htyQ⟩ := separate (show t y ≠ x by
    intro e
    exact h₂ (by rw [← e, sq_apply ht]))
  let B := P ∩ Q
  refine ⟨B ∪ t ⁻¹' B, (hP.inter hQ).union ((hP.inter hQ).preimage t.continuous),
    Or.inl ⟨hxP, hxQ⟩, ?_, ?_⟩
  · rintro (hy | hy)
    · exact hyP hy.1
    · exact htyQ hy.2
  · intro z
    change (t z ∈ B ∨ t (t z) ∈ B) ↔ (z ∈ B ∨ t z ∈ B)
    rw [sq_apply ht, or_comm]

private lemma conj_mul (a b c : G) : conj a (b * c) = conj a b * conj a c := by
  unfold conj
  group

private lemma conj_iter (a b s : G) : conj a (conj b s) = conj (a * b) s := by
  unfold conj
  group

private lemma conjugates_commute {t s a b : G} (hs : s ∈ switches t)
    (ha : Commute a t) (hb : Commute b t) : Commute (conj a s) (conj b s) := by
  have hc := hs.2 (a⁻¹ * b) (ha.inv_left.mul_left hb)
  have he : conj a (conj (a⁻¹ * b) s) = conj b s := by
    rw [conj_iter]
    simp [← mul_assoc]
  change conj a s * conj b s = conj b s * conj a s
  rw [← he, ← conj_mul, ← conj_mul, hc.eq]

private lemma mirror {t : G} (ht : t * t = 1) {V B : Set C}
    (hV : ∀ z, t z ∈ V ↔ z ∈ V) (hBV : B ⊆ V)
    (hB : Disjoint B (t '' B) ∨ ∀ z ∈ B, t z = z) {a : G} (ha : a ∈ rigid B) :
    ∃ b : G, b ∈ rigid V ∧ Commute b t ∧ ∀ z ∈ B, b z = a z := by
  rcases hB with hB | hB
  · have hc := (conj_rigid t a B).mpr ha
    have hcomm := rigid_commute ha hc hB
    have hTV : t '' B ⊆ V := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hV z).mpr (hBV hz)
    refine ⟨a * conj t a,
      rigid_mul (rigid_mono hBV ha) (rigid_mono hTV hc), ?_,
      fun z hz => ?_⟩
    · have he : conj t (a * conj t a) = a * conj t a := by
        rw [conj_mul, conj_iter, ht, hcomm.eq]
        simp [conj]
      have hh := congrArg (fun v : G => v * t) he
      change (a * conj t a) * t = t * (a * conj t a)
      simpa [conj, mul_assoc] using hh.symm
    · rw [mul_at, hc z (fun h => Set.disjoint_left.mp hB hz h)]
  · exact ⟨a, rigid_mono hBV ha,
      rigid_commute ha (show t ∈ rigid Bᶜ from fun z hz => hB z (by simpa using hz))
        disjoint_compl_right, fun _ _ => rfl⟩

private lemma displaced_commutator_at {s a : G} {V : Set C} (ha : a ∈ rigid V)
    (hV : Disjoint V (s '' V)) {z : C} (hz : z ∈ V) :
    (conj a s * s⁻¹) z = a z := by
  have hh : s.symm z ∉ V := fun h =>
    Set.disjoint_left.mp hV hz ⟨s.symm z, h, s.apply_symm_apply z⟩
  rw [mul_at, inv_at, conj_at]
  change a (s ((a⁻¹ : G) (s.symm z))) = a z
  rw [rigid_inv ha _ hh, s.apply_symm_apply]

private lemma switches_pointwise {t s : G} (ht : t * t = 1) (hs : s ∈ switches t) (x : C) :
    s x = x ∨ s x = t x := by
  classical
  by_contra! hn
  obtain ⟨A, hA, hxA, hsxA, hAt⟩ := orbit_clopen ht hn.1 hn.2
  let V : Set C := A ∩ s ⁻¹' Aᶜ
  have Vopen : IsOpen V := hA.isOpen.inter (hA.isClosed.isOpen_compl.preimage s.continuous)
  have Vx : x ∈ V := ⟨hxA, hsxA⟩
  have Vt (z : C) : t z ∈ V ↔ z ∈ V := by
    change (t z ∈ A ∧ s (t z) ∉ A) ↔ (z ∈ A ∧ s z ∉ A)
    rw [hAt, commute_at hs.1, hAt]
  have Vdis : Disjoint V (s '' V) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨z, hz, rfl⟩
    exact hz.2 h.1
  obtain ⟨B, hBo, hBn, hBV, hB⟩ :
      ∃ B : Set C, IsOpen B ∧ B.Nonempty ∧ B ⊆ V ∧
        (Disjoint B (t '' B) ∨ ∀ z ∈ B, t z = z) := by
    by_cases h : ∃ z ∈ V, t z ≠ z
    · obtain ⟨z, hz, htz⟩ := h
      obtain ⟨B, hBc, hzB, hBV, hdis⟩ := displace Vopen hz htz
      exact ⟨B, hBc.isOpen, ⟨z, hzB⟩, hBV, Or.inl hdis⟩
    · push Not at h
      exact ⟨V, Vopen, ⟨x, Vx⟩, Subset.rfl, Or.inr h⟩
  obtain ⟨a, ha, b, hb, _, _, hab⟩ := local_noncommute hBo hBn
  obtain ⟨p, hp, hpt, hpa⟩ := mirror ht Vt hBV hB ha
  obtain ⟨q, hq, hqt, hqb⟩ := mirror ht Vt hBV hB hb
  -- On V these commutators agree with p and q, which disagree in composition on B.
  have hd : Commute (conj p s * s⁻¹) (conj q s * s⁻¹) :=
    ((conjugates_commute hs hpt hqt).mul_right (hs.2 p hpt).symm.inv_right).mul_left
      (((hs.2 q hqt).inv_left).mul_right (Commute.refl _))
  apply hab
  apply Homeomorph.ext
  intro z
  change a (b z) = b (a z)
  by_cases hz : z ∈ B
  · have haz := (rigid_mem_image ha).mpr hz
    have hbz := (rigid_mem_image hb).mpr hz
    have hh := commute_at hd z
    rw [displaced_commutator_at hp Vdis (hBV hz), hpa z hz,
      displaced_commutator_at hq Vdis (hBV hz), hqb z hz,
      displaced_commutator_at hp Vdis (hBV hbz), hpa _ hbz,
      displaced_commutator_at hq Vdis (hBV haz), hqb _ haz] at hh
    exact hh
  · simp only [ha z hz, hb z hz]

private lemma switches_of_pointwise {t s : G} (hs : Commute s t)
    (h : ∀ x, s x = x ∨ s x = t x) : s ∈ switches t := by
  refine ⟨hs, fun a ha => ?_⟩
  let b := conj a s
  have hbt : Commute b t := (ha.mul_left hs).mul_left ha.inv_left
  have hb (x : C) : b x = x ∨ b x = t x := by
    rw [show b x = a (s (a.symm x)) from rfl]
    rcases h (a.symm x) with e | e
    · exact Or.inl (by rw [e, a.apply_symm_apply])
    · exact Or.inr (by rw [e, commute_at ha, a.apply_symm_apply])
  change Commute s b
  apply Homeomorph.ext
  intro x
  change s (b x) = b (s x)
  rcases h x with e | e <;> rcases hb x with f | f <;>
    simp only [e, f, commute_at hs, commute_at hbt]

private lemma central_switches_orbit {t u : G} (ht : t * t = 1)
    (hu : u ∈ central (switches t)) {x : C} (hx : x ∈ moved t) :
    u x = x ∨ u x = t x := by
  classical
  by_contra! hn
  obtain ⟨A, hA, hxA, huA, hAt⟩ := orbit_clopen ht hn.1 hn.2
  obtain ⟨s, hsA, hsN, _⟩ := patched hA t (sq_apply ht) hAt
  have hst : Commute s t := by
    apply Homeomorph.ext
    intro z
    change s (t z) = t (s z)
    by_cases hz : z ∈ A
    · rw [hsA _ ((hAt z).mpr hz), hsA _ hz]
    · rw [hsN _ (fun h => hz ((hAt z).mp h)), hsN _ hz]
  have hs := switches_of_pointwise hst (fun z => by
    by_cases hz : z ∈ A
    · exact Or.inr (hsA z hz)
    · exact Or.inl (hsN z hz))
  have he := commute_at (hu s hs) x
  rw [hsA _ hxA, hsN _ huA] at he
  exact hx (u.injective he)

private lemma central_squares_fix {t u : G} (ht : t * t = 1)
    (hu : u ∈ central (switches t)) {x : C} (hx : x ∈ moved t) :
    (u * u) x = x := by
  change u (u x) = x
  rcases central_switches_orbit ht hu hx with e | e
  · rw [e, e]
  · have htx : t x ∈ moved t := by
      change t (t x) ≠ t x
      rw [sq_apply ht]
      exact Ne.symm hx
    rcases central_switches_orbit ht hu htx with f | f
    · exact False.elim (hx (u.injective (f.trans e.symm)))
    · rw [e, f, sq_apply ht]

private lemma commute_displaced_trivial {v q : G} {B : Set C} (hq : q ∈ rigid B)
    (hB : Disjoint B (v '' B)) (hc : Commute v q) : q = 1 := by
  apply Homeomorph.ext
  intro x
  change q x = x
  by_cases hx : x ∈ B
  · have hv : v x ∉ B := fun h => Set.disjoint_left.mp hB h ⟨x, hx, rfl⟩
    exact v.injective ((commute_at hc x).trans (hq _ hv))
  · exact hq x hx

private lemma detected_eq (t : G) (ht : t * t = 1) : detected t = rigid (region t) := by
  classical
  let E : Set C := (closure (moved t))ᶜ
  have Eopen : IsOpen E := isClosed_closure.isOpen_compl
  have Ecentral : rigid E ⊆ central (switches t) := by
    intro u hu s hs
    have hsr : s ∈ rigid (moved t) := by
      intro x hx
      rcases switches_pointwise ht hs x with h | h
      · exact h
      · exact h.trans (not_not.mp hx)
    exact rigid_commute hu hsr (disjoint_left.mpr fun x hx hy => hx (subset_closure hy))
  ext v
  constructor
  · intro hv
    have hfix : ∀ x ∈ E, v x = x := by
      intro x hx
      by_contra hne
      obtain ⟨B, hBc, hxB, hBE, hdis⟩ := displace Eopen hx hne
      obtain ⟨a, ha, b, hb, haa, hbb, hab⟩ :=
        local_noncommute hBc.isOpen ⟨x, hxB⟩
      have hr := rigid_mul ha hb
      have hq := rigid_mul hr hr
      have hc : Commute v ((a * b) * (a * b)) :=
        hv _ ⟨a * b, Ecentral (rigid_mono hBE hr), rfl⟩
      have he := inv_eq_of_mul_eq_one_left (commute_displaced_trivial hq hdis hc)
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left haa, inv_eq_of_mul_eq_one_left hbb] at he
      exact hab he.symm
    have hclosed : closure E ⊆ {x | v x = x} :=
      closure_minimal hfix (isClosed_eq v.continuous continuous_id)
    intro x hx
    apply hclosed
    rwa [show closure E = (region t)ᶜ from closure_compl]
  · intro hv
    rintro _ ⟨u, hu, rfl⟩
    have huclosed : closure (moved t) ⊆ {x | (u * u) x = x} :=
      closure_minimal (fun _ hx => central_squares_fix ht hu hx)
        (isClosed_eq (u * u).continuous continuous_id)
    have hsq : u * u ∈ rigid E :=
      fun x hx => huclosed (not_not.mp hx)
    exact rigid_commute hv hsq (disjoint_left.mpr fun x hx hy => hy (interior_subset hx))

private lemma clopen_region {U : Set C} (hU : IsClopen U) :
    ∃ t : G, t * t = 1 ∧ region t = U := by
  classical
  have hN (x : U) : ∃ n, cyl x n ⊆ U := cyl_inside hU.isOpen x.property
  choose N hN using hN
  have hcov : U ⊆ ⋃ x : U, cyl x (N x) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, cyl_self x _⟩
  obtain ⟨F, hF⟩ := hU.isClosed.isCompact.elim_finite_subcover
    (fun x : U => cyl x (N x)) (fun x => (cyl_clopen x _).isOpen) hcov
  let n := F.sup N
  have hpres (x : C) : bit n x ∈ U ↔ x ∈ U := by
    have step (y : C) (hy : y ∈ U) : bit n y ∈ U := by
      obtain ⟨z, hz⟩ := mem_iUnion.mp (hF hy)
      obtain ⟨hzF, hz⟩ := mem_iUnion.mp hz
      exact hN z ((bit_pres_cyl z y (Finset.le_sup hzF)).mpr hz)
    exact ⟨fun h => toggle_twice _ x ▸ step _ h, step x⟩
  obtain ⟨t, htU, htN, ht⟩ := patched hU (bit n) (toggle_twice _) hpres
  have hm : moved t = U := by
    ext x
    refine ⟨fun hx => by_contra fun hn => hx (htN x hn), fun hx => ?_⟩
    change t x ≠ x
    rw [htU x hx]
    exact bit_ne n x
  exact ⟨t, ht, by simp [region, hm, hU.isClosed.closure_eq, hU.isOpen.interior_eq]⟩

private def orbit (U : Set C) : Set (Set C) := range fun g : G => g '' U

private lemma orbit_open {U V : Set C} (hU : IsOpen U) (hV : V ∈ orbit U) :
    IsOpen V := by
  obtain ⟨g, rfl⟩ := hV
  exact g.isOpen_image.mpr hU

private lemma clopen_countable_orbit {U : Set C} (hU : IsClopen U) :
    (orbit U).Countable := by
  letI : Countable (Clopens C) := Clopens.countable_iff_secondCountable.mpr inferInstance
  refine (countable_range (fun V : Clopens C => (V : Set C))).mono ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g '' U, g.isClosed_image.mpr hU.isClosed, g.isOpen_image.mpr hU.isOpen⟩, rfl⟩

private lemma toggle_mem_image (a x : C) (U : Set C) :
    x ∈ toggle a '' U ↔ toggle a x ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [toggle_twice] using hy
  · intro h
    exact ⟨toggle a x, h, toggle_twice a x⟩

private lemma clopen_of_countable_orbit {U : Set C} (hU : IsOpen U)
    (hc : (orbit U).Countable) : IsClopen U := by
  classical
  let I := ↥(orbit U)
  letI : Countable I := hc.to_subtype
  let fiber (V : I) : Set C := {a | toggle a '' U = V.val}
  have hclosed (V : I) : IsClosed (fiber V) := by
    let ev (x : C) : C → C := fun a => toggle a x
    have hev (x : C) : Continuous (ev x) := by
      have he : ev x = toggle x := funext fun a => toggle_swap a x
      rw [he]
      exact (toggle x).continuous
    have hopen : IsOpen V.val := orbit_open hU V.property
    have heq : fiber V =
        (⋂ x : ↥Uᶜ, ev x ⁻¹' (V.val)ᶜ) ∩ (⋂ x : ↥(V.val)ᶜ, ev x ⁻¹' Uᶜ) := by
      ext a
      simp only [fiber, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage, ev, mem_compl_iff]
      constructor
      · intro e
        constructor
        · intro x hx
          have hh := x.property
          rw [← e] at hx
          exact hh (by simpa only [toggle_twice] using (toggle_mem_image a _ U).mp hx)
        · intro x hx
          exact x.property (e.subset ((toggle_mem_image a x U).mpr hx))
      · rintro ⟨h₁, h₂⟩
        ext x
        rw [toggle_mem_image]
        constructor
        · intro hx
          by_contra hn
          exact h₂ ⟨x, hn⟩ hx
        · intro hx
          by_contra hn
          exact h₁ ⟨toggle a x, hn⟩ (by simpa only [toggle_twice] using hx)
    rw [heq]
    exact (isClosed_iInter fun x : ↥Uᶜ => hopen.isClosed_compl.preimage (hev x)).inter
      (isClosed_iInter fun x : ↥(V.val)ᶜ => hU.isClosed_compl.preimage (hev x))
  -- The countably many fibers cover C, so one has interior by the Baire property.
  have hex : ∃ V : I, (interior (fiber V)).Nonempty := by
    by_contra hn
    have hzero (V : I) : interior (fiber V) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun h => hn ⟨V, h⟩)
    have hd (V : I) : Dense (fiber V)ᶜ :=
      interior_eq_empty_iff_dense_compl.mp (hzero V)
    obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen (fun V => (hclosed V).isOpen_compl) hd).nonempty
    exact (mem_iInter.mp ha ⟨toggle a '' U, ⟨toggle a, rfl⟩⟩) rfl
  obtain ⟨V, a, ha⟩ := hex
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), hU⟩
  intro x hx
  let y := toggle a x
  refine mem_nhds_iff.mpr ⟨toggle y '' interior (fiber V), ?_,
    (toggle y).isOpen_image.mpr isOpen_interior, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    have ha' : toggle a '' U = V.val := show a ∈ fiber V from interior_subset ha
    have hb' : toggle b '' U = V.val := show b ∈ fiber V from interior_subset hb
    have hy : y ∉ V.val := by
      rw [← ha', toggle_mem_image, toggle_twice]
      exact hx
    rw [← hb', toggle_mem_image] at hy
    exact show toggle y b ∉ U from by rwa [toggle_swap]
  · exact ⟨a, ha, by rw [toggle_swap y a, toggle_twice]⟩

private lemma commute_map_iff (φ : G ≃* G) (a b : G) :
    Commute (φ a) (φ b) ↔ Commute a b := by
  constructor
  · intro h
    change a * b = b * a
    apply φ.injective
    simpa only [φ.map_mul] using h.eq
  · intro h
    change φ a * φ b = φ b * φ a
    rw [← φ.map_mul, ← φ.map_mul, h.eq]

private lemma map_conj (φ : G ≃* G) (a b : G) :
    φ (conj a b) = conj (φ a) (φ b) := by simp [conj]

private lemma central_map (φ : G ≃* G) (A : Set G) :
    φ '' central A = central (φ '' A) := by
  ext s
  constructor
  · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (commute_map_iff φ a b).mpr (ha b hb)
  · intro hs
    refine ⟨φ.symm s, ?_, φ.apply_symm_apply s⟩
    intro a ha
    apply (commute_map_iff φ (φ.symm s) a).mp
    rw [φ.apply_symm_apply]
    exact hs _ ⟨a, ha, rfl⟩

private lemma switches_map (φ : G ≃* G) (t : G) :
    φ '' switches t = switches (φ t) := by
  have h (s : G) : φ s ∈ switches (φ t) ↔ s ∈ switches t := by
    constructor
    · intro hs
      refine ⟨(commute_map_iff φ s t).mp hs.1, fun a ha => ?_⟩
      apply (commute_map_iff φ s (conj a s)).mp
      rw [map_conj]
      exact hs.2 _ ((commute_map_iff φ a t).mpr ha)
    · intro hs
      refine ⟨(commute_map_iff φ s t).mpr hs.1, fun a ha => ?_⟩
      obtain ⟨b, rfl⟩ := φ.surjective a
      rw [← map_conj]
      exact (commute_map_iff φ _ _).mpr (hs.2 _ ((commute_map_iff φ _ _).mp ha))
  ext s
  obtain ⟨a, rfl⟩ := φ.surjective s
  exact ⟨fun ⟨b, hb, e⟩ => (h a).mpr (φ.injective e ▸ hb), fun hs =>
    ⟨a, (h a).mp hs, rfl⟩⟩

private lemma detected_map (φ : G ≃* G) (t : G) :
    φ '' detected t = detected (φ t) := by
  have sq (S : Set G) :
      φ '' ((fun u : G => u * u) '' S) = (fun u : G => u * u) '' (φ '' S) := by
    simp [image_image, Function.comp_def, map_mul]
  simp only [detected, central_map, sq, switches_map]

private lemma rigid_conj_image (a : G) (U : Set C) :
    conj a '' rigid U = rigid (a '' U) := by
  ext b
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (conj_rigid a c U).mpr hc
  · intro hb
    have he : conj a (conj a⁻¹ b) = b := by rw [conj_iter, mul_inv_cancel]; simp [conj]
    exact ⟨conj a⁻¹ b, (conj_rigid a _ U).mp (he.symm ▸ hb), he⟩

private lemma map_conj_image (φ : G ≃* G) (a : G) (S : Set G) :
    φ '' (conj a '' S) = conj (φ a) '' (φ '' S) := by
  simp [image_image, Function.comp_def, map_conj]

private lemma rigid_open_inj {U V : Set C} (hU : IsOpen U) (hV : IsOpen V)
    (h : rigid U = rigid V) : U = V :=
  ((rigid_le_iff hU).mp h.subset).antisymm ((rigid_le_iff hV).mp h.symm.subset)

private lemma orbit_transfer (φ : G ≃* G) {U V : Set C} (hV : IsOpen V)
    (hUV : φ '' rigid U = rigid V) (hU : (orbit U).Countable) : (orbit V).Countable := by
  have hc : (rigid '' orbit V).Countable := by
    have hCount := (hU.image rigid).image (fun A : Set G => φ '' A)
    refine hCount.mono ?_
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    let a := φ.symm b
    refine ⟨rigid (a '' U), ⟨a '' U, ⟨a, rfl⟩, rfl⟩, ?_⟩
    change φ '' rigid (a '' U) = rigid (b '' V)
    rw [← rigid_conj_image, map_conj_image, hUV, rigid_conj_image, φ.apply_symm_apply]
  refine countable_of_injective_of_countable_image ?_ hc
  intro A hA B hB h
  exact rigid_open_inj (orbit_open hV hA) (orbit_open hV hB) h

private lemma clopen_map_exists (φ : G ≃* G) (U : Clopens C) :
    ∃ V : Clopens C, φ '' rigid (U : Set C) = rigid (V : Set C) := by
  obtain ⟨t, ht, hreg⟩ := clopen_region U.isClopen
  have ht' : φ t * φ t = 1 := by rw [← φ.map_mul, ht, map_one]
  have he : φ '' rigid (U : Set C) = rigid (region (φ t)) := by
    rw [← hreg, ← detected_eq t ht, detected_map, detected_eq (φ t) ht']
  have hc := clopen_of_countable_orbit isOpen_interior
    (orbit_transfer φ isOpen_interior he (clopen_countable_orbit U.isClopen))
  exact ⟨⟨_, hc⟩, he⟩

private lemma clopen_ext_rigid {U V : Clopens C}
    (h : rigid (U : Set C) = rigid (V : Set C)) : U = V :=
  Clopens.ext (rigid_open_inj U.isClopen.isOpen V.isClopen.isOpen h)

private noncomputable def clopenMap (φ : G ≃* G) (U : Clopens C) : Clopens C :=
  (clopen_map_exists φ U).choose

private lemma clopenMap_spec (φ : G ≃* G) (U : Clopens C) :
    φ '' rigid (U : Set C) = rigid (clopenMap φ U : Set C) :=
  (clopen_map_exists φ U).choose_spec

private lemma clopenMap_cancel (φ : G ≃* G) (U : Clopens C) :
    clopenMap φ.symm (clopenMap φ U) = U := by
  apply clopen_ext_rigid
  rw [← clopenMap_spec φ.symm, ← clopenMap_spec φ]
  simp [image_image, Function.comp_def]

private noncomputable def clopenAction (φ : G ≃* G) : Clopens C ≃o Clopens C where
  toFun := clopenMap φ
  invFun := clopenMap φ.symm
  left_inv := clopenMap_cancel φ
  right_inv := clopenMap_cancel φ.symm
  map_rel_iff' := by
    intro U V
    change (clopenMap φ U : Set C) ⊆ (clopenMap φ V : Set C) ↔ (U : Set C) ⊆ (V : Set C)
    rw [← rigid_le_iff (clopenMap φ U).isClopen.isOpen,
      ← clopenMap_spec φ U, ← clopenMap_spec φ V, image_subset_image_iff φ.injective,
      rigid_le_iff U.isClopen.isOpen]

private lemma clopenAction_spec (φ : G ≃* G) (U : Clopens C) :
    φ '' rigid (U : Set C) = rigid (clopenAction φ U : Set C) :=
  clopenMap_spec φ U

private def clopenImage (g : G) (U : Clopens C) : Clopens C :=
  ⟨g '' (U : Set C), g.isClosed_image.mpr U.isClopen.isClosed,
    g.isOpen_image.mpr U.isClopen.isOpen⟩

private lemma clopenImage_mem (g : G) (U : Clopens C) (x : C) :
    g x ∈ clopenImage g U ↔ x ∈ U := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact g.injective h ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma clopenImage_cancel (g : G) (U : Clopens C) :
    clopenImage g (clopenImage g.symm U) = U := by
  apply Clopens.ext
  change g '' (g.symm '' (U : Set C)) = (U : Set C)
  rw [image_image, show (fun x : C => g (g.symm x)) = id from funext g.apply_symm_apply,
    image_id]

private lemma clopenAction_image (φ : G ≃* G) (g : G) (U : Clopens C) :
    clopenAction φ (clopenImage g U) = clopenImage (φ g) (clopenAction φ U) := by
  apply clopen_ext_rigid
  calc
    rigid (clopenAction φ (clopenImage g U) : Set C) =
        φ '' rigid (g '' (U : Set C)) := (clopenAction_spec φ (clopenImage g U)).symm
    _ = φ '' (conj g '' rigid (U : Set C)) := by rw [rigid_conj_image]
    _ = conj (φ g) '' (φ '' rigid (U : Set C)) := map_conj_image φ g _
    _ = rigid (clopenImage (φ g) (clopenAction φ U) : Set C) := by
      rw [clopenAction_spec, rigid_conj_image]
      rfl

private lemma points_by_clopen {x y : C} (h : ∀ U : Clopens C, x ∈ U ↔ y ∈ U) :
    x = y := by
  by_contra hne
  obtain ⟨A, hA, hx, hy⟩ := separate (Ne.symm hne)
  exact hy ((h ⟨A, hA⟩).mp hx)

private lemma clopen_point_exists (E : Clopens C ≃o Clopens C) (x : C) :
    ∃ y : C, ∀ U : Clopens C, y ∈ E U ↔ x ∈ U := by
  classical
  let I := {U : Clopens C // x ∈ U}
  letI : Nonempty I := ⟨⟨⊤, mem_univ x⟩⟩
  let S (U : I) : Set C := E U.val
  have hdir : Directed (fun A B : Set C => A ⊇ B) S := by
    intro U V
    exact ⟨⟨U.val ⊓ V.val, ⟨U.property, V.property⟩⟩,
      E.monotone inf_le_left, E.monotone inf_le_right⟩
  have hnon (U : I) : (S U).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have ebot : U.val = ⊥ := E.injective ((Clopens.ext he).trans E.map_bot.symm)
    have hx := U.property
    rw [ebot] at hx
    exact hx
  have hcl (U : I) : IsClosed (S U) := (E U.val).isClopen.isClosed
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hnon (fun U => (hcl U).isCompact) hcl
  refine ⟨y, fun U => ⟨?_, fun hx => mem_iInter.mp hy ⟨U, hx⟩⟩⟩
  intro hyU
  by_contra hx
  have hyc : y ∈ E Uᶜ := mem_iInter.mp hy ⟨Uᶜ, hx⟩
  have hbot : E U ⊓ E Uᶜ = ⊥ := by rw [← E.map_inf, inf_compl_eq_bot, E.map_bot]
  have hboth : y ∈ E U ⊓ E Uᶜ := ⟨hyU, hyc⟩
  rw [hbot] at hboth
  exact hboth

private noncomputable def clopenPoint (E : Clopens C ≃o Clopens C) (x : C) : C :=
  (clopen_point_exists E x).choose

private lemma clopenPoint_mem (E : Clopens C ≃o Clopens C) (x : C) (U : Clopens C) :
    clopenPoint E x ∈ E U ↔ x ∈ U :=
  (clopen_point_exists E x).choose_spec U

private lemma clopenPoint_cancel (E : Clopens C ≃o Clopens C) (x : C) :
    clopenPoint E.symm (clopenPoint E x) = x := by
  apply points_by_clopen
  intro U
  have he := clopenPoint_mem E.symm (clopenPoint E x) (E U)
  rw [E.symm_apply_apply] at he
  exact he.trans (clopenPoint_mem E x U)

private lemma clopenPoint_continuous (E : Clopens C ≃o Clopens C) :
    Continuous (clopenPoint E) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨n, hn⟩ := cyl_inside hU (show clopenPoint E x ∈ U from hx)
  let V : Clopens C := ⟨cyl (clopenPoint E x) n, cyl_clopen _ _⟩
  have he : clopenPoint E ⁻¹' (V : Set C) = (E.symm V : Set C) := by
    ext z
    change clopenPoint E z ∈ V ↔ z ∈ E.symm V
    simpa only [E.apply_symm_apply] using clopenPoint_mem E z (E.symm V)
  refine mem_nhds_iff.mpr ⟨clopenPoint E ⁻¹' (V : Set C), ?_, ?_, cyl_self _ _⟩
  · exact fun _ hz => hn hz
  · rw [he]
    exact (E.symm V).isClopen.isOpen

private noncomputable def clopenHomeo (E : Clopens C ≃o Clopens C) : G where
  toFun := clopenPoint E
  invFun := clopenPoint E.symm
  left_inv := clopenPoint_cancel E
  right_inv := clopenPoint_cancel E.symm
  continuous_toFun := clopenPoint_continuous E
  continuous_invFun := clopenPoint_continuous E.symm

private lemma equivariant (φ : G ≃* G) (g : G) (x : C) :
    φ g (clopenHomeo (clopenAction φ) x) = clopenHomeo (clopenAction φ) (g x) := by
  let E := clopenAction φ
  let h := clopenHomeo E
  have hmem (z : C) (U : Clopens C) : h z ∈ E U ↔ z ∈ U := clopenPoint_mem E z U
  change φ g (h x) = h (g x)
  apply points_by_clopen
  have test (U : Clopens C) :
      φ g (h x) ∈ E (clopenImage g U) ↔ h (g x) ∈ E (clopenImage g U) := calc
    φ g (h x) ∈ E (clopenImage g U) ↔ φ g (h x) ∈ clopenImage (φ g) (E U) := by
      rw [show E (clopenImage g U) = clopenImage (φ g) (E U) from clopenAction_image φ g U]
    _ ↔ h x ∈ E U := clopenImage_mem (φ g) (E U) (h x)
    _ ↔ x ∈ U := hmem x U
    _ ↔ g x ∈ clopenImage g U := (clopenImage_mem g U x).symm
    _ ↔ h (g x) ∈ E (clopenImage g U) := (hmem (g x) (clopenImage g U)).symm
  intro V
  simpa only [clopenImage_cancel, E.apply_symm_apply] using
    test (clopenImage g.symm (E.symm V))

private lemma center_trivial {v : G} (hv : ∀ q : G, Commute v q) : v = 1 := by
  apply Homeomorph.ext
  intro x
  change v x = x
  by_contra hne
  obtain ⟨B, hB, hxB, _, hdis⟩ := displace isOpen_univ (mem_univ x) hne
  obtain ⟨q, hq, hqx⟩ := local_move hB.isOpen hxB
  exact hqx (by rw [commute_displaced_trivial hq hdis (hv q), one_at])

end OMA.CantorReconstruction

open OMA.S_mo_378886 (G)
open OMA.CantorReconstruction

theorem OMA.solution : type_of% @OMA.S_mo_378886.main := by
  intro φ
  let h := clopenHomeo (clopenAction φ)
  have hh (g : G) : φ g = conj h g := by
    apply Homeomorph.ext
    intro x
    rw [conj_at, ← equivariant φ g (h.symm x)]
    change φ g x = φ g (h (h.symm x))
    rw [h.apply_symm_apply]
  refine ⟨h, hh, ?_⟩
  intro k hk
  have hv (g : G) : Commute (h⁻¹ * k) g := by
    have hk' : φ g = conj k g := hk g
    have he : conj (h⁻¹ * k) g = g := calc
      conj (h⁻¹ * k) g = conj h⁻¹ (conj k g) := (conj_iter h⁻¹ k g).symm
      _ = conj h⁻¹ (conj h g) := by rw [← hk', hh g]
      _ = g := by rw [conj_iter, inv_mul_cancel]; simp [conj]
    have hp := congrArg (fun z : G => z * (h⁻¹ * k)) he
    change (h⁻¹ * k) * g = g * (h⁻¹ * k)
    simpa [conj, mul_assoc] using hp
  have hp := congrArg (fun z : G => h * z) (center_trivial hv)
  simpa [← mul_assoc] using hp
