import OMAStatements.S_mo_344932

/-!
# Disproof of MathOverflow 344932 (Integral points on affine varieties)

We refute the first question of `OMA.S_mo_344932.main` by constructing an explicit proper scheme
`f : X ⟶ Spec ℤ` and an integral section `s : Spec ℤ ⟶ X` (`s ≫ f = 𝟙 (Spec ℤ)`) whose image is not
contained in any affine open `U ⊆ X`.

Specifically, `X` is the complete non-projective 3-dimensional toric scheme over `Spec ℤ` glued from
the 8 simplicial maximal cones spanned by the 6 rays
`(1,0,0), (0,1,0), (0,0,1), (-2,0,-1), (-1,-2,0), (0,-1,-2)` in `ℤ³`
(seven unimodular cones and one cone of determinant `9`). Properness over `Spec ℤ` is proved via the
valuative criterion together with quasi-compactness, quasi-separatedness, and locally finite type.
The section `s` extending the rational torus point `(14/15, 6/35, 10/21)` hits the torus-fixed
closed points of the four unimodular cones `C₀, C₁, C₂, C₃` above the primes `2, 3, 5, 7`. Any
regular function on an open `U` containing those four fixed points has UFD Newton-polytope support
satisfying `a₃, a₄, a₅ ≥ 0` and `2a₃ ≤ a₅`, `2a₄ ≤ a₃`, `2a₅ ≤ a₄`, hence is constant in `ℚ`, so `U`
cannot be affine.
-/

namespace Mo344932Proof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

/-! ## Section 1: The 6-ray, 8-cone complete non-projective toric fan in `ℤ³` -/

abbrev Lat := Fin 3 → ℤ

def dot (m v : Lat) : ℤ := m 0 * v 0 + m 1 * v 1 + m 2 * v 2

lemma dot_zero_left (v : Lat) : dot 0 v = 0 := by simp [dot]

lemma dot_add_left (m₁ m₂ v : Lat) : dot (m₁ + m₂) v = dot m₁ v + dot m₂ v := by
  simp [dot]; ring

lemma dot_neg_left (m v : Lat) : dot (-m) v = -dot m v := by
  simp [dot]; ring

lemma dot_sub_left (m₁ m₂ v : Lat) : dot (m₁ - m₂) v = dot m₁ v - dot m₂ v := by
  simp [dot]; ring

lemma dot_nsmul_left (k : ℕ) (m v : Lat) : dot (k • m) v = k * dot m v := by
  simp [dot]; ring

lemma dot_zsmul_left (k : ℤ) (m v : Lat) : dot (k • m) v = k * dot m v := by
  simp [dot]; ring

def ray : Fin 6 → Lat
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![-2, 0, -1]
  | 4 => ![-1, -2, 0]
  | 5 => ![0, -1, -2]

def coneRays : Fin 8 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 1}
  | 2 => {1, 4, 2}
  | 3 => {2, 5, 0}
  | 4 => {1, 3, 4}
  | 5 => {2, 4, 5}
  | 6 => {0, 5, 3}
  | 7 => {3, 5, 4}

def mkDual (S : Finset (Fin 6)) : AddSubmonoid Lat where
  carrier := {m | ∀ a ∈ S, 0 ≤ dot m (ray a)}
  zero_mem' := fun _ _ => by simp [dot_zero_left]
  add_mem' := fun h₁ h₂ a ha => by
    rw [dot_add_left]; exact add_nonneg (h₁ a ha) (h₂ a ha)

instance instDecMemMkDual (S : Finset (Fin 6)) (m : Lat) : Decidable (m ∈ mkDual S) :=
  inferInstanceAs (Decidable (∀ a ∈ S, 0 ≤ dot m (ray a)))

abbrev dualMon (i : Fin 8) : AddSubmonoid Lat := mkDual (coneRays i)
abbrev interMon (i j : Fin 8) : AddSubmonoid Lat := mkDual (coneRays i ∩ coneRays j)
abbrev inter3Mon (i j k : Fin 8) : AddSubmonoid Lat :=
  mkDual (coneRays i ∩ coneRays j ∩ coneRays k)

lemma mkDual_anti {S T : Finset (Fin 6)} (h : S ⊆ T) : mkDual T ≤ mkDual S :=
  fun _ hm a ha => hm a (h ha)

lemma eq_zero_of_all_rays {m : Lat} (h : ∀ a : Fin 6, 0 ≤ dot m (ray a)) : m = 0 := by
  have h0 : 0 ≤ m 0 := by have := h 0; simp [dot, ray] at this; omega
  have h1 : 0 ≤ m 1 := by have := h 1; simp [dot, ray] at this; omega
  have h2 : 0 ≤ m 2 := by have := h 2; simp [dot, ray] at this; omega
  have h3 : 0 ≤ -2 * m 0 - m 2 := by have := h 3; simp [dot, ray] at this; omega
  have h4 : 0 ≤ -m 0 - 2 * m 1 := by have := h 4; simp [dot, ray] at this; omega
  funext k; fin_cases k <;> simp <;> omega

/-- Upper-triangular strict separating vectors for all 28 cone pairs. -/
def sepUpper (i j : Fin 8) : Lat :=
  match i.val, j.val with
  | 0, 1 => ![0, 0, 1]   | 0, 2 => ![1, 0, 0]   | 0, 3 => ![0, 1, 0]
  | 0, 4 => ![1, 0, 1]   | 0, 5 => ![1, 1, 0]   | 0, 6 => ![0, 1, 1]
  | 0, 7 => ![1, 1, 1]
  | 1, 2 => ![1, 0, -3]  | 1, 3 => ![0, 3, -1]  | 1, 4 => ![1, 0, -2]
  | 1, 5 => ![1, 7, -3]  | 1, 6 => ![0, 1, 0]   | 1, 7 => ![1, 5, -2]
  | 2, 3 => ![-3, 1, 0]  | 2, 4 => ![0, 0, 1]   | 2, 5 => ![-2, 1, 0]
  | 2, 6 => ![-3, 1, 7]  | 2, 7 => ![-2, 1, 5]
  | 3, 4 => ![7, -3, 1]  | 3, 5 => ![1, 0, 0]   | 3, 6 => ![0, -2, 1]
  | 3, 7 => ![5, -2, 1]
  | 4, 5 => ![-6, 3, -1] | 4, 6 => ![-3, 1, 6]  | 4, 7 => ![-2, 1, 4]
  | 5, 6 => ![-1, -6, 3] | 5, 7 => ![4, -2, 1]
  | 6, 7 => ![1, 4, -2]
  | _, _ => 0

def sepVec (i j : Fin 8) : Lat :=
  if i.val < j.val then sepUpper i j
  else if j.val < i.val then -sepUpper j i
  else 0

lemma sepVec_neg (i j : Fin 8) : sepVec j i = -sepVec i j := by
  simp only [sepVec]
  by_cases h1 : i.val < j.val
  · have h2 : ¬ j.val < i.val := by omega
    simp [h1, h2]
  · by_cases h2 : j.val < i.val <;> simp [h1, h2]

lemma sepVec_spec : ∀ (i j : Fin 8),
    (∀ a ∈ coneRays i ∩ coneRays j, dot (sepVec i j) (ray a) = 0) ∧
    (∀ a ∈ coneRays i \ coneRays j, 1 ≤ dot (sepVec i j) (ray a)) := by
  decide

lemma sepVec_mem_dual (i j : Fin 8) : sepVec i j ∈ dualMon i := by
  intro a ha
  by_cases haj : a ∈ coneRays j
  · have := (sepVec_spec i j).1 a (Finset.mem_inter.mpr ⟨ha, haj⟩); omega
  · have := (sepVec_spec i j).2 a (Finset.mem_sdiff.mpr ⟨ha, haj⟩); omega

lemma neg_sepVec_mem_inter (i j : Fin 8) : -sepVec i j ∈ interMon i j := by
  intro a ha
  rw [dot_neg_left, (sepVec_spec i j).1 a ha]; omega

lemma exists_add_nsmul_mem {S T : Finset (Fin 6)} {u m : Lat}
    (hu0 : ∀ a ∈ S ∩ T, 0 ≤ dot u (ray a))
    (hu1 : ∀ a ∈ S \ T, 1 ≤ dot u (ray a))
    (hm : m ∈ mkDual (S ∩ T)) :
    ∃ k : ℕ, m + k • u ∈ mkDual S := by
  let g : Fin 6 → ℕ := fun b => (-dot m (ray b)).toNat
  refine ⟨S.sum g, fun a ha => ?_⟩
  rw [dot_add_left, dot_nsmul_left]
  by_cases hat : a ∈ T
  · have hma := hm a (Finset.mem_inter.mpr ⟨ha, hat⟩)
    have hua := hu0 a (Finset.mem_inter.mpr ⟨ha, hat⟩)
    nlinarith
  · have hua := hu1 a (Finset.mem_sdiff.mpr ⟨ha, hat⟩)
    have hle : g a ≤ S.sum g := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) ha
    have hcast : ((g a : ℕ) : ℤ) ≤ ((S.sum g : ℕ) : ℤ) := Int.ofNat_le.mpr hle
    have hge : -dot m (ray a) ≤ ((g a : ℕ) : ℤ) := Int.self_le_toNat _
    nlinarith

lemma inter_localize (i j : Fin 8) {m : Lat} (hm : m ∈ interMon i j) :
    ∃ k : ℕ, m + k • sepVec i j ∈ dualMon i :=
  exists_add_nsmul_mem
    (fun a ha => by rw [(sepVec_spec i j).1 a ha])
    (sepVec_spec i j).2 hm

lemma inter_eq_add (i j : Fin 8) {m : Lat} (hm : m ∈ interMon i j) :
    ∃ m₁ ∈ dualMon i, ∃ m₂ ∈ dualMon j, m = m₁ + m₂ := by
  obtain ⟨k, hk⟩ := inter_localize i j hm
  refine ⟨m + k • sepVec i j, hk, k • sepVec j i, nsmul_mem (sepVec_mem_dual j i) k, ?_⟩
  rw [sepVec_neg]; simp

lemma inter3_localize (i j k : Fin 8) {m : Lat} (hm : m ∈ inter3Mon i j k) :
    ∃ n : ℕ, m + n • (sepVec i j + sepVec i k) ∈ dualMon i := by
  have heq : coneRays i ∩ coneRays j ∩ coneRays k = coneRays i ∩ (coneRays j ∩ coneRays k) :=
    Finset.inter_assoc _ _ _
  rw [inter3Mon, heq] at hm
  refine exists_add_nsmul_mem (fun a ha => ?_) (fun a ha => ?_) hm
  · simp only [Finset.mem_inter] at ha
    rw [dot_add_left,
      (sepVec_spec i j).1 a (Finset.mem_inter.mpr ⟨ha.1, ha.2.1⟩),
      (sepVec_spec i k).1 a (Finset.mem_inter.mpr ⟨ha.1, ha.2.2⟩)]; omega
  · simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at ha
    rw [dot_add_left]
    have hj := sepVec_mem_dual i j a ha.1
    have hk := sepVec_mem_dual i k a ha.1
    by_cases haj : a ∈ coneRays j
    · have hak := (sepVec_spec i k).2 a (Finset.mem_sdiff.mpr ⟨ha.1, ha.2 haj⟩); omega
    · have haj' := (sepVec_spec i j).2 a (Finset.mem_sdiff.mpr ⟨ha.1, haj⟩); omega

lemma inter3_from_inter (i j k : Fin 8) {m : Lat} (hm : m ∈ inter3Mon i j k) :
    ∃ n : ℕ, m + n • (sepVec i j + sepVec i k) ∈ interMon i j := by
  obtain ⟨n, hn⟩ := inter3_localize i j k hm
  exact ⟨n, mkDual_anti Finset.inter_subset_left hn⟩

/-- Finite generators for each `dualMon i`. -/
def coneGens : Fin 8 → List Lat
  | 0 => [![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  | 1 => [![1, 0, -2], ![0, 0, -1], ![0, 1, 0]]
  | 2 => [![-2, 1, 0], ![-1, 0, 0], ![0, 0, 1]]
  | 3 => [![0, -2, 1], ![0, -1, 0], ![1, 0, 0]]
  | 4 => [![-2, 1, 4], ![0, 0, -1], ![-1, 0, 2]]
  | 5 => [![4, -2, 1], ![-1, 0, 0], ![2, -1, 0]]
  | 6 => [![1, 4, -2], ![0, -1, 0], ![0, 2, -1]]
  | 7 => [![-4, 2, -1], ![2, -1, -4], ![-1, -4, 2],
          ![-2, 1, -1], ![-1, -2, 1], ![1, -1, -2],
          ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]

lemma coneGens_mem (i : Fin 8) : ∀ g ∈ coneGens i, g ∈ dualMon i := by
  suffices ∀ i : Fin 8, ∀ k : Fin (coneGens i).length,
      ∀ a ∈ coneRays i, 0 ≤ dot ((coneGens i).get k) (ray a) by
    intro g hg a ha
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hg
    exact this i k a ha
  decide

lemma c7_step_int (x y z : ℤ)
    (h3 : 0 ≤ -2 * x - z) (h5 : 0 ≤ -y - 2 * z) (h4 : 0 ≤ -x - 2 * y)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ k : Fin (coneGens 7).length,
      let g := (coneGens 7).get k
      0 ≤ -2 * (x - g 0) - (z - g 2) ∧
      0 ≤ -(y - g 1) - 2 * (z - g 2) ∧
      0 ≤ -(x - g 0) - 2 * (y - g 1) := by
  by_cases c0 : 0 ≤ -2*(x+4)-(z+1) ∧ 0 ≤ -(y-2)-2*(z+1) ∧ 0 ≤ -(x+4)-2*(y-2)
  · exact ⟨⟨0, by decide⟩, by dsimp [coneGens]; omega⟩
  by_cases c1 : 0 ≤ -2*(x-2)-(z+4) ∧ 0 ≤ -(y+1)-2*(z+4) ∧ 0 ≤ -(x-2)-2*(y+1)
  · exact ⟨⟨1, by decide⟩, by dsimp [coneGens]; omega⟩
  by_cases c2 : 0 ≤ -2*(x+1)-(z-2) ∧ 0 ≤ -(y+4)-2*(z-2) ∧ 0 ≤ -(x+1)-2*(y+4)
  · exact ⟨⟨2, by decide⟩, by dsimp [coneGens]; omega⟩
  by_cases c3 : 0 ≤ -2*(x+2)-(z+1) ∧ 0 ≤ -(y-1)-2*(z+1) ∧ 0 ≤ -(x+2)-2*(y-1)
  · exact ⟨⟨3, by decide⟩, by dsimp [coneGens]; omega⟩
  by_cases c4 : 0 ≤ -2*(x+1)-(z-1) ∧ 0 ≤ -(y+2)-2*(z-1) ∧ 0 ≤ -(x+1)-2*(y+2)
  · exact ⟨⟨4, by decide⟩, by dsimp [coneGens]; omega⟩
  by_cases c5 : 0 ≤ -2*(x-1)-(z+2) ∧ 0 ≤ -(y+1)-2*(z+2) ∧ 0 ≤ -(x-1)-2*(y+1)
  · exact ⟨⟨5, by decide⟩, by dsimp [coneGens]; omega⟩
  by_cases c6 : 0 ≤ -2*(x+1)-z ∧ 0 ≤ -y-2*z ∧ 0 ≤ -(x+1)-2*y
  · exact ⟨⟨6, by decide⟩, by dsimp [coneGens]; omega⟩
  by_cases c7 : 0 ≤ -2*x-z ∧ 0 ≤ -(y+1)-2*z ∧ 0 ≤ -x-2*(y+1)
  · exact ⟨⟨7, by decide⟩, by dsimp [coneGens]; omega⟩
  have c8 : 0 ≤ -2*x-(z+1) ∧ 0 ≤ -y-2*(z+1) ∧ 0 ≤ -x-2*y := by omega
  exact ⟨⟨8, by decide⟩, by dsimp [coneGens]; omega⟩

lemma c7_gen_sum_neg : ∀ k : Fin (coneGens 7).length,
    let g := (coneGens 7).get k
    g 0 + g 1 + g 2 ≤ -1 := by decide

lemma dualMon_le_closure (i : Fin 8) :
    dualMon i ≤ AddSubmonoid.closure {g | g ∈ coneGens i} := by
  intro m hm
  have lin3 : ∀ (k₀ k₁ k₂ : Fin (coneGens i).length) (c₀ c₁ c₂ : ℤ),
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ →
      (∀ t : Fin 3, m t = c₀ * ((coneGens i).get k₀) t +
        c₁ * ((coneGens i).get k₁) t + c₂ * ((coneGens i).get k₂) t) →
      m ∈ AddSubmonoid.closure {g | g ∈ coneGens i} := by
    intro k₀ k₁ k₂ c₀ c₁ c₂ p0 p1 p2 ht
    have heq : m = c₀.toNat • (coneGens i).get k₀ +
        c₁.toNat • (coneGens i).get k₁ + c₂.toNat • (coneGens i).get k₂ := by
      funext t
      have h := ht t
      change m t = (c₀.toNat : ℤ) * ((coneGens i).get k₀) t +
        (c₁.toNat : ℤ) * ((coneGens i).get k₁) t +
        (c₂.toNat : ℤ) * ((coneGens i).get k₂) t
      rw [Int.toNat_of_nonneg p0, Int.toNat_of_nonneg p1, Int.toNat_of_nonneg p2, h]
    rw [heq]
    have hmemG : ∀ k : Fin (coneGens i).length,
        (coneGens i).get k ∈ AddSubmonoid.closure {g | g ∈ coneGens i} :=
      fun k => AddSubmonoid.subset_closure (List.get_mem (coneGens i) k)
    exact add_mem
      (add_mem (nsmul_mem (hmemG k₀) _) (nsmul_mem (hmemG k₁) _))
      (nsmul_mem (hmemG k₂) _)
  have r0 : 0 ∈ coneRays i → 0 ≤ m 0 := fun h => by have := hm 0 h; simp [dot, ray] at this; omega
  have r1 : 1 ∈ coneRays i → 0 ≤ m 1 := fun h => by have := hm 1 h; simp [dot, ray] at this; omega
  have r2 : 2 ∈ coneRays i → 0 ≤ m 2 := fun h => by have := hm 2 h; simp [dot, ray] at this; omega
  have r3 : 3 ∈ coneRays i → 0 ≤ -2 * m 0 - m 2 :=
    fun h => by have := hm 3 h; simp [dot, ray] at this; omega
  have r4 : 4 ∈ coneRays i → 0 ≤ -m 0 - 2 * m 1 :=
    fun h => by have := hm 4 h; simp [dot, ray] at this; omega
  have r5 : 5 ∈ coneRays i → 0 ≤ -m 1 - 2 * m 2 :=
    fun h => by have := hm 5 h; simp [dot, ray] at this; omega
  fin_cases i
  · exact lin3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (m 0) (m 1) (m 2)
      (r0 (by decide)) (r1 (by decide)) (r2 (by decide))
      (fun t => by fin_cases t <;> dsimp [coneGens] <;> ring)
  · exact lin3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (m 0) (-2 * m 0 - m 2) (m 1)
      (r0 (by decide)) (r3 (by decide)) (r1 (by decide))
      (fun t => by fin_cases t <;> dsimp [coneGens] <;> ring)
  · exact lin3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (m 1) (-m 0 - 2 * m 1) (m 2)
      (r1 (by decide)) (r4 (by decide)) (r2 (by decide))
      (fun t => by fin_cases t <;> dsimp [coneGens] <;> ring)
  · exact lin3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (m 2) (-m 1 - 2 * m 2) (m 0)
      (r2 (by decide)) (r5 (by decide)) (r0 (by decide))
      (fun t => by fin_cases t <;> dsimp [coneGens] <;> ring)
  · exact lin3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (m 1) (-2 * m 0 - m 2) (-m 0 - 2 * m 1)
      (r1 (by decide)) (r3 (by decide)) (r4 (by decide))
      (fun t => by fin_cases t <;> dsimp [coneGens] <;> ring)
  · exact lin3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (m 2) (-m 0 - 2 * m 1) (-m 1 - 2 * m 2)
      (r2 (by decide)) (r4 (by decide)) (r5 (by decide))
      (fun t => by fin_cases t <;> dsimp [coneGens] <;> ring)
  · exact lin3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (m 0) (-m 1 - 2 * m 2) (-2 * m 0 - m 2)
      (r0 (by decide)) (r5 (by decide)) (r3 (by decide))
      (fun t => by fin_cases t <;> dsimp [coneGens] <;> ring)
  · suffices ∀ N : ℕ, ∀ v : Lat, v ∈ dualMon 7 →
        (-(v 0 + v 1 + v 2)).toNat ≤ N →
        v ∈ AddSubmonoid.closure {g | g ∈ coneGens 7} from this _ m hm le_rfl
    intro N
    induction N with
    | zero =>
      intro v hv hN
      have h3 : 0 ≤ -2 * v 0 - v 2 := by have := hv 3 (by decide); simp [dot, ray] at this; omega
      have h5 : 0 ≤ -v 1 - 2 * v 2 := by have := hv 5 (by decide); simp [dot, ray] at this; omega
      have h4 : 0 ≤ -v 0 - 2 * v 1 := by have := hv 4 (by decide); simp [dot, ray] at this; omega
      have hv0 : v = 0 := by funext t; fin_cases t <;> simp <;> omega
      rw [hv0]; exact zero_mem _
    | succ N ih =>
      intro v hv hN
      have h3 : 0 ≤ -2 * v 0 - v 2 := by have := hv 3 (by decide); simp [dot, ray] at this; omega
      have h5 : 0 ≤ -v 1 - 2 * v 2 := by have := hv 5 (by decide); simp [dot, ray] at this; omega
      have h4 : 0 ≤ -v 0 - 2 * v 1 := by have := hv 4 (by decide); simp [dot, ray] at this; omega
      by_cases hne : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0
      · have hv0 : v = 0 := by funext t; fin_cases t <;> simp [hne]
        rw [hv0]; exact zero_mem _
      · obtain ⟨k, hk3, hk5, hk4⟩ := c7_step_int (v 0) (v 1) (v 2) h3 h5 h4 hne
        set g := (coneGens 7).get k
        have hgs : g 0 + g 1 + g 2 ≤ -1 := c7_gen_sum_neg k
        have hvg : v - g ∈ dualMon 7 := by
          intro a ha
          simp only [coneRays, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> simp [dot, ray] <;> omega
        have hdec : (-((v - g) 0 + (v - g) 1 + (v - g) 2)).toNat ≤ N := by
          simp only [Pi.sub_apply]; omega
        have heq : v = (v - g) + g := by simp
        rw [heq]
        exact add_mem (ih (v - g) hvg hdec)
          (AddSubmonoid.subset_closure (List.get_mem (coneGens 7) k))

/-! ## Section 2: Affine monoid rings, localizations, and glued toric scheme `X` -/

abbrev SubRing (M : AddSubmonoid Lat) := AddMonoidAlgebra ℤ M
abbrev ConeRing (i : Fin 8) := SubRing (dualMon i)
abbrev InterRing (i j : Fin 8) := SubRing (interMon i j)
abbrev Inter3Ring (i j k : Fin 8) := SubRing (inter3Mon i j k)
abbrev TorusRing := AddMonoidAlgebra ℤ Lat

noncomputable def mono {M : AddSubmonoid Lat} (m : Lat) (hm : m ∈ M) : SubRing M :=
  AddMonoidAlgebra.single ⟨m, hm⟩ 1

lemma mono_zero {M : AddSubmonoid Lat} : mono (0 : Lat) M.zero_mem = 1 := rfl

lemma mono_eq {M : AddSubmonoid Lat} {m₁ m₂ : Lat} (h : m₁ = m₂) (h₁ : m₁ ∈ M) (h₂ : m₂ ∈ M) :
    mono m₁ h₁ = mono m₂ h₂ := by subst h; rfl

lemma mono_add {M : AddSubmonoid Lat} (m₁ m₂ : Lat) (h₁ : m₁ ∈ M) (h₂ : m₂ ∈ M) :
    mono (m₁ + m₂) (M.add_mem h₁ h₂) = mono m₁ h₁ * mono m₂ h₂ := by
  simp [mono, AddMonoidAlgebra.single_mul_single]

lemma mono_pow {M : AddSubmonoid Lat} (m : Lat) (hm : m ∈ M) (n : ℕ) :
    mono m hm ^ n = mono (n • m) (nsmul_mem hm n) := by
  induction n with
  | zero => exact mono_eq (zero_smul ℕ m).symm M.zero_mem _
  | succ n ih =>
    rw [pow_succ, ih, ← mono_add]
    exact mono_eq (succ_nsmul m n).symm _ _

lemma mk_isUnit {R : Type*} [CommMonoid R] (a b : R) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

noncomputable def subIncl {M₁ M₂ : AddSubmonoid Lat} (h : M₁ ≤ M₂) :
    SubRing M₁ →+* SubRing M₂ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    { toFun := fun x => ⟨x.1, h x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

lemma subIncl_single {M₁ M₂ : AddSubmonoid Lat} (h : M₁ ≤ M₂) (x : M₁) (c : ℤ) :
    subIncl h (AddMonoidAlgebra.single x c) = AddMonoidAlgebra.single ⟨x.1, h x.2⟩ c := by
  simp [subIncl, AddMonoidAlgebra.mapDomainRingHom]

lemma subIncl_mono {M₁ M₂ : AddSubmonoid Lat} (h : M₁ ≤ M₂) (m : Lat) (hm : m ∈ M₁) :
    subIncl h (mono m hm) = mono m (h hm) :=
  subIncl_single h ⟨m, hm⟩ 1

lemma subRing_ind {k G : Type*} [Semiring k] [AddMonoid G] {P : AddMonoidAlgebra k G → Prop}
    (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g))
    (hsingle : ∀ (a : G) (c : k), P (AddMonoidAlgebra.single a c))
    (x : AddMonoidAlgebra k G) : P x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd f g hf hg
  | single a c => exact hsingle a c

lemma subIncl_comp {M₁ M₂ M₃ : AddSubmonoid Lat} (h₁ : M₁ ≤ M₂) (h₂ : M₂ ≤ M₃) :
    (subIncl h₂).comp (subIncl h₁) = subIncl (h₁.trans h₂) :=
  RingHom.ext (subRing_ind (by simp)
    (fun _ _ e1 e2 => by simp only [RingHom.comp_apply, map_add] at e1 e2 ⊢; rw [e1, e2])
    (fun a c => by simp only [RingHom.comp_apply, subIncl_single]))

lemma subIncl_refl (M : AddSubmonoid Lat) : subIncl (le_refl M) = RingHom.id (SubRing M) :=
  RingHom.ext (subRing_ind (by simp)
    (fun _ _ e1 e2 => by simp only [map_add, RingHom.id_apply] at e1 e2 ⊢; rw [e1, e2])
    (fun a c => by simp only [subIncl_single, RingHom.id_apply]))

lemma subIncl_eq {M₁ M₂ : AddSubmonoid Lat} (h₁ h₂ : M₁ ≤ M₂) : subIncl h₁ = subIncl h₂ := rfl

lemma subIncl_apply_mem {M₁ M₂ : AddSubmonoid Lat} (h : M₁ ≤ M₂) (x : SubRing M₁) (a : M₁) :
    (subIncl h x).coeff ⟨a.1, h a.2⟩ = x.coeff a := by
  refine subRing_ind (P := fun x => (subIncl h x).coeff ⟨a.1, h a.2⟩ = x.coeff a) (by simp) (fun f g hf hg => by simp [map_add, hf, hg]) (fun b c => ?_) x
  rw [subIncl_single]
  by_cases hba : b = a
  · subst hba; simp
  · have hne : (⟨b.1, h b.2⟩ : M₂) ≠ ⟨a.1, h a.2⟩ :=
      fun heq => hba (Subtype.ext (Subtype.mk.inj heq))
    change (AddMonoidAlgebra.single (⟨b.1, h b.2⟩ : M₂) c).coeff ⟨a.1, h a.2⟩ =
      (AddMonoidAlgebra.single b c).coeff a
    simp [hba, hne]

lemma subIncl_injective {M₁ M₂ : AddSubmonoid Lat} (h : M₁ ≤ M₂) :
    Function.Injective (subIncl h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext a
  rw [← subIncl_apply_mem h x a, hx]; rfl

lemma specMap_subIncl_comp {M₁ M₂ M₃ : AddSubmonoid Lat} (h₁ : M₁ ≤ M₂) (h₂ : M₂ ≤ M₃) :
    Spec.map (CommRingCat.ofHom (subIncl h₂)) ≫ Spec.map (CommRingCat.ofHom (subIncl h₁)) =
      Spec.map (CommRingCat.ofHom (subIncl (h₁.trans h₂))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, subIncl_comp]

lemma specMap_subIncl_id {M : AddSubmonoid Lat} (h : M ≤ M) :
    Spec.map (CommRingCat.ofHom (subIncl h)) = 𝟙 (Spec (CommRingCat.of (SubRing M))) := by
  rw [subIncl_eq h (le_refl M), subIncl_refl, CommRingCat.ofHom_id, Spec.map_id]

/-- General localization lemma for monoid subrings `ℤ[M₁] ↪ ℤ[M₂]` at `mono u hu`. -/
lemma isLocalization_away_subIncl {M₁ M₂ : AddSubmonoid Lat} (h : M₁ ≤ M₂)
    {u : Lat} (hu : u ∈ M₁) (hnu : -u ∈ M₂)
    (hloc : ∀ m ∈ M₂, ∃ n : ℕ, m + n • u ∈ M₁) :
    @IsLocalization.Away _ _ (mono u hu) (SubRing M₂) _ (subIncl h).toAlgebra := by
  let _ : Algebra (SubRing M₁) (SubRing M₂) := (subIncl h).toAlgebra
  refine { map_units := fun y => ?_, surj := fun y => ?_, exists_of_eq := fun {x₁ x₂} => ?_ }
  · obtain ⟨_, n, rfl⟩ := y
    refine mk_isUnit _ (mono (-u) hnu ^ n) ?_
    change subIncl h (mono u hu ^ n) * mono (-u) hnu ^ n = 1
    rw [mono_pow, subIncl_mono, mono_pow, ← mono_add]
    exact (mono_eq (by simp) _ M₂.zero_mem).trans mono_zero
  · refine subRing_ind (P := fun y => ∃ x : SubRing M₁ × Submonoid.powers (mono u hu), y * algebraMap _ _ x.2.1 = algebraMap _ _ x.1) ⟨(0, 1), by change 0 * subIncl h 1 = subIncl h 0; simp⟩ ?_ ?_ y
    · rintro f₁ f₂ ⟨⟨p₁, _, n₁, rfl⟩, h₁⟩ ⟨⟨p₂, _, n₂, rfl⟩, h₂⟩
      refine ⟨⟨p₁ * mono u hu ^ n₂ + p₂ * mono u hu ^ n₁,
               ⟨mono u hu ^ (n₁ + n₂), n₁ + n₂, rfl⟩⟩, ?_⟩
      change (f₁ + f₂) * subIncl h (mono u hu ^ (n₁ + n₂)) =
        subIncl h (p₁ * mono u hu ^ n₂ + p₂ * mono u hu ^ n₁)
      change f₁ * subIncl h (mono u hu ^ n₁) = subIncl h p₁ at h₁
      change f₂ * subIncl h (mono u hu ^ n₂) = subIncl h p₂ at h₂
      simp only [pow_add, map_add, map_mul]
      linear_combination h₁ * subIncl h (mono u hu ^ n₂) + h₂ * subIncl h (mono u hu ^ n₁)
    · intro a c
      obtain ⟨n, hn⟩ := hloc a.1 a.2
      refine ⟨⟨AddMonoidAlgebra.single ⟨a.1 + n • u, hn⟩ c, ⟨mono u hu ^ n, n, rfl⟩⟩, ?_⟩
      change AddMonoidAlgebra.single a c * subIncl h (mono u hu ^ n) =
        subIncl h (AddMonoidAlgebra.single ⟨a.1 + n • u, hn⟩ c)
      rw [mono_pow, subIncl_mono, subIncl_single, mono, AddMonoidAlgebra.single_mul_single, mul_one]; rfl
  · intro heq
    exact ⟨1, by simpa using subIncl_injective h heq⟩

lemma coneRing_finiteType (i : Fin 8) :
    Algebra.FiniteType ℤ (ConeRing i) := by
  let L := coneGens i
  let φ : MvPolynomial (Fin L.length) ℤ →ₐ[ℤ] ConeRing i :=
    MvPolynomial.aeval (fun k => mono (L.get k) (coneGens_mem i (L.get k) (List.get_mem L k)))
  refine Algebra.FiniteType.of_surjective φ ?_
  refine subRing_ind ⟨0, map_zero φ⟩ ?_ ?_
  · rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩; exact ⟨p₁ + p₂, map_add φ p₁ p₂⟩
  · intro a c
    suffices ∀ m, m ∈ AddSubmonoid.closure {g | g ∈ L} →
        ∃ (hm' : m ∈ dualMon i) (pa : MvPolynomial (Fin L.length) ℤ), φ pa = mono m hm' by
      obtain ⟨_, pa, hpa⟩ := this a.1 (dualMon_le_closure i a.2)
      refine ⟨MvPolynomial.C c * pa, ?_⟩
      rw [map_mul, MvPolynomial.aeval_C, hpa]
      change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single a 1 = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    intro m hm
    exact AddSubmonoid.closure_induction
      (fun g hg => by
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hg
        exact ⟨coneGens_mem i (L.get k) (List.get_mem L k), MvPolynomial.X k, by simp [φ]⟩)
      ⟨(dualMon i).zero_mem, 1, by simp [mono_zero]⟩
      (fun _ _ _ _ ⟨h₁, p₁, hp₁⟩ ⟨h₂, p₂, hp₂⟩ =>
        ⟨add_mem h₁ h₂, p₁ * p₂, by rw [map_mul, hp₁, hp₂, ← mono_add]⟩) hm

/-! ### Gluing the 8 affine charts -/

noncomputable abbrev chartU (i : Fin 8) : Scheme := Spec (CommRingCat.of (ConeRing i))
noncomputable abbrev chartV (p : Fin 8 × Fin 8) : Scheme := Spec (CommRingCat.of (InterRing p.1 p.2))
noncomputable abbrev chartW (i j k : Fin 8) : Scheme := Spec (CommRingCat.of (Inter3Ring i j k))

noncomputable def homIJ (i j : Fin 8) : ConeRing i →+* InterRing i j :=
  subIncl (mkDual_anti Finset.inter_subset_left)

noncomputable def homIJRight (i j : Fin 8) : ConeRing j →+* InterRing i j :=
  subIncl (mkDual_anti Finset.inter_subset_right)

noncomputable def mapF (i j : Fin 8) : chartV (i, j) ⟶ chartU i :=
  Spec.map (CommRingCat.ofHom (homIJ i j))

lemma mapF_open (i j : Fin 8) : IsOpenImmersion (mapF i j) := by
  let _ : Algebra (ConeRing i) (InterRing i j) := (homIJ i j).toAlgebra
  have : IsLocalization.Away (mono (sepVec i j) (sepVec_mem_dual i j)) (InterRing i j) :=
    isLocalization_away_subIncl _ (sepVec_mem_dual i j) (neg_sepVec_mem_inter i j)
      (fun _ hm => inter_localize i j hm)
  exact IsOpenImmersion.of_isLocalization (mono (sepVec i j) (sepVec_mem_dual i j))

lemma mapF_id_iso (i : Fin 8) : IsIso (mapF i i) := by
  have h1 : dualMon i ≤ interMon i i := mkDual_anti Finset.inter_subset_left
  have h2 : interMon i i ≤ dualMon i := mkDual_anti (fun _ ha => Finset.mem_inter.mpr ⟨ha, ha⟩)
  exact ⟨Spec.map (CommRingCat.ofHom (subIncl h2)),
    (specMap_subIncl_comp h2 h1).trans (specMap_subIncl_id _),
    (specMap_subIncl_comp h1 h2).trans (specMap_subIncl_id _)⟩

noncomputable def swapHom (i j : Fin 8) : InterRing j i →+* InterRing i j :=
  subIncl (mkDual_anti (fun _ ha => by simpa [Finset.inter_comm] using ha))

noncomputable def mapT (i j : Fin 8) : chartV (i, j) ⟶ chartV (j, i) :=
  Spec.map (CommRingCat.ofHom (swapHom i j))

lemma mapT_id (i : Fin 8) : mapT i i = 𝟙 (chartV (i, i)) :=
  specMap_subIncl_id _

noncomputable def wFst (i j k : Fin 8) : chartW i j k ⟶ chartV (i, j) :=
  Spec.map (CommRingCat.ofHom (subIncl (mkDual_anti Finset.inter_subset_left)))

noncomputable def wSnd (i j k : Fin 8) : chartW i j k ⟶ chartV (i, k) :=
  Spec.map (CommRingCat.ofHom (subIncl (mkDual_anti (fun _ ha => by
    simp only [Finset.mem_inter] at ha ⊢; exact ⟨ha.1.1, ha.2⟩))))

lemma w_comm (i j k : Fin 8) : wFst i j k ≫ mapF i j = wSnd i j k ≫ mapF i k :=
  (specMap_subIncl_comp _ _).trans (specMap_subIncl_comp _ _).symm

lemma wFst_open (i j k : Fin 8) : IsOpenImmersion (wFst i j k) := by
  let u := sepVec i j + sepVec i k
  have hu : u ∈ interMon i j :=
    mkDual_anti Finset.inter_subset_left (add_mem (sepVec_mem_dual i j) (sepVec_mem_dual i k))
  have hnu : -u ∈ inter3Mon i j k := by
    intro a ha
    simp only [Finset.mem_inter] at ha
    rw [dot_neg_left, dot_add_left,
      (sepVec_spec i j).1 a (Finset.mem_inter.mpr ⟨ha.1.1, ha.1.2⟩),
      (sepVec_spec i k).1 a (Finset.mem_inter.mpr ⟨ha.1.1, ha.2⟩)]; omega
  let hle : interMon i j ≤ inter3Mon i j k := mkDual_anti Finset.inter_subset_left
  let _ : Algebra (InterRing i j) (Inter3Ring i j k) := (subIncl hle).toAlgebra
  have : IsLocalization.Away (mono u hu) (Inter3Ring i j k) :=
    isLocalization_away_subIncl hle hu hnu (fun _ hm => inter3_from_inter i j k hm)
  exact IsOpenImmersion.of_isLocalization (mono u hu)

lemma mapF_range (i j : Fin 8) :
    Set.range (mapF i j).base =
      (PrimeSpectrum.basicOpen (mono (sepVec i j) (sepVec_mem_dual i j)) :
        Set (PrimeSpectrum (ConeRing i))) := by
  let _ : Algebra (ConeRing i) (InterRing i j) := (homIJ i j).toAlgebra
  have : IsLocalization.Away (mono (sepVec i j) (sepVec_mem_dual i j)) (InterRing i j) :=
    isLocalization_away_subIncl _ (sepVec_mem_dual i j) (neg_sepVec_mem_inter i j)
      (fun _ hm => inter_localize i j hm)
  exact PrimeSpectrum.localization_away_comap_range (InterRing i j)
    (mono (sepVec i j) (sepVec_mem_dual i j))

lemma w_range_eq (i j k : Fin 8) :
    Set.range (wFst i j k ≫ mapF i j).base =
      Set.range (mapF i j).base ∩ Set.range (mapF i k).base := by
  have hu3 : sepVec i j + sepVec i k ∈ dualMon i :=
    add_mem (sepVec_mem_dual i j) (sepVec_mem_dual i k)
  have hnu3 : -(sepVec i j + sepVec i k) ∈ inter3Mon i j k := by
    intro a ha
    simp only [Finset.mem_inter] at ha
    rw [dot_neg_left, dot_add_left,
      (sepVec_spec i j).1 a (Finset.mem_inter.mpr ⟨ha.1.1, ha.1.2⟩),
      (sepVec_spec i k).1 a (Finset.mem_inter.mpr ⟨ha.1.1, ha.2⟩)]; omega
  let hle : dualMon i ≤ inter3Mon i j k :=
    mkDual_anti (Finset.inter_subset_left.trans Finset.inter_subset_left)
  let _ : Algebra (ConeRing i) (Inter3Ring i j k) := (subIncl hle).toAlgebra
  have : IsLocalization.Away (mono (sepVec i j + sepVec i k) hu3) (Inter3Ring i j k) :=
    isLocalization_away_subIncl hle hu3 hnu3 (fun _ hm => inter3_localize i j k hm)
  have hijk : Set.range (Spec.map (CommRingCat.ofHom (subIncl hle))).base =
      (PrimeSpectrum.basicOpen (mono (sepVec i j + sepVec i k) hu3) :
        Set (PrimeSpectrum (ConeRing i))) :=
    PrimeSpectrum.localization_away_comap_range (Inter3Ring i j k)
      (mono (sepVec i j + sepVec i k) hu3)
  have hcomp : Set.range (wFst i j k ≫ mapF i j).base =
      Set.range (Spec.map (CommRingCat.ofHom (subIncl hle))).base :=
    congrArg (fun f => Set.range f.base) (specMap_subIncl_comp _ _)
  rw [hcomp, hijk, mapF_range i j, mapF_range i k, mono_add]
  ext p
  exact PrimeSpectrum.mem_basicOpen _ _ |>.trans (by
    change ¬ (mono (sepVec i j) (sepVec_mem_dual i j) *
      mono (sepVec i k) (sepVec_mem_dual i k) ∈ p.asIdeal) ↔ _
    rw [p.isPrime.mul_mem_iff_mem_or_mem, not_or]; rfl)

lemma isIso_of_openImm_surj {A B : Scheme} (g : A ⟶ B) [IsOpenImmersion g]
    (hsurj : Function.Surjective g.base) : IsIso g := by
  have hrange : Set.range (𝟙 B : B ⟶ B).base ⊆ Set.range g.base := by
    rintro b _; exact hsurj b
  refine ⟨IsOpenImmersion.lift g (𝟙 B) hrange, ?_, IsOpenImmersion.lift_fac g (𝟙 B) hrange⟩
  rw [← cancel_mono g, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp, Category.comp_id]

lemma wLift_isIso (i j k : Fin 8) :
    IsIso (pullback.lift (wFst i j k) (wSnd i j k) (w_comm i j k)) := by
  have _ := mapF_open i j
  have _ := mapF_open i k
  have hw := wFst_open i j k
  set g := pullback.lift (wFst i j k) (wSnd i j k) (w_comm i j k)
  have hgfst : g ≫ pullback.fst (mapF i j) (mapF i k) = wFst i j k := pullback.lift_fst _ _ _
  have _ : IsOpenImmersion g := by
    rw [← hgfst] at hw
    exact IsOpenImmersion.of_comp g (pullback.fst (mapF i j) (mapF i k))
  refine isIso_of_openImm_surj g fun p => ?_
  let hmap := pullback.fst (mapF i j) (mapF i k) ≫ mapF i j
  have _ : IsOpenImmersion hmap := inferInstance
  let q : chartU i := hmap.base p
  have hq1 : q ∈ Set.range (mapF i j).base :=
    ⟨(pullback.fst (mapF i j) (mapF i k)).base p, rfl⟩
  have hq2 : q ∈ Set.range (mapF i k).base := by
    refine ⟨(pullback.snd (mapF i j) (mapF i k)).base p, ?_⟩
    change (pullback.snd (mapF i j) (mapF i k) ≫ mapF i k).base p = q
    rw [← pullback.condition]
  have hq : q ∈ Set.range (wFst i j k ≫ mapF i j).base := by
    rw [w_range_eq]; exact ⟨hq1, hq2⟩
  obtain ⟨w, hw'⟩ := hq
  refine ⟨w, hmap.isOpenEmbedding.injective ?_⟩
  change (g ≫ hmap).base w = q
  rwa [← Category.assoc, hgfst]

noncomputable def wIsoPullback (i j k : Fin 8) :
    chartW i j k ≅ pullback (mapF i j) (mapF i k) :=
  have _ := wLift_isIso i j k
  asIso (pullback.lift (wFst i j k) (wSnd i j k) (w_comm i j k))

noncomputable def wCycle (i j k : Fin 8) : chartW i j k ⟶ chartW j k i :=
  Spec.map (CommRingCat.ofHom (subIncl (mkDual_anti (fun _ ha => by
    simp only [Finset.mem_inter] at ha ⊢; exact ⟨⟨ha.1.2, ha.2⟩, ha.1.1⟩))))

noncomputable def mapT' (i j k : Fin 8) :
    pullback (mapF i j) (mapF i k) ⟶ pullback (mapF j k) (mapF j i) :=
  (wIsoPullback i j k).inv ≫ wCycle i j k ≫ (wIsoPullback j k i).hom

lemma mapT'_fac (i j k : Fin 8) :
    mapT' i j k ≫ pullback.snd (mapF j k) (mapF j i) =
      pullback.fst (mapF i j) (mapF i k) ≫ mapT i j := by
  rw [mapT', Category.assoc, Category.assoc, Iso.inv_comp_eq]
  have hsnd : (wIsoPullback j k i).hom ≫ pullback.snd (mapF j k) (mapF j i) = wSnd j k i :=
    pullback.lift_snd _ _ _
  have hfst : (wIsoPullback i j k).hom ≫ pullback.fst (mapF i j) (mapF i k) = wFst i j k :=
    pullback.lift_fst _ _ _
  rw [hsnd, ← Category.assoc, hfst]
  exact (specMap_subIncl_comp _ _).trans (specMap_subIncl_comp _ _).symm

lemma mapT'_cocycle (i j k : Fin 8) :
    mapT' i j k ≫ mapT' j k i ≫ mapT' k i j = 𝟙 (pullback (mapF i j) (mapF i k)) := by
  have hcyc : wCycle i j k ≫ wCycle j k i ≫ wCycle k i j = 𝟙 (chartW i j k) := by
    rw [wCycle, wCycle, wCycle, ← Category.assoc, specMap_subIncl_comp, specMap_subIncl_comp]
    exact specMap_subIncl_id _
  calc mapT' i j k ≫ mapT' j k i ≫ mapT' k i j
      = (wIsoPullback i j k).inv ≫
          (wCycle i j k ≫ wCycle j k i ≫ wCycle k i j) ≫ (wIsoPullback i j k).hom := by
        simp only [mapT', Category.assoc, Iso.hom_inv_id_assoc]
    _ = 𝟙 _ := by rw [hcyc, Category.id_comp, Iso.inv_hom_id]

noncomputable def toricGlue : Scheme.GlueData where
  J := Fin 8
  U := chartU
  V := chartV
  f := mapF
  f_mono := fun i j => by have _ := mapF_open i j; infer_instance
  f_id := mapF_id_iso
  t := mapT
  t_id := mapT_id
  t' := mapT'
  t_fac := mapT'_fac
  cocycle := mapT'_cocycle
  f_open := mapF_open

noncomputable abbrev X : Scheme := toricGlue.glued

noncomputable def iota (i : Fin 8) : chartU i ⟶ X := toricGlue.ι i

instance instIotaOpen (i : Fin 8) : IsOpenImmersion (iota i) :=
  show IsOpenImmersion (toricGlue.ι i) from toricGlue.ι_isOpenImmersion i

lemma iota_eq (i : Fin 8) : iota i = toricGlue.ι i := rfl

lemma iota_surj (x : X) : ∃ (i : Fin 8) (y : chartU i), (iota i).base y = x :=
  toricGlue.ι_jointly_surjective x
noncomputable abbrev baseZ : Scheme := Spec (CommRingCat.of ℤ)

lemma hom_to_baseZ_ext {S : Scheme} (g₁ g₂ : S ⟶ baseZ) : g₁ = g₂ := by
  apply (ΓSpec.adjunction.homEquiv S (op (CommRingCat.of ℤ))).symm.injective
  apply Quiver.Hom.unop_inj
  exact CommRingCat.hom_ext (RingHom.ext_int _ _)

noncomputable def toBaseZ (S : Scheme) : S ⟶ baseZ :=
  (ΓSpec.adjunction.homEquiv S (op (CommRingCat.of ℤ)))
    (Quiver.Hom.op (CommRingCat.ofHom (Int.castRingHom Γ(S, ⊤))))

noncomputable def projF : X ⟶ baseZ := toBaseZ X

/-! ## Section 3: Properness of `projF : X ⟶ Spec ℤ` via the valuative criterion -/

def evalLat {G : Type*} [AddCommGroup G] (w : Fin 3 → G) (m : Lat) : G :=
  m 0 • w 0 + m 1 • w 1 + m 2 • w 2

lemma evalLat_zero {G : Type*} [AddCommGroup G] (w : Fin 3 → G) : evalLat w 0 = 0 := by
  simp [evalLat]

lemma evalLat_add {G : Type*} [AddCommGroup G] (w : Fin 3 → G) (m₁ m₂ : Lat) :
    evalLat w (m₁ + m₂) = evalLat w m₁ + evalLat w m₂ := by
  simp only [evalLat, Pi.add_apply, add_zsmul]; abel

lemma evalLat_nsmul {G : Type*} [AddCommGroup G] (w : Fin 3 → G) (k : ℕ) (m : Lat) :
    evalLat w (k • m) = k • evalLat w m := by
  induction k with
  | zero => simp [evalLat_zero]
  | succ k ih => rw [succ_nsmul, evalLat_add, ih, succ_nsmul]

section FanCover

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

lemma nsmul_nonneg_cancel {x : G} {k : ℕ} (hk : 0 < k) (h : 0 ≤ k • x) : 0 ≤ x := by
  by_contra hx
  have hlt : x < 0 := lt_of_not_ge hx
  have hneg : k • x < 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    clear hk h
    induction m with
    | zero => simpa using hlt
    | succ m ih => rw [succ_nsmul]; exact add_neg ih hlt
  exact not_lt_of_ge h hneg

/-- The 8 cones cover `G³` for every linearly ordered abelian group `G`. -/
lemma cover_3d (w : Fin 3 → G) : ∃ i : Fin 8, ∀ m ∈ dualMon i, 0 ≤ evalLat w m := by
  have fromGens : ∀ i : Fin 8, (∀ g ∈ coneGens i, 0 ≤ evalLat w g) →
      ∀ m ∈ dualMon i, 0 ≤ evalLat w m := by
    intro i hg m hm
    exact AddSubmonoid.closure_induction hg (by rw [evalLat_zero])
      (fun _ _ _ _ h₁ h₂ => by rw [evalLat_add]; exact add_nonneg h₁ h₂)
      (dualMon_le_closure i hm)
  have mk3 : ∀ (i : Fin 8) (g0 g1 g2 : Lat),
      coneGens i = [g0, g1, g2] →
      0 ≤ evalLat w g0 → 0 ≤ evalLat w g1 → 0 ≤ evalLat w g2 →
      ∀ m ∈ dualMon i, 0 ≤ evalLat w m := by
    intro i g0 g1 g2 hlist h0 h1 h2
    refine fromGens i fun g hg => ?_
    rw [hlist, List.mem_cons, List.mem_cons, List.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  have eqL : ∀ (a b c : ℤ), evalLat w ![a, b, c] = a • w 0 + b • w 1 + c • w 2 :=
    fun _ _ _ => rfl
  by_cases hC0 : 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2
  · exact ⟨0, mk3 0 _ _ _ rfl
      (by rw [eqL]; simpa using hC0.1)
      (by rw [eqL]; simpa using hC0.2.1)
      (by rw [eqL]; simpa using hC0.2.2)⟩
  by_cases hC1 : 0 ≤ w 0 - (2 : ℤ) • w 2 ∧ 0 ≤ -w 2 ∧ 0 ≤ w 1
  · exact ⟨1, mk3 1 _ _ _ rfl
      (by rw [eqL]; convert hC1.1 using 1; simp [sub_eq_add_neg])
      (by rw [eqL]; simpa using hC1.2.1)
      (by rw [eqL]; simpa using hC1.2.2)⟩
  by_cases hC2 : 0 ≤ (-2 : ℤ) • w 0 + w 1 ∧ 0 ≤ -w 0 ∧ 0 ≤ w 2
  · exact ⟨2, mk3 2 _ _ _ rfl
      (by rw [eqL]; simpa using hC2.1)
      (by rw [eqL]; simpa using hC2.2.1)
      (by rw [eqL]; simpa using hC2.2.2)⟩
  by_cases hC3 : 0 ≤ (-2 : ℤ) • w 1 + w 2 ∧ 0 ≤ -w 1 ∧ 0 ≤ w 0
  · exact ⟨3, mk3 3 _ _ _ rfl
      (by rw [eqL]; simpa using hC3.1)
      (by rw [eqL]; simpa using hC3.2.1)
      (by rw [eqL]; simpa using hC3.2.2)⟩
  by_cases hC4 : 0 ≤ (-2 : ℤ) • w 0 + w 1 + (4 : ℤ) • w 2 ∧ 0 ≤ -w 2 ∧ 0 ≤ -w 0 + (2 : ℤ) • w 2
  · exact ⟨4, mk3 4 _ _ _ rfl
      (by rw [eqL]; simpa using hC4.1)
      (by rw [eqL]; simpa using hC4.2.1)
      (by rw [eqL]; simpa using hC4.2.2)⟩
  by_cases hC5 : 0 ≤ (4 : ℤ) • w 0 - (2 : ℤ) • w 1 + w 2 ∧ 0 ≤ -w 0 ∧ 0 ≤ (2 : ℤ) • w 0 - w 1
  · exact ⟨5, mk3 5 _ _ _ rfl
      (by rw [eqL]; convert hC5.1 using 1; simp only [neg_zsmul, sub_eq_add_neg, one_zsmul])
      (by rw [eqL]; simpa using hC5.2.1)
      (by rw [eqL]; convert hC5.2.2 using 1; simp [sub_eq_add_neg])⟩
  by_cases hC6 : 0 ≤ w 0 + (4 : ℤ) • w 1 - (2 : ℤ) • w 2 ∧ 0 ≤ -w 1 ∧ 0 ≤ (2 : ℤ) • w 1 - w 2
  · exact ⟨6, mk3 6 _ _ _ rfl
      (by rw [eqL]; convert hC6.1 using 1; simp only [neg_zsmul, sub_eq_add_neg, one_zsmul])
      (by rw [eqL]; simpa using hC6.2.1)
      (by rw [eqL]; convert hC6.2.2 using 1; simp [sub_eq_add_neg])⟩
  -- Otherwise `w` lies in cone 7!
  have zlin : ∀ (a b c : G) (p1 q1 r1 p2 q2 r2 : ℤ),
      p1 = p2 → q1 = q2 → r1 = r2 →
      p1 • a + q1 • b + r1 • c = p2 • a + q2 • b + r2 • c := by
    rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
  have cyc : ∀ a b c : G,
      ¬ (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) →
      ¬ (0 ≤ a - (2 : ℤ) • c ∧ 0 ≤ -c ∧ 0 ≤ b) →
      ¬ (0 ≤ (-2 : ℤ) • a + b ∧ 0 ≤ -a ∧ 0 ≤ c) →
      ¬ (0 ≤ (-2 : ℤ) • b + c ∧ 0 ≤ -b ∧ 0 ≤ a) →
      ¬ (0 ≤ (4 : ℤ) • a - (2 : ℤ) • b + c ∧ 0 ≤ -a ∧ 0 ≤ (2 : ℤ) • a - b) →
      ¬ (0 ≤ a + (4 : ℤ) • b - (2 : ℤ) • c ∧ 0 ≤ -b ∧ 0 ≤ (2 : ℤ) • b - c) →
      0 ≤ (-4 : ℤ) • a + (2 : ℤ) • b + (-1 : ℤ) • c := by
    intro a b c n0 n1 n2 n3 n5 n6
    by_contra hlt
    have hpos : 0 < (4 : ℤ) • a - (2 : ℤ) • b + c := by
      have hneg := lt_of_not_ge hlt
      have heq : -((4 : ℤ) • a - (2 : ℤ) • b + c) = (-4 : ℤ) • a + (2 : ℤ) • b + (-1 : ℤ) • c := by
        simp only [neg_zsmul, sub_eq_add_neg, neg_add_rev, neg_neg, one_zsmul]; abel
      exact neg_neg_iff_pos.mp (heq.symm ▸ hneg)
    rcases le_or_gt a 0 with ha | ha
    · rcases le_or_gt 0 ((2 : ℤ) • a - b) with hab | hab
      · exact n5 ⟨le_of_lt hpos, neg_nonneg.mpr ha, hab⟩
      · have hba : 0 < (-2 : ℤ) • a + b := by
          have heq : -((2 : ℤ) • a - b) = (-2 : ℤ) • a + b := by simp only [neg_zsmul, sub_eq_add_neg, neg_add_rev, neg_neg]; abel
          exact heq ▸ neg_pos.mpr hab
        rcases le_or_gt 0 c with hc | hc
        · exact n2 ⟨le_of_lt hba, neg_nonneg.mpr ha, hc⟩
        · have h2ba : 0 < (-2 : ℤ) • a + b + ((-2 : ℤ) • a + b) := add_pos hba hba
          have h1 : (4 : ℤ) • a - (2 : ℤ) • b < 0 := by
            have heq : -((4 : ℤ) • a - (2 : ℤ) • b) = (-2 : ℤ) • a + b + ((-2 : ℤ) • a + b) := by
              rw [show (4 : ℤ) = 2 + 2 from rfl, add_zsmul]; simp only [neg_zsmul, sub_eq_add_neg, neg_add_rev, neg_neg]; abel
            exact neg_pos.mp (heq.symm ▸ h2ba)
          exact lt_asymm hpos (add_neg h1 hc)
    · rcases le_or_gt b 0 with hb | hb
      · rcases le_or_gt 0 ((-2 : ℤ) • b + c) with hbc | hbc
        · exact n3 ⟨hbc, neg_nonneg.mpr hb, le_of_lt ha⟩
        · have hcb : 0 < (2 : ℤ) • b - c := by
            have heq : -((-2 : ℤ) • b + c) = (2 : ℤ) • b - c := by simp only [neg_zsmul, sub_eq_add_neg, neg_add_rev, neg_neg]; abel
            exact heq ▸ neg_pos.mpr hbc
          have h6 : 0 ≤ a + (4 : ℤ) • b - (2 : ℤ) • c := by
            have heq : a + (4 : ℤ) • b - (2 : ℤ) • c = a + ((2 : ℤ) • b - c) + ((2 : ℤ) • b - c) := by
              rw [show (4 : ℤ) = 2 + 2 from rfl, show (2 : ℤ) = 1 + 1 from rfl, add_zsmul, add_zsmul]
              simp only [sub_eq_add_neg, one_zsmul]; abel
            rw [heq]; exact le_of_lt (add_pos (add_pos ha hcb) hcb)
          exact n6 ⟨h6, neg_nonneg.mpr hb, le_of_lt hcb⟩
      · rcases le_or_gt 0 c with hc | hc
        · exact n0 ⟨le_of_lt ha, le_of_lt hb, hc⟩
        · have hnc : 0 < -c := neg_pos.mpr hc
          have h1 : 0 ≤ a - (2 : ℤ) • c := by
            have heq : a - (2 : ℤ) • c = a + (-c) + (-c) := by
              rw [show (2 : ℤ) = 1 + 1 from rfl, add_zsmul]; simp only [sub_eq_add_neg, neg_add_rev, one_zsmul]; abel
            rw [heq]; exact le_of_lt (add_pos (add_pos ha hnc) hnc)
          exact n1 ⟨h1, le_of_lt hnc, le_of_lt hb⟩
  have hn1 : 0 ≤ evalLat w ![-4, 2, -1] :=
    cyc (w 0) (w 1) (w 2) hC0 hC1 hC2 hC3 hC5 hC6
  have hn2 : 0 ≤ evalLat w ![2, -1, -4] := by
    have h := cyc (w 2) (w 0) (w 1)
      (fun ⟨a, b, c⟩ => hC0 ⟨b, c, a⟩)
      (fun ⟨a, b, c⟩ => hC3 ⟨by convert a using 1; simp only [neg_zsmul, sub_eq_add_neg]; abel, b, c⟩)
      (fun ⟨a, b, c⟩ => hC1 ⟨by convert a using 1; simp only [neg_zsmul, sub_eq_add_neg]; abel, b, c⟩)
      (fun ⟨a, b, c⟩ => hC2 ⟨a, b, c⟩)
      (fun ⟨a, b, c⟩ => hC4 ⟨by convert a using 1; simp only [neg_zsmul, sub_eq_add_neg]; abel, b,
        by convert c using 1; simp only [sub_eq_add_neg]; abel⟩)
      (fun ⟨a, b, c⟩ => hC5 ⟨by convert a using 1; simp only [sub_eq_add_neg]; abel, b, c⟩)
    rw [eqL]; convert h using 1; abel
  have hn3 : 0 ≤ evalLat w ![-1, -4, 2] := by
    have h := cyc (w 1) (w 2) (w 0)
      (fun ⟨a, b, c⟩ => hC0 ⟨c, a, b⟩)
      (fun ⟨a, b, c⟩ => hC2 ⟨by convert a using 1; simp only [neg_zsmul, sub_eq_add_neg]; abel, b, c⟩)
      (fun ⟨a, b, c⟩ => hC3 ⟨a, b, c⟩)
      (fun ⟨a, b, c⟩ => hC1 ⟨by convert a using 1; simp only [neg_zsmul, sub_eq_add_neg]; abel, b, c⟩)
      (fun ⟨a, b, c⟩ => hC6 ⟨by convert a using 1; simp only [sub_eq_add_neg]; abel, b, c⟩)
      (fun ⟨a, b, c⟩ => hC4 ⟨by convert a using 1; simp only [neg_zsmul, sub_eq_add_neg]; abel, b,
        by convert c using 1; simp only [sub_eq_add_neg]; abel⟩)
    rw [eqL]; convert h using 1; abel
  let _ := zlin
  refine ⟨7, fun m hm => nsmul_nonneg_cancel (k := 9) (by omega) ?_⟩
  rw [← evalLat_nsmul]
  have d3 : 0 ≤ -2 * m 0 - m 2 := by have := hm 3 (by decide); simp [dot, ray] at this; omega
  have d5 : 0 ≤ -m 1 - 2 * m 2 := by have := hm 5 (by decide); simp [dot, ray] at this; omega
  have d4 : 0 ≤ -m 0 - 2 * m 1 := by have := hm 4 (by decide); simp [dot, ray] at this; omega
  have hdecomp : (9 : ℕ) • m =
      (-2 * m 0 - m 2).toNat • (![-4, 2, -1] : Lat) +
      (-m 1 - 2 * m 2).toNat • (![2, -1, -4] : Lat) +
      (-m 0 - 2 * m 1).toNat • (![-1, -4, 2] : Lat) := by
    funext t
    change (9 : ℤ) * m t = ((-2 * m 0 - m 2).toNat : ℤ) * (![-4, 2, -1] : Lat) t +
      ((-m 1 - 2 * m 2).toNat : ℤ) * (![2, -1, -4] : Lat) t +
      ((-m 0 - 2 * m 1).toNat : ℤ) * (![-1, -4, 2] : Lat) t
    rw [Int.toNat_of_nonneg d3, Int.toNat_of_nonneg d5, Int.toNat_of_nonneg d4]
    fin_cases t <;> dsimp <;> ring
  rw [hdecomp, evalLat_add, evalLat_add, evalLat_nsmul, evalLat_nsmul, evalLat_nsmul]
  exact add_nonneg (add_nonneg (nsmul_nonneg hn1 _) (nsmul_nonneg hn2 _)) (nsmul_nonneg hn3 _)

/-- 2D fan cover for `Star(ray 0)`, `Star(ray 1)`, `Star(ray 2)`. -/
lemma cover_star012 (u v : G) :
    (0 ≤ u ∧ 0 ≤ v) ∨ (0 ≤ u ∧ 0 ≤ -v) ∨
    (0 ≤ (-2 : ℤ) • u + v ∧ 0 ≤ -u) ∨ (0 ≤ -u ∧ 0 ≤ (2 : ℤ) • u - v) := by
  rcases le_or_gt 0 u with hu | hu
  · rcases le_or_gt 0 v with hv | hv
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr (Or.inl ⟨hu, neg_nonneg.mpr (le_of_lt hv)⟩)
  · have hnu : 0 ≤ -u := neg_nonneg.mpr (le_of_lt hu)
    rcases le_or_gt 0 ((2 : ℤ) • u - v) with h | h
    · exact Or.inr (Or.inr (Or.inr ⟨hnu, h⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨?_, hnu⟩))
      have heq : -((2 : ℤ) • u - v) = (-2 : ℤ) • u + v := by simp only [neg_zsmul, sub_eq_add_neg, neg_add_rev, neg_neg]; abel
      exact heq ▸ neg_nonneg.mpr (le_of_lt h)

/-- 2D fan cover for `Star(ray 3)`, `Star(ray 4)`, `Star(ray 5)`. -/
lemma cover_star345 (u v : G) :
    (0 ≤ u ∧ 0 ≤ v) ∨ (0 ≤ (-2 : ℤ) • u + v ∧ 0 ≤ -u) ∨
    (0 ≤ u + (4 : ℤ) • v ∧ 0 ≤ -v) ∨ (0 ≤ (2 : ℤ) • u - v ∧ 0 ≤ -u + (-4 : ℤ) • v) := by
  rcases le_or_gt 0 u with hu | hu
  · rcases le_or_gt 0 v with hv | hv
    · exact Or.inl ⟨hu, hv⟩
    · rcases le_or_gt 0 (u + (4 : ℤ) • v) with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨h, neg_nonneg.mpr (le_of_lt hv)⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
        · have h2u : 0 ≤ (2 : ℤ) • u := by
            rw [show (2 : ℤ) = 1 + 1 from rfl, add_zsmul, one_zsmul]; exact add_nonneg hu hu
          simpa only [sub_eq_add_neg, neg_zsmul, one_zsmul] using add_nonneg h2u (neg_nonneg.mpr (le_of_lt hv))
        · have heq : -(u + (4 : ℤ) • v) = -u + (-4 : ℤ) • v := by simp only [neg_zsmul, neg_add_rev]; abel
          exact heq ▸ neg_nonneg.mpr (le_of_lt h)
  · have hnu : 0 ≤ -u := neg_nonneg.mpr (le_of_lt hu)
    rcases le_or_gt 0 ((2 : ℤ) • u - v) with h | h
    · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
      have h4 : 0 ≤ (8 : ℤ) • u + (-4 : ℤ) • v := by
        have hs := add_nonneg (add_nonneg h h) (add_nonneg h h)
        have heq : (2 : ℤ) • u - v + ((2 : ℤ) • u - v) + ((2 : ℤ) • u - v + ((2 : ℤ) • u - v)) =
            (8 : ℤ) • u + (-4 : ℤ) • v := by
          rw [show (8 : ℤ) = 2 + 2 + 2 + 2 from rfl, show (-4 : ℤ) = -1 + -1 + -1 + -1 from rfl]
          simp only [add_zsmul, neg_one_zsmul, sub_eq_add_neg]; abel
        exact heq ▸ hs
      have h9 : 0 ≤ (9 : ℤ) • (-u) := by
        have : (9 : ℤ) • (-u) = (9 : ℕ) • (-u) := natCast_zsmul (-u) 9
        rw [this]; exact nsmul_nonneg hnu 9
      have heq : -u + (-4 : ℤ) • v = ((8 : ℤ) • u + (-4 : ℤ) • v) + (9 : ℤ) • (-u) := by
        have h89 : (8 : ℤ) • u + (9 : ℤ) • (-u) = (-1 : ℤ) • u := by
          rw [smul_neg, ← neg_zsmul, ← add_zsmul]; rfl
        rw [neg_one_zsmul] at h89
        calc -u + (-4 : ℤ) • v = ((8 : ℤ) • u + (9 : ℤ) • (-u)) + (-4 : ℤ) • v := by rw [h89]
          _ = ((8 : ℤ) • u + (-4 : ℤ) • v) + (9 : ℤ) • (-u) := by abel
      rw [heq]; exact add_nonneg h4 h9
    · refine Or.inr (Or.inl ⟨?_, hnu⟩)
      have heq : -((2 : ℤ) • u - v) = (-2 : ℤ) • u + v := by simp only [neg_zsmul, sub_eq_add_neg, neg_add_rev, neg_neg]; abel
      exact heq ▸ neg_nonneg.mpr (le_of_lt h)

end FanCover

/-- Basis of `ray a ^⊥ = {m : Lat | dot m (ray a) = 0}` for each `a : Fin 6`. -/
def rayPerpBasis : Fin 6 → Lat × Lat
  | 0 => (![0, 1, 0], ![0, 0, 1])
  | 1 => (![0, 0, 1], ![1, 0, 0])
  | 2 => (![1, 0, 0], ![0, 1, 0])
  | 3 => (![1, 0, -2], ![0, 1, 0])
  | 4 => (![-2, 1, 0], ![0, 0, 1])
  | 5 => (![0, -2, 1], ![1, 0, 0])

def rayPerpCoords (a : Fin 6) (m : Lat) : ℤ × ℤ :=
  match a with
  | 0 => (m 1, m 2)
  | 1 => (m 2, m 0)
  | 2 => (m 0, m 1)
  | 3 => (m 0, m 1)
  | 4 => (m 1, m 2)
  | 5 => (m 2, m 0)

lemma rayPerp_mem (a : Fin 6) :
    dot (rayPerpBasis a).1 (ray a) = 0 ∧ dot (rayPerpBasis a).2 (ray a) = 0 := by
  revert a; decide

lemma rayPerp_decomp (a : Fin 6) {m : Lat} (hm : dot m (ray a) = 0) :
    m = (rayPerpCoords a m).1 • (rayPerpBasis a).1 +
        (rayPerpCoords a m).2 • (rayPerpBasis a).2 := by
  fin_cases a <;> (
    simp [dot, ray] at hm
    funext t; fin_cases t <;> (simp [rayPerpCoords, rayPerpBasis]; try omega))

def rayPerpSub (a : Fin 6) : AddSubgroup Lat where
  carrier := {m | dot m (ray a) = 0}
  zero_mem' := dot_zero_left _
  add_mem' := fun {x y} h1 h2 => by change dot (x + y) _ = 0; rw [dot_add_left, h1, h2, add_zero]
  neg_mem' := fun {x} h1 => by change dot (-x) _ = 0; rw [dot_neg_left, h1, neg_zero]

def valUnitOf {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (x : Kˣ) : Additive (Γ₀ˣ)ᵒᵈ :=
  Additive.ofMul (OrderDual.toDual (Units.map v.toMonoidWithZeroHom.toMonoidHom x))

lemma valUnitOf_mul {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (x y : Kˣ) :
    valUnitOf v (x * y) = valUnitOf v x + valUnitOf v y := by
  simp only [valUnitOf, map_mul]; rfl

lemma valUnitOf_zpow {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (x : Kˣ) (n : ℤ) :
    valUnitOf v (x ^ n) = n • valUnitOf v x := by
  simp only [valUnitOf, map_zpow]; rfl

lemma valUnitOf_nonneg_iff {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (x : Kˣ) :
    (0 : Additive (Γ₀ˣ)ᵒᵈ) ≤ valUnitOf v x ↔ v (x : K) ≤ 1 :=
  Units.val_le_val.symm

lemma star_valuation_cover {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (a : Fin 6) (ψ : Multiplicative (rayPerpSub a) →* Kˣ) :
    ∃ c : Fin 8, a ∈ coneRays c ∧
      ∀ m ∈ dualMon c, ∀ (h0 : m ∈ rayPerpSub a),
        v (ψ (Multiplicative.ofAdd ⟨m, h0⟩) : K) ≤ 1 := by
  let b1 : rayPerpSub a := ⟨(rayPerpBasis a).1, (rayPerp_mem a).1⟩
  let b2 : rayPerpSub a := ⟨(rayPerpBasis a).2, (rayPerp_mem a).2⟩
  let u : Additive (Γ₀ˣ)ᵒᵈ := valUnitOf v (ψ (Multiplicative.ofAdd b1))
  let w : Additive (Γ₀ˣ)ᵒᵈ := valUnitOf v (ψ (Multiplicative.ofAdd b2))
  have eval_m : ∀ (m : Lat) (h0 : m ∈ rayPerpSub a),
      valUnitOf v (ψ (Multiplicative.ofAdd ⟨m, h0⟩)) =
        (rayPerpCoords a m).1 • u + (rayPerpCoords a m).2 • w := by
    intro m h0
    have heq : (⟨m, h0⟩ : rayPerpSub a) =
        (rayPerpCoords a m).1 • b1 + (rayPerpCoords a m).2 • b2 :=
      Subtype.ext (rayPerp_decomp a h0)
    rw [heq, ofAdd_add, map_mul, valUnitOf_mul, ofAdd_zsmul, ofAdd_zsmul,
      map_zpow, map_zpow, valUnitOf_zpow, valUnitOf_zpow]
  have checkCone : ∀ (c : Fin 8) (p1 q1 p2 q2 : ℤ) (D : ℕ),
      a ∈ coneRays c → 0 < D →
      0 ≤ p1 • u + q1 • w → 0 ≤ p2 • u + q2 • w →
      (∀ m ∈ dualMon c, m ∈ rayPerpSub a →
        ∃ n1 n2 : ℕ, (D : ℤ) * (rayPerpCoords a m).1 = n1 * p1 + n2 * p2 ∧
                     (D : ℤ) * (rayPerpCoords a m).2 = n1 * q1 + n2 * q2) →
      ∃ c : Fin 8, a ∈ coneRays c ∧
        ∀ m ∈ dualMon c, ∀ (h0 : m ∈ rayPerpSub a),
          v (ψ (Multiplicative.ofAdd ⟨m, h0⟩) : K) ≤ 1 := by
    intro c p1 q1 p2 q2 D hac hD h1 h2 hdec
    refine ⟨c, hac, fun m hm h0 => (valUnitOf_nonneg_iff v _).mp ?_⟩
    rw [eval_m m h0]
    obtain ⟨n1, n2, e1, e2⟩ := hdec m hm h0
    refine nsmul_nonneg_cancel hD ?_
    have hlin : D • ((rayPerpCoords a m).1 • u + (rayPerpCoords a m).2 • w) =
        n1 • (p1 • u + q1 • w) + n2 • (p2 • u + q2 • w) := by
      simp only [smul_add, ← natCast_zsmul, ← mul_zsmul, e1, e2, add_zsmul]
      abel
    rw [hlin]
    exact add_nonneg (nsmul_nonneg h1 n1) (nsmul_nonneg h2 n2)
  have mkNat2 : ∀ (c1 c2 p1 q1 p2 q2 p q D : ℤ),
      0 ≤ c1 → 0 ≤ c2 →
      D * p = c1 * p1 + c2 * p2 → D * q = c1 * q1 + c2 * q2 →
      ∃ n1 n2 : ℕ, D * p = n1 * p1 + n2 * p2 ∧ D * q = n1 * q1 + n2 * q2 := by
    intro c1 c2 p1 q1 p2 q2 p q D h1 h2 e1 e2
    exact ⟨c1.toNat, c2.toNat,
      by rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2],
      by rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]⟩
  have do012 : ∀ (cA cB cC cD : Fin 8),
      a ∈ coneRays cA → a ∈ coneRays cB → a ∈ coneRays cC → a ∈ coneRays cD →
      (∀ m ∈ dualMon cA, m ∈ rayPerpSub a → 0 ≤ (rayPerpCoords a m).1 ∧ 0 ≤ (rayPerpCoords a m).2) →
      (∀ m ∈ dualMon cB, m ∈ rayPerpSub a → 0 ≤ (rayPerpCoords a m).1 ∧ 0 ≤ -(rayPerpCoords a m).2) →
      (∀ m ∈ dualMon cC, m ∈ rayPerpSub a → 0 ≤ (rayPerpCoords a m).2 ∧
        0 ≤ -(rayPerpCoords a m).1 - 2 * (rayPerpCoords a m).2) →
      (∀ m ∈ dualMon cD, m ∈ rayPerpSub a → 0 ≤ -(rayPerpCoords a m).1 - 2 * (rayPerpCoords a m).2 ∧
        0 ≤ -(rayPerpCoords a m).2) →
      ∃ c : Fin 8, a ∈ coneRays c ∧
        ∀ m ∈ dualMon c, ∀ (h0 : m ∈ rayPerpSub a),
          v (ψ (Multiplicative.ofAdd ⟨m, h0⟩) : K) ≤ 1 := by
    intro cA cB cC cD hA hB hC hD pA pB pC pD
    rcases cover_star012 u w with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact checkCone cA 1 0 0 1 1 hA (by omega) (by simpa using h1) (by simpa using h2)
        (fun m hm h0 => mkNat2 _ _ 1 0 0 1 _ _ 1 (pA m hm h0).1 (pA m hm h0).2 (by ring) (by ring))
    · exact checkCone cB 1 0 0 (-1) 1 hB (by omega) (by simpa using h1) (by simpa using h2)
        (fun m hm h0 => mkNat2 _ _ 1 0 0 (-1) _ _ 1 (pB m hm h0).1 (pB m hm h0).2 (by ring) (by ring))
    · exact checkCone cC (-2) 1 (-1) 0 1 hC (by omega) (by simpa using h1) (by simpa using h2)
        (fun m hm h0 => mkNat2 _ _ (-2) 1 (-1) 0 _ _ 1 (pC m hm h0).1 (pC m hm h0).2 (by ring) (by ring))
    · exact checkCone cD (-1) 0 2 (-1) 1 hD (by omega) (by simpa using h1)
        (by simpa only [sub_eq_add_neg, neg_zsmul, one_zsmul] using h2)
        (fun m hm h0 => mkNat2 _ _ (-1) 0 2 (-1) _ _ 1 (pD m hm h0).1 (pD m hm h0).2 (by ring) (by ring))
  have do345 : ∀ (cA cB cC cD : Fin 8),
      a ∈ coneRays cA → a ∈ coneRays cB → a ∈ coneRays cC → a ∈ coneRays cD →
      (∀ m ∈ dualMon cA, m ∈ rayPerpSub a → 0 ≤ (rayPerpCoords a m).1 ∧ 0 ≤ (rayPerpCoords a m).2) →
      (∀ m ∈ dualMon cB, m ∈ rayPerpSub a → 0 ≤ (rayPerpCoords a m).2 ∧
        0 ≤ -(rayPerpCoords a m).1 - 2 * (rayPerpCoords a m).2) →
      (∀ m ∈ dualMon cC, m ∈ rayPerpSub a → 0 ≤ (rayPerpCoords a m).1 ∧
        0 ≤ 4 * (rayPerpCoords a m).1 - (rayPerpCoords a m).2) →
      (∀ m ∈ dualMon cD, m ∈ rayPerpSub a →
        0 ≤ 4 * (rayPerpCoords a m).1 - (rayPerpCoords a m).2 ∧
        0 ≤ -(rayPerpCoords a m).1 - 2 * (rayPerpCoords a m).2) →
      ∃ c : Fin 8, a ∈ coneRays c ∧
        ∀ m ∈ dualMon c, ∀ (h0 : m ∈ rayPerpSub a),
          v (ψ (Multiplicative.ofAdd ⟨m, h0⟩) : K) ≤ 1 := by
    intro cA cB cC cD hA hB hC hD pA pB pC pD
    rcases cover_star345 u w with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact checkCone cA 1 0 0 1 1 hA (by omega) (by simpa using h1) (by simpa using h2)
        (fun m hm h0 => mkNat2 _ _ 1 0 0 1 _ _ 1 (pA m hm h0).1 (pA m hm h0).2 (by ring) (by ring))
    · exact checkCone cB (-2) 1 (-1) 0 1 hB (by omega) (by simpa using h1) (by simpa using h2)
        (fun m hm h0 => mkNat2 _ _ (-2) 1 (-1) 0 _ _ 1 (pB m hm h0).1 (pB m hm h0).2 (by ring) (by ring))
    · exact checkCone cC 1 4 0 (-1) 1 hC (by omega) (by simpa using h1) (by simpa using h2)
        (fun m hm h0 => mkNat2 _ _ 1 4 0 (-1) _ _ 1 (pC m hm h0).1 (pC m hm h0).2 (by ring) (by ring))
    · exact checkCone cD 2 (-1) (-1) (-4) 9 hD (by omega)
        (by simpa only [sub_eq_add_neg, neg_zsmul, one_zsmul] using h1)
        (by simpa only [sub_eq_add_neg, neg_zsmul, one_zsmul] using h2)
        (fun m hm h0 => mkNat2 _ _ 2 (-1) (-1) (-4) _ _ 9 (pD m hm h0).1 (pD m hm h0).2 (by ring) (by ring))
  have d0 : ∀ m : Lat, dot m (ray 0) = m 0 := fun m => by change m 0 * 1 + m 1 * 0 + m 2 * 0 = m 0; omega
  have d1 : ∀ m : Lat, dot m (ray 1) = m 1 := fun m => by change m 0 * 0 + m 1 * 1 + m 2 * 0 = m 1; omega
  have d2 : ∀ m : Lat, dot m (ray 2) = m 2 := fun m => by change m 0 * 0 + m 1 * 0 + m 2 * 1 = m 2; omega
  have d3 : ∀ m : Lat, dot m (ray 3) = -2 * m 0 - m 2 := fun m => by change m 0 * (-2) + m 1 * 0 + m 2 * (-1) = _; omega
  have d4 : ∀ m : Lat, dot m (ray 4) = -m 0 - 2 * m 1 := fun m => by change m 0 * (-1) + m 1 * (-2) + m 2 * 0 = _; omega
  have d5 : ∀ m : Lat, dot m (ray 5) = -m 1 - 2 * m 2 := fun m => by change m 0 * 0 + m 1 * (-1) + m 2 * (-2) = _; omega
  fin_cases a
  · exact do012 0 1 3 6 (by decide) (by decide) (by decide) (by decide)
      (fun m hm _ => ⟨by have h1 := hm 1 (by decide); rw [d1 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 2 (by decide); rw [d2 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 1 (by decide); rw [d1 m] at h1; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 3 (by decide); change dot m (ray 0) = 0 at h0; rw [d3 m] at h1; rw [d0 m] at h0; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm _ => ⟨by have h1 := hm 2 (by decide); rw [d2 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 5 (by decide); rw [d5 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 5 (by decide); rw [d5 m] at h1; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 3 (by decide); change dot m (ray 0) = 0 at h0; rw [d3 m] at h1; rw [d0 m] at h0; dsimp only [rayPerpCoords]; omega⟩)
  · exact do012 0 2 1 4 (by decide) (by decide) (by decide) (by decide)
      (fun m hm _ => ⟨by have h1 := hm 2 (by decide); rw [d2 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 0 (by decide); rw [d0 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 2 (by decide); rw [d2 m] at h1; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 4 (by decide); change dot m (ray 1) = 0 at h0; rw [d4 m] at h1; rw [d1 m] at h0; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm _ => ⟨by have h1 := hm 0 (by decide); rw [d0 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 3 (by decide); rw [d3 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 3 (by decide); rw [d3 m] at h1; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 4 (by decide); change dot m (ray 1) = 0 at h0; rw [d4 m] at h1; rw [d1 m] at h0; dsimp only [rayPerpCoords]; omega⟩)
  · exact do012 0 3 2 5 (by decide) (by decide) (by decide) (by decide)
      (fun m hm _ => ⟨by have h1 := hm 0 (by decide); rw [d0 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 1 (by decide); rw [d1 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 0 (by decide); rw [d0 m] at h1; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 5 (by decide); change dot m (ray 2) = 0 at h0; rw [d5 m] at h1; rw [d2 m] at h0; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm _ => ⟨by have h1 := hm 1 (by decide); rw [d1 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 4 (by decide); rw [d4 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 4 (by decide); rw [d4 m] at h1; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 5 (by decide); change dot m (ray 2) = 0 at h0; rw [d5 m] at h1; rw [d2 m] at h0; dsimp only [rayPerpCoords]; omega⟩)
  · exact do345 1 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (fun m hm _ => ⟨by have h1 := hm 0 (by decide); rw [d0 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 1 (by decide); rw [d1 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm _ => ⟨by have h1 := hm 1 (by decide); rw [d1 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 4 (by decide); rw [d4 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 0 (by decide); rw [d0 m] at h1; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 5 (by decide); change dot m (ray 3) = 0 at h0; rw [d5 m] at h1; rw [d3 m] at h0; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 5 (by decide); change dot m (ray 3) = 0 at h0; rw [d5 m] at h1; rw [d3 m] at h0; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 4 (by decide); rw [d4 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
  · exact do345 2 5 4 7 (by decide) (by decide) (by decide) (by decide)
      (fun m hm _ => ⟨by have h1 := hm 1 (by decide); rw [d1 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 2 (by decide); rw [d2 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm _ => ⟨by have h1 := hm 2 (by decide); rw [d2 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 5 (by decide); rw [d5 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 1 (by decide); rw [d1 m] at h1; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 3 (by decide); change dot m (ray 4) = 0 at h0; rw [d3 m] at h1; rw [d4 m] at h0; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 3 (by decide); change dot m (ray 4) = 0 at h0; rw [d3 m] at h1; rw [d4 m] at h0; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 5 (by decide); rw [d5 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
  · exact do345 3 6 5 7 (by decide) (by decide) (by decide) (by decide)
      (fun m hm _ => ⟨by have h1 := hm 2 (by decide); rw [d2 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 0 (by decide); rw [d0 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm _ => ⟨by have h1 := hm 0 (by decide); rw [d0 m] at h1; dsimp only [rayPerpCoords]; omega,
                      by have h1 := hm 3 (by decide); rw [d3 m] at h1; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 2 (by decide); rw [d2 m] at h1; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 4 (by decide); change dot m (ray 5) = 0 at h0; rw [d4 m] at h1; rw [d5 m] at h0; dsimp only [rayPerpCoords]; omega⟩)
      (fun m hm h0 => ⟨by have h1 := hm 4 (by decide); change dot m (ray 5) = 0 at h0; rw [d4 m] at h1; rw [d5 m] at h0; dsimp only [rayPerpCoords]; omega,
                       by have h1 := hm 3 (by decide); rw [d3 m] at h1; dsimp only [rayPerpCoords]; omega⟩)

/-- Ordered triple of rays of each cone `i` and corresponding inward normals with `dot n_b (ray a_c) = D_i δ_{bc}`. -/
def coneRayVec : Fin 8 → Fin 3 → Fin 6
  | 0 => ![0, 1, 2] | 1 => ![0, 3, 1] | 2 => ![1, 4, 2] | 3 => ![2, 5, 0]
  | 4 => ![1, 3, 4] | 5 => ![2, 4, 5] | 6 => ![0, 5, 3] | 7 => ![3, 5, 4]

def coneNormVec : Fin 8 → Fin 3 → Lat
  | 0 => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  | 1 => ![![1, 0, -2], ![0, 0, -1], ![0, 1, 0]]
  | 2 => ![![-2, 1, 0], ![-1, 0, 0], ![0, 0, 1]]
  | 3 => ![![0, -2, 1], ![0, -1, 0], ![1, 0, 0]]
  | 4 => ![![-2, 1, 4], ![0, 0, -1], ![-1, 0, 2]]
  | 5 => ![![4, -2, 1], ![-1, 0, 0], ![2, -1, 0]]
  | 6 => ![![1, 4, -2], ![0, -1, 0], ![0, 2, -1]]
  | 7 => ![![-4, 2, -1], ![2, -1, -4], ![-1, -4, 2]]

def coneDet : Fin 8 → ℕ
  | 7 => 9
  | _ => 1

lemma coneNorm_mem (i : Fin 8) (b : Fin 3) : coneNormVec i b ∈ dualMon i :=
  ((by decide : ∀ (i : Fin 8) (b : Fin 3), ∀ a ∈ coneRays i, 0 ≤ dot (coneNormVec i b) (ray a)) i b)

lemma coneRay_mem_iff : ∀ (i : Fin 8) (a : Fin 6),
    a ∈ coneRays i ↔ ∃ b : Fin 3, coneRayVec i b = a := by decide

lemma coneRay_inj : ∀ (i : Fin 8) (b c : Fin 3),
    b ≠ c → coneRayVec i b ≠ coneRayVec i c := by decide

lemma coneNorm_decomp (i : Fin 8) (m : Lat) (hm : m ∈ dualMon i) :
    coneDet i • m =
      (dot m (ray (coneRayVec i 0))).toNat • coneNormVec i 0 +
      (dot m (ray (coneRayVec i 1))).toNat • coneNormVec i 1 +
      (dot m (ray (coneRayVec i 2))).toNat • coneNormVec i 2 := by
  have h0 : 0 ≤ dot m (ray (coneRayVec i 0)) := hm _ ((coneRay_mem_iff i _).mpr ⟨0, rfl⟩)
  have h1 : 0 ≤ dot m (ray (coneRayVec i 1)) := hm _ ((coneRay_mem_iff i _).mpr ⟨1, rfl⟩)
  have h2 : 0 ≤ dot m (ray (coneRayVec i 2)) := hm _ ((coneRay_mem_iff i _).mpr ⟨2, rfl⟩)
  funext t
  change (coneDet i : ℤ) * m t =
    ((dot m (ray (coneRayVec i 0))).toNat : ℤ) * coneNormVec i 0 t +
    ((dot m (ray (coneRayVec i 1))).toNat : ℤ) * coneNormVec i 1 t +
    ((dot m (ray (coneRayVec i 2))).toNat : ℤ) * coneNormVec i 2 t
  rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  fin_cases i <;> fin_cases t <;> (dsimp [coneDet, coneRayVec, coneNormVec, dot, ray]; push_cast; ring)

/-- Opposite cone across a 2-ray face of `coneRays i` (omitting `coneRayVec i b`). -/
lemma exists_opp_cone : ∀ (i : Fin 8) (b : Fin 3),
    ∃ j : Fin 8, coneRays i ∩ coneRays j = coneRays i \ {coneRayVec i b} := by decide

lemma coneNorm_decomp_z (i : Fin 8) (m : Lat) :
    (coneDet i : ℤ) • m =
      dot m (ray (coneRayVec i 0)) • coneNormVec i 0 +
      dot m (ray (coneRayVec i 1)) • coneNormVec i 1 +
      dot m (ray (coneRayVec i 2)) • coneNormVec i 2 := by
  funext t
  change (coneDet i : ℤ) * m t =
    dot m (ray (coneRayVec i 0)) * coneNormVec i 0 t +
    dot m (ray (coneRayVec i 1)) * coneNormVec i 1 t +
    dot m (ray (coneRayVec i 2)) * coneNormVec i 2 t
  fin_cases i <;> fin_cases t <;> (dsimp [coneDet, coneRayVec, coneNormVec, dot, ray]; push_cast; ring)

/-- Wall proportionality: if `m` is orthogonal to `coneRays i ∩ coneRays j` (of size 2), `m` is a multiple of `sepVec i j`. -/
lemma wall_prop (i j : Fin 8) (b : Fin 3)
    (hij : coneRays i ∩ coneRays j = coneRays i \ {coneRayVec i b})
    {m : Lat} (hm : ∀ a ∈ coneRays i ∩ coneRays j, dot m (ray a) = 0) :
    dot (sepVec i j) (ray (coneRayVec i b)) • m =
      dot m (ray (coneRayVec i b)) • sepVec i j := by
  have single_term : ∀ x : Lat, (∀ c : Fin 3, c ≠ b → dot x (ray (coneRayVec i c)) = 0) →
      (coneDet i : ℤ) • x = dot x (ray (coneRayVec i b)) • coneNormVec i b := by
    intro x hx
    rw [coneNorm_decomp_z i x]
    fin_cases b
    · rw [hx 1 (by decide), hx 2 (by decide)]; simp
    · rw [hx 0 (by decide), hx 2 (by decide)]; simp
    · rw [hx 0 (by decide), hx 1 (by decide)]; simp
  have h1 := single_term m fun c hcb =>
    hm _ (hij ▸ Finset.mem_sdiff.mpr
      ⟨(coneRay_mem_iff i _).mpr ⟨c, rfl⟩, Finset.notMem_singleton.mpr (coneRay_inj i c b hcb)⟩)
  have h2 := single_term (sepVec i j) fun c hcb =>
    (sepVec_spec i j).1 _ (hij ▸ Finset.mem_sdiff.mpr
      ⟨(coneRay_mem_iff i _).mpr ⟨c, rfl⟩, Finset.notMem_singleton.mpr (coneRay_inj i c b hcb)⟩)
  have hD : (coneDet i : ℤ) ≠ 0 := ((by decide : ∀ i : Fin 8, (coneDet i : ℤ) ≠ 0) i)
  funext t
  apply mul_left_cancel₀ hD
  have e1 := congrFun h1 t
  have e2 := congrFun h2 t
  simp only [Pi.smul_apply, zsmul_eq_mul] at e1 e2 ⊢
  linear_combination dot (sepVec i j) (ray (coneRayVec i b)) * e1 -
    dot m (ray (coneRayVec i b)) * e2

/-- Extension of `φ : ConeRing i →+* K` to `SubRing (mkDual S) →+* K` when `φ(mono u) ≠ 0`. -/
lemma extend_hom_to_face {K : Type*} [Field K] (i : Fin 8) (S : Finset (Fin 6))
    (hS : S ⊆ coneRays i) (φ : ConeRing i →+* K)
    (hφ_nz : ∀ m (hm : m ∈ dualMon i), (∀ a ∈ S, dot m (ray a) = 0) → φ (mono m hm) ≠ 0) :
    ∃ ψ : SubRing (mkDual S) →+* K,
      ψ.comp (subIncl (mkDual_anti hS)) = φ ∧
      ∀ m (hm : m ∈ mkDual S), (∀ a ∈ S, dot m (ray a) = 0) → ψ (mono m hm) ≠ 0 := by
  let u : Lat := (Finset.univ.filter (fun j : Fin 8 => S ⊆ coneRays j)).sum (sepVec i)
  -- Simpler: pick `u = ∑ b : Fin 3, if coneRayVec i b ∈ S then 0 else coneNormVec i b`!
  classical
  let u' : Lat := Finset.univ.sum (fun b : Fin 3 =>
    if coneRayVec i b ∈ S then (0 : Lat) else coneNormVec i b)
  have hu' : u' ∈ dualMon i :=
    sum_mem fun b _ => by split_ifs; exact zero_mem _; exact coneNorm_mem i b
  have hu'0 : ∀ a ∈ S, dot u' (ray a) = 0 := by
    intro a ha
    have ⟨b₀, hb₀⟩ := (coneRay_mem_iff i a).mp (hS ha)
    subst hb₀
    have northo : ∀ (i : Fin 8) (b b₀ : Fin 3), b ≠ b₀ →
        dot (coneNormVec i b) (ray (coneRayVec i b₀)) = 0 := by decide
    have : ∀ b : Fin 3, dot (if coneRayVec i b ∈ S then 0 else coneNormVec i b)
        (ray (coneRayVec i b₀)) = 0 := by
      intro b
      split_ifs with h
      · exact dot_zero_left _
      · exact northo i b b₀ (fun heq => h (heq ▸ ha))
    simp only [u', dot, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun b _ => this b
  have hu'1 : ∀ a ∈ coneRays i \ S, 1 ≤ dot u' (ray a) := by
    intro a ha
    simp only [Finset.mem_sdiff] at ha
    obtain ⟨b₀, rfl⟩ := (coneRay_mem_iff i a).mp ha.1
    have hdiag : ∀ (i : Fin 8) (b : Fin 3),
        1 ≤ dot (coneNormVec i b) (ray (coneRayVec i b)) := by decide
    have hnonneg : ∀ (i : Fin 8) (b c : Fin 3),
        0 ≤ dot (coneNormVec i b) (ray (coneRayVec i c)) := by decide
    have hsum : dot u' (ray (coneRayVec i b₀)) =
        Finset.univ.sum (fun b : Fin 3 =>
          dot (if coneRayVec i b ∈ S then 0 else coneNormVec i b) (ray (coneRayVec i b₀))) := by
      simp only [u', dot, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [hsum]
    have hle := Finset.single_le_sum (f := fun b : Fin 3 =>
        dot (if coneRayVec i b ∈ S then (0 : Lat) else coneNormVec i b) (ray (coneRayVec i b₀)))
        (fun b _ => by split_ifs with h; exact (dot_zero_left _).ge; exact hnonneg i b b₀) (Finset.mem_univ b₀)
    simp only [ha.2, ↓reduceIte] at hle
    exact (hdiag i b₀).trans hle
  have hnu' : -u' ∈ mkDual S := fun a ha => by rw [dot_neg_left, hu'0 a ha, neg_zero]
  have hloc : ∀ m ∈ mkDual S, ∃ n : ℕ, m + n • u' ∈ dualMon i := by
    intro m hm
    have hinter : coneRays i ∩ S = S := Finset.inter_eq_right.mpr hS
    rw [← hinter] at hm
    exact exists_add_nsmul_mem (fun a ha => by rw [hu'0 a (Finset.mem_inter.mp ha).2]) (fun a ha => hu'1 a ha) hm
  let hle : dualMon i ≤ mkDual S := mkDual_anti hS
  let _ : Algebra (ConeRing i) (SubRing (mkDual S)) := (subIncl hle).toAlgebra
  have : IsLocalization.Away (mono u' hu') (SubRing (mkDual S)) :=
    isLocalization_away_subIncl hle hu' hnu' hloc
  have hunit : IsUnit (φ (mono u' hu')) := Ne.isUnit (hφ_nz u' hu' hu'0)
  let ψ : SubRing (mkDual S) →+* K := IsLocalization.Away.lift (mono u' hu') hunit
  have hcomp : ψ.comp (subIncl hle) = φ :=
    RingHom.ext (fun x => IsLocalization.Away.lift_eq (mono u' hu') hunit x)
  refine ⟨ψ, hcomp, fun m hm hm0 => ?_⟩
  obtain ⟨n, hn⟩ := hloc m hm
  have hmul : ψ (mono m hm) * φ (mono u' hu') ^ n = φ (mono (m + n • u') hn) := by
    have h1 : φ (mono (m + n • u') hn) = ψ (subIncl hle (mono (m + n • u') hn)) := by
      rw [← RingHom.comp_apply, hcomp]
    have h2 : φ (mono u' hu') = ψ (subIncl hle (mono u' hu')) := by
      rw [← RingHom.comp_apply, hcomp]
    rw [h1, h2, subIncl_mono, subIncl_mono, ← map_pow, ← map_mul, mono_pow, ← mono_add]
  have hrhs : φ (mono (m + n • u') hn) ≠ 0 :=
    hφ_nz _ hn (fun a ha => by rw [dot_add_left, dot_nsmul_left, hm0 a ha, hu'0 a ha]; simp)
  intro hzero
  rw [hzero, zero_mul] at hmul
  exact hrhs hmul.symm

/-- Core algebraic valuative existence lemma on rings. -/
lemma ring_valuative_lift {R K : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (i : Fin 8) (φ : ConeRing i →+* K) :
    ∃ (j : Fin 8) (ρ : ConeRing j →+* R),
      ((algebraMap R K).comp ρ).comp (subIncl (le_refl _)) = (algebraMap R K).comp ρ ∧
      ∃ ψ : InterRing i j →+* K,
        ψ.comp (homIJ i j) = φ ∧ ψ.comp (homIJRight i j) = (algebraMap R K).comp ρ := by
  let v := ValuationRing.valuation R K
  have liftOfLe : ∀ (j : Fin 8) (φj : ConeRing j →+* K),
      (∀ m (hm : m ∈ dualMon j), v (φj (mono m hm)) ≤ 1) →
      ∃ ρ : ConeRing j →+* R, (algebraMap R K).comp ρ = φj := by
    intro j φj hle
    have hmem : ∀ x : ConeRing j, ∃ r : R, algebraMap R K r = φj x := by
      intro x
      rw [← ValuationRing.mem_integer_iff]
      change v (φj x) ≤ 1
      refine subRing_ind (P := fun x => v (φj x) ≤ 1) (by rw [map_zero, v.map_zero]; exact zero_le) (fun _ _ h1 h2 => by rw [map_add]; exact (v.map_add_le_max' _ _).trans (max_le h1 h2)) (fun a c => ?_) x
      have hsc : AddMonoidAlgebra.single a c = (c : ConeRing j) * mono a.1 a.2 := by
        change _ = AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single a 1
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [hsc, map_mul, map_intCast, v.map_mul]
      have hc : v (c : K) ≤ 1 := by
        rw [show (c : K) = algebraMap R K (c : R) by simp]
        exact (ValuationRing.mem_integer_iff R K _).mpr ⟨c, rfl⟩
      exact mul_le_one' hc (hle a.1 a.2)
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    let rf : ConeRing j → R := fun x => Classical.choose (hmem x)
    have hrf : ∀ x, algebraMap R K (rf x) = φj x := fun x => Classical.choose_spec (hmem x)
    refine ⟨{ toFun := rf
              map_zero' := hinj (by rw [hrf, map_zero, map_zero])
              map_one' := hinj (by rw [hrf, map_one, map_one])
              map_add' := fun x y => hinj (by rw [hrf, map_add, map_add, hrf, hrf])
              map_mul' := fun x y => hinj (by rw [hrf, map_mul, map_mul, hrf, hrf]) },
            RingHom.ext hrf⟩
  classical
  let S : Finset (Fin 6) :=
    (Finset.univ.filter (fun b : Fin 3 => φ (mono (coneNormVec i b) (coneNorm_mem i b)) = 0)).image
      (coneRayVec i)
  have hS : S ⊆ coneRays i := by
    intro a ha
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨b, _, rfl⟩ := ha
    exact (coneRay_mem_iff i _).mpr ⟨b, rfl⟩
  have hzero_iff : ∀ m (hm : m ∈ dualMon i),
      φ (mono m hm) = 0 ↔ ∃ a ∈ S, 0 < dot m (ray a) := by
    intro m hm
    have hdec := coneNorm_decomp i m hm
    have hD : 0 < coneDet i := by fin_cases i <;> decide
    have hpow : φ (mono m hm) ^ coneDet i =
        φ (mono (coneNormVec i 0) (coneNorm_mem i 0)) ^ (dot m (ray (coneRayVec i 0))).toNat *
        φ (mono (coneNormVec i 1) (coneNorm_mem i 1)) ^ (dot m (ray (coneRayVec i 1))).toNat *
        φ (mono (coneNormVec i 2) (coneNorm_mem i 2)) ^ (dot m (ray (coneRayVec i 2))).toNat := by
      have hsum_m : (dot m (ray (coneRayVec i 0))).toNat • coneNormVec i 0 +
          (dot m (ray (coneRayVec i 1))).toNat • coneNormVec i 1 +
          (dot m (ray (coneRayVec i 2))).toNat • coneNormVec i 2 ∈ dualMon i :=
        add_mem (add_mem (nsmul_mem (coneNorm_mem i 0) _) (nsmul_mem (coneNorm_mem i 1) _))
          (nsmul_mem (coneNorm_mem i 2) _)
      have h01 := add_mem (nsmul_mem (coneNorm_mem i 0) (dot m (ray (coneRayVec i 0))).toNat)
        (nsmul_mem (coneNorm_mem i 1) (dot m (ray (coneRayVec i 1))).toNat)
      rw [← map_pow, mono_pow, mono_eq hdec _ hsum_m,
        mono_add _ _ h01 (nsmul_mem (coneNorm_mem i 2) _),
        mono_add _ _ (nsmul_mem (coneNorm_mem i 0) _) (nsmul_mem (coneNorm_mem i 1) _),
        ← mono_pow, ← mono_pow, ← mono_pow,
        map_mul, map_mul, map_pow, map_pow, map_pow]
    rw [← pow_eq_zero_iff hD.ne', hpow, mul_eq_zero, mul_eq_zero]
    have term_iff : ∀ b : Fin 3,
        φ (mono (coneNormVec i b) (coneNorm_mem i b)) ^ (dot m (ray (coneRayVec i b))).toNat = 0 ↔
        φ (mono (coneNormVec i b) (coneNorm_mem i b)) = 0 ∧ 0 < dot m (ray (coneRayVec i b)) := by
      intro b
      have hnn : 0 ≤ dot m (ray (coneRayVec i b)) := hm _ ((coneRay_mem_iff i _).mpr ⟨b, rfl⟩)

      by_cases hp : 0 < dot m (ray (coneRayVec i b))
      · have hne0 : (dot m (ray (coneRayVec i b))).toNat ≠ 0 := by omega
        rw [pow_eq_zero_iff hne0]; simp [hp]
      · have heq0 : (dot m (ray (coneRayVec i b))).toNat = 0 := by omega
        rw [heq0, pow_zero]; simp [hp]
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((h0 | h1) | h2)
      · rw [term_iff 0] at h0; exact ⟨_, ⟨0, h0.1, rfl⟩, h0.2⟩
      · rw [term_iff 1] at h1; exact ⟨_, ⟨1, h1.1, rfl⟩, h1.2⟩
      · rw [term_iff 2] at h2; exact ⟨_, ⟨2, h2.1, rfl⟩, h2.2⟩
    · rintro ⟨_, ⟨b, hb0, rfl⟩, hpos⟩
      fin_cases b
      · exact Or.inl (Or.inl ((term_iff 0).mpr ⟨hb0, hpos⟩))
      · exact Or.inl (Or.inr ((term_iff 1).mpr ⟨hb0, hpos⟩))
      · exact Or.inr ((term_iff 2).mpr ⟨hb0, hpos⟩)
  have hφ_nz : ∀ m (hm : m ∈ dualMon i), (∀ a ∈ S, dot m (ray a) = 0) → φ (mono m hm) ≠ 0 := by
    intro m hm h0 hz
    obtain ⟨a, ha, hpos⟩ := (hzero_iff m hm).mp hz
    linarith [h0 a ha]
  obtain ⟨ψS, hψS, hψS_nz⟩ := extend_hom_to_face i S hS φ hφ_nz
  have hψS_zero : ∀ m (hm : m ∈ mkDual S), (∃ a ∈ S, 0 < dot m (ray a)) → ψS (mono m hm) = 0 := by
    intro m hm ⟨a, ha, hpos⟩
    have hinter : coneRays i ∩ S = S := Finset.inter_eq_right.mpr hS
    -- Multiply by a high power of `u ∈ dualMon i` orthogonal to `S` to land in `dualMon i`
    obtain ⟨j_eq, hj_eq⟩ : ∃ u ∈ dualMon i, (∀ x ∈ S, dot u (ray x) = 0) ∧
        ∃ n : ℕ, m + n • u ∈ dualMon i := by
      classical
      let u : Lat := Finset.univ.sum (fun b : Fin 3 =>
        if coneRayVec i b ∈ S then (0 : Lat) else coneNormVec i b)
      have hu : u ∈ dualMon i :=
        sum_mem fun b _ => by split_ifs; exact zero_mem _; exact coneNorm_mem i b
      have hu0 : ∀ x ∈ S, dot u (ray x) = 0 := by
        intro x hx
        obtain ⟨b₀, rfl⟩ := (coneRay_mem_iff i x).mp (hS hx)
        have northo : ∀ (i : Fin 8) (b b₀ : Fin 3), b ≠ b₀ →
            dot (coneNormVec i b) (ray (coneRayVec i b₀)) = 0 := by decide
        simp only [u, dot, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with h
        · exact dot_zero_left _
        · exact northo i b b₀ (fun e => h (e ▸ hx))
      have hu1 : ∀ x ∈ coneRays i \ S, 1 ≤ dot u (ray x) := by
        intro x hx
        simp only [Finset.mem_sdiff] at hx
        obtain ⟨b₀, rfl⟩ := (coneRay_mem_iff i x).mp hx.1
        have hdiag : ∀ (i : Fin 8) (b : Fin 3),
            1 ≤ dot (coneNormVec i b) (ray (coneRayVec i b)) := by decide
        have hnn : ∀ (i : Fin 8) (b c : Fin 3),
            0 ≤ dot (coneNormVec i b) (ray (coneRayVec i c)) := by decide
        simp only [u, dot, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
        have hle := Finset.single_le_sum (f := fun b : Fin 3 =>
          dot (if coneRayVec i b ∈ S then (0 : Lat) else coneNormVec i b) (ray (coneRayVec i b₀)))
          (fun b _ => by split_ifs with h; exact (dot_zero_left _).ge; exact hnn i b b₀) (Finset.mem_univ b₀)
        simp only [hx.2, ↓reduceIte] at hle
        exact (hdiag i b₀).trans hle
      refine ⟨u, hu, hu0, ?_⟩
      have hm' : m ∈ mkDual (coneRays i ∩ S) := by rwa [hinter]
      exact exists_add_nsmul_mem (fun x hx => by rw [hu0 x (Finset.mem_inter.mp hx).2]) (fun x hx => hu1 x hx) hm'
    rcases hj_eq with ⟨hu, hu0, n, hn⟩
    have hprod : ψS (mono m hm) * ψS (mono (n • j_eq) (mkDual_anti hS (nsmul_mem hu n))) = 0 := by
      rw [← map_mul, ← mono_add]
      have : ψS (mono (m + n • j_eq) (mkDual_anti hS hn)) = φ (mono (m + n • j_eq) hn) := by
        rw [← subIncl_mono (mkDual_anti hS), ← RingHom.comp_apply, hψS]
      rw [this]
      exact (hzero_iff _ hn).mpr ⟨a, ha, by rw [dot_add_left, dot_nsmul_left, hu0 a ha]; omega⟩
    have hnz : ψS (mono (n • j_eq) (mkDual_anti hS (nsmul_mem hu n))) ≠ 0 :=
      hψS_nz _ _ (fun x hx => by rw [dot_nsmul_left, hu0 x hx, mul_zero])
    exact (mul_eq_zero.mp hprod).resolve_right hnz
  have finishWith : ∀ (j : Fin 8) (hSj : S ⊆ coneRays j),
      (∀ m (hm : m ∈ dualMon j), (∀ a ∈ S, dot m (ray a) = 0) →
        v (ψS (mono m (mkDual_anti hSj hm))) ≤ 1) →
      ∃ (j : Fin 8) (ρ : ConeRing j →+* R),
        ((algebraMap R K).comp ρ).comp (subIncl (le_refl _)) = (algebraMap R K).comp ρ ∧
        ∃ ψ : InterRing i j →+* K,
          ψ.comp (homIJ i j) = φ ∧ ψ.comp (homIJRight i j) = (algebraMap R K).comp ρ := by
    intro j hSj hval
    have hSij : S ⊆ coneRays i ∩ coneRays j := Finset.subset_inter hS hSj
    let ψIJ : InterRing i j →+* K := ψS.comp (subIncl (mkDual_anti hSij))
    let φj : ConeRing j →+* K := ψS.comp (subIncl (mkDual_anti hSj))
    have hle_all : ∀ m (hm : m ∈ dualMon j), v (φj (mono m hm)) ≤ 1 := by
      intro m hm
      simp only [φj, RingHom.comp_apply, subIncl_mono]
      by_cases hall : ∀ a ∈ S, dot m (ray a) = 0
      · exact hval m hm hall
      · push Not at hall
        obtain ⟨a, ha, hne⟩ := hall
        have hpos : 0 < dot m (ray a) := lt_of_le_of_ne (hm a (hSj ha)) hne.symm
        rw [hψS_zero m (mkDual_anti hSj hm) ⟨a, ha, hpos⟩, v.map_zero]
        exact zero_le
    obtain ⟨ρ, hρ⟩ := liftOfLe j φj hle_all
    refine ⟨j, ρ, by rw [subIncl_refl, RingHom.comp_id], ψIJ, ?_, ?_⟩
    · simp only [ψIJ, homIJ, RingHom.comp_assoc, subIncl_comp, hψS]
    · simp only [ψIJ, homIJRight, subIncl_comp, RingHom.comp_assoc, hρ, φj]
  -- Case split on `S.card ∈ {0, 1, 2, 3}` (since `S ⊆ coneRays i` and `(coneRays i).card = 3`).
  have hcard : S.card ≤ 3 :=
    (Finset.card_le_card hS).trans ((by decide : ∀ i : Fin 8, (coneRays i).card ≤ 3) i)
  have hunit_of_perp : ∀ m (h0 : ∀ a ∈ S, dot m (ray a) = 0),
      IsUnit (ψS (mono m (fun a ha => by rw [h0 a ha]))) :=
    fun m h0 => Ne.isUnit (hψS_nz m _ h0)
  interval_cases hsc : S.card
  · -- `S = ∅`: generic point in the 3-torus!
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hsc
    let unitHom : Multiplicative Lat →* Kˣ :=
      { toFun := fun m => (hunit_of_perp (Multiplicative.toAdd m)
          (fun _ ha => by rw [hS0] at ha; exact absurd ha (Finset.notMem_empty _))).unit
        map_one' := Units.ext (by simp [mono_zero])
        map_mul' := fun x y => Units.ext (by
          change ψS (mono (Multiplicative.toAdd x + Multiplicative.toAdd y) _) = _
          rw [mono_add, map_mul]; rfl) }
    let w : Fin 3 → Additive ((ValuationRing.ValueGroup R K)ˣ)ᵒᵈ := fun t =>
      valUnitOf v (unitHom (Multiplicative.ofAdd (Pi.single t (1 : ℤ))))
    obtain ⟨j, hj⟩ := cover_3d w
    refine finishWith j (by rw [hS0]; exact Finset.empty_subset _) (fun m hm _ => ?_)
    have hm_eq : m = m 0 • Pi.single 0 1 + m 1 • Pi.single 1 1 + m 2 • Pi.single 2 1 := by
      funext t; fin_cases t <;> simp
    have hval_eq : valUnitOf v (unitHom (Multiplicative.ofAdd m)) = evalLat w m := by
      have hmz : ∀ (k : ℤ) (x : Lat),
          valUnitOf v (unitHom (Multiplicative.ofAdd (k • x))) =
            k • valUnitOf v (unitHom (Multiplicative.ofAdd x)) := fun k x => by
        rw [ofAdd_zsmul, map_zpow, valUnitOf_zpow]
      have hma : ∀ x y : Lat,
          valUnitOf v (unitHom (Multiplicative.ofAdd (x + y))) =
            valUnitOf v (unitHom (Multiplicative.ofAdd x)) +
              valUnitOf v (unitHom (Multiplicative.ofAdd y)) := fun x y => by
        rw [ofAdd_add, map_mul, valUnitOf_mul]
      calc valUnitOf v (unitHom (Multiplicative.ofAdd m))
          = valUnitOf v (unitHom (Multiplicative.ofAdd
              (m 0 • Pi.single 0 1 + m 1 • Pi.single 1 1 + m 2 • Pi.single 2 1))) := by
            rw [← hm_eq]
        _ = evalLat w m := by rw [hma, hma, hmz, hmz, hmz]; rfl
    exact (valUnitOf_nonneg_iff v _).mp (hval_eq ▸ hj m hm)
  · -- `S = {a}`: 1-ray star (2-torus)!
    obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp hsc
    let ψPerp : Multiplicative (rayPerpSub a) →* Kˣ :=
      { toFun := fun x => (hunit_of_perp (Multiplicative.toAdd x).1
          (fun y hx => by have hy : y = a := Finset.mem_singleton.mp (hSa ▸ hx); subst hy; exact (Multiplicative.toAdd x).2)).unit
        map_one' := Units.ext (by simp [mono_zero])
        map_mul' := fun x y => Units.ext (by
          change ψS (mono ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1) _) = _
          rw [mono_add, map_mul]; rfl) }
    obtain ⟨j, haj, hj⟩ := star_valuation_cover v a ψPerp
    refine finishWith j (by rw [hSa]; exact Finset.singleton_subset_iff.mpr haj) (fun m hm h0 => ?_)
    exact hj m hm (h0 a (by rw [hSa]; exact Finset.mem_singleton_self a))
  · -- `S` has 2 rays: wall between `i` and opposite cone `j` (1-torus)!
    have hsub_card : (coneRays i \ S).card = 1 := by
      have hci : (coneRays i).card = 3 := ((by decide : ∀ i : Fin 8, (coneRays i).card = 3) i)
      have := Finset.card_sdiff_add_card_eq_card hS
      omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hsub_card
    have ha₀_mem : a₀ ∈ coneRays i := (Finset.mem_sdiff.mp (ha₀ ▸ Finset.mem_singleton_self a₀)).1
    obtain ⟨b, rfl⟩ := (coneRay_mem_iff i a₀).mp ha₀_mem
    have hSeq : S = coneRays i \ {coneRayVec i b} := by
      ext x; constructor
      · intro hx
        refine Finset.mem_sdiff.mpr ⟨hS hx, ?_⟩
        rw [Finset.mem_singleton]; rintro rfl
        have : coneRayVec i b ∈ coneRays i \ S := ha₀ ▸ Finset.mem_singleton_self _
        exact (Finset.mem_sdiff.mp this).2 hx
      · intro hx
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
        by_contra hnx
        have : x ∈ coneRays i \ S := Finset.mem_sdiff.mpr ⟨hx.1, hnx⟩
        rw [ha₀, Finset.mem_singleton] at this
        exact hx.2 this
    obtain ⟨j, hij⟩ := exists_opp_cone i b
    have hSij : coneRays i ∩ coneRays j = S := hij.trans hSeq.symm
    let u := sepVec i j
    have hu_perp : ∀ x ∈ S, dot u (ray x) = 0 := fun x hx =>
      (sepVec_spec i j).1 x (hSij.symm ▸ hx)
    have hu_pos : 1 ≤ dot u (ray (coneRayVec i b)) := by
      apply (sepVec_spec i j).2
      rw [← Finset.sdiff_inter_self_left, hSij, hSeq]
      simp [ha₀_mem]
    have hnu_perp : ∀ x ∈ S, dot (-u) (ray x) = 0 := fun x hx => by
      rw [dot_neg_left, hu_perp x hx, neg_zero]
    have huS : u ∈ mkDual S := fun x hx => by rw [hu_perp x hx]
    have hnuS : -u ∈ mkDual S := fun x hx => by rw [hnu_perp x hx]
    have hmul1 : ψS (mono u huS) * ψS (mono (-u) hnuS) = 1 := by
      rw [← map_mul, ← mono_add]
      exact (congrArg ψS (mono_eq (by simp) _ (mkDual S).zero_mem)).trans (map_one ψS)
    rcases le_total (v (ψS (mono u huS))) 1 with hle | hge
    · refine finishWith i hS (fun m hm h0 => ?_)
      have kpos : 0 < (dot u (ray (coneRayVec i b))).toNat := by omega
      have d_nn : 0 ≤ dot m (ray (coneRayVec i b)) := hm _ ha₀_mem
      have hprop := wall_prop i j b hij (fun x hx => h0 x (hSij ▸ hx))
      have hprop_nat : (dot u (ray (coneRayVec i b))).toNat • m =
          (dot m (ray (coneRayVec i b))).toNat • u := by
        funext t
        have := congrFun hprop t
        simp only [Pi.smul_apply, nsmul_eq_mul, zsmul_eq_mul,
          Int.toNat_of_nonneg (by omega : 0 ≤ dot u (ray (coneRayVec i b))),
          Int.toNat_of_nonneg d_nn] at this ⊢
        exact this
      have hpow_le : v (ψS (mono m (mkDual_anti hS hm))) ^
          (dot u (ray (coneRayVec i b))).toNat ≤ 1 := by
        rw [← v.map_pow, ← map_pow, mono_pow,
          mono_eq hprop_nat _ (nsmul_mem huS _),
          ← mono_pow, map_pow, v.map_pow]
        exact pow_le_one' hle _
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge hpow_le (one_lt_pow' hgt kpos.ne')
    · have hinv_le : v (ψS (mono (-u) hnuS)) ≤ 1 := by
        have hprod : v (ψS (mono u huS)) *
            v (ψS (mono (-u) hnuS)) = 1 := by
          rw [← v.map_mul, hmul1, v.map_one]
        by_contra hgt
        push Not at hgt
        have : (1 : ValuationRing.ValueGroup R K) <
            v (ψS (mono u huS)) * v (ψS (mono (-u) hnuS)) :=
          lt_of_lt_of_le hgt (by rw [mul_comm]; simpa only [mul_one] using mul_le_mul_right hge (v (ψS (mono (-u) hnuS))))
        exact ne_of_gt this hprod
      have hSj : S ⊆ coneRays j := hSij ▸ Finset.inter_subset_right
      -- Pick the unique ray `a₁ ∈ coneRays j \ S`
      have hsub_j : (coneRays j \ S).card = 1 := by
        have hcj : (coneRays j).card = 3 := ((by decide : ∀ j : Fin 8, (coneRays j).card = 3) j)
        have := Finset.card_sdiff_add_card_eq_card hSj
        omega
      obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hsub_j
      have ha₁_j : a₁ ∈ coneRays j := (Finset.mem_sdiff.mp (ha₁ ▸ Finset.mem_singleton_self a₁)).1
      have ha₁_ni : a₁ ∉ coneRays i := by
        intro hi
        have : a₁ ∈ S := hSij ▸ Finset.mem_inter.mpr ⟨hi, ha₁_j⟩
        exact (Finset.mem_sdiff.mp (ha₁ ▸ Finset.mem_singleton_self a₁)).2 this
      obtain ⟨b₁, rfl⟩ := (coneRay_mem_iff j a₁).mp ha₁_j
      have hji : coneRays j ∩ coneRays i = coneRays j \ {coneRayVec j b₁} := by
        rw [Finset.inter_comm, hSij]
        ext x; constructor
        · intro hx
          refine Finset.mem_sdiff.mpr ⟨hSj hx, ?_⟩
          rw [Finset.mem_singleton]; rintro rfl
          exact ha₁_ni (hS hx)
        · intro hx
          simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
          by_contra hnx
          have : x ∈ coneRays j \ S := Finset.mem_sdiff.mpr ⟨hx.1, hnx⟩
          rw [ha₁, Finset.mem_singleton] at this
          exact hx.2 this
      have hji_pos : 1 ≤ dot (sepVec j i) (ray (coneRayVec j b₁)) :=
        (sepVec_spec j i).2 _ (Finset.mem_sdiff.mpr ⟨ha₁_j, ha₁_ni⟩)
      refine finishWith j hSj (fun m hm h0 => ?_)
      have kpos : 0 < (dot (sepVec j i) (ray (coneRayVec j b₁))).toNat := by omega
      have d_nn : 0 ≤ dot m (ray (coneRayVec j b₁)) := hm _ ha₁_j
      have hprop := wall_prop j i b₁ hji (fun x hx => h0 x (by rw [Finset.inter_comm, hSij] at hx; exact hx))
      have hprop_nat : (dot (sepVec j i) (ray (coneRayVec j b₁))).toNat • m =
          (dot m (ray (coneRayVec j b₁))).toNat • (-u) := by
        rw [← sepVec_neg i j]
        funext t
        have := congrFun hprop t
        simp only [Pi.smul_apply, nsmul_eq_mul, zsmul_eq_mul,
          Int.toNat_of_nonneg (by omega : 0 ≤ dot (sepVec j i) (ray (coneRayVec j b₁))),
          Int.toNat_of_nonneg d_nn] at this ⊢
        exact this
      have hpow_le : v (ψS (mono m (mkDual_anti hSj hm))) ^
          (dot (sepVec j i) (ray (coneRayVec j b₁))).toNat ≤ 1 := by
        rw [← v.map_pow, ← map_pow, mono_pow,
          mono_eq hprop_nat _ (nsmul_mem hnuS _),
          ← mono_pow, map_pow, v.map_pow]
        exact pow_le_one' hinv_le _
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge hpow_le (one_lt_pow' hgt kpos.ne')
  · -- `S = coneRays i`: fixed point! Every `m ≠ 0` in `dualMon i` maps to `0`.
    have hSeq : S = coneRays i := Finset.eq_of_subset_of_card_le hS (by
      have : (coneRays i).card = 3 := ((by decide : ∀ i : Fin 8, (coneRays i).card = 3) i)
      omega)
    refine finishWith i hS (fun m hm h0 => ?_)
    have hm0 : m = 0 := by
      have hdec := coneNorm_decomp i m hm
      have e0 : dot m (ray (coneRayVec i 0)) = 0 :=
        h0 _ (hSeq ▸ (coneRay_mem_iff i _).mpr ⟨0, rfl⟩)
      have e1 : dot m (ray (coneRayVec i 1)) = 0 :=
        h0 _ (hSeq ▸ (coneRay_mem_iff i _).mpr ⟨1, rfl⟩)
      have e2 : dot m (ray (coneRayVec i 2)) = 0 :=
        h0 _ (hSeq ▸ (coneRay_mem_iff i _).mpr ⟨2, rfl⟩)
      rw [e0, e1, e2] at hdec
      simp only [Int.toNat_zero, zero_smul, add_zero] at hdec
      have hD : (coneDet i : ℤ) ≠ 0 := by fin_cases i <;> decide
      funext t
      have ht := congrFun hdec t
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_left hD
    subst hm0
    change v (ψS 1) ≤ 1
    rw [map_one, v.map_one]

lemma primeSpec_specializes {A : Type*} [CommRing A] {p q : PrimeSpectrum A}
    (h : p.asIdeal ≤ q.asIdeal) : p ⤳ q :=
  specializes_iff_forall_closed.mpr fun Z hZ hpZ => by
    obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp hZ
    exact fun r hrs => h (hpZ hrs)

/-- Helper: every morphism `Spec A ⟶ X` from a local ring `A` factors through some `iota i`. -/
lemma factor_local_through_chart {A : Type} [CommRing A] [IsLocalRing A]
    (g : Spec (CommRingCat.of A) ⟶ X) :
    ∃ (i : Fin 8) (φ : ConeRing i →+* A),
      Spec.map (CommRingCat.ofHom φ) ≫ iota i = g := by
  let x0 : PrimeSpectrum A := IsLocalRing.closedPoint A
  obtain ⟨i, y, hy⟩ := iota_surj (g.base x0)
  let Uopen : (Spec (CommRingCat.of A)).Opens := g ⁻¹ᵁ (iota i).opensRange
  have hx0 : x0 ∈ Uopen := ⟨y, hy⟩
  have hrange : Set.range g.base ⊆ Set.range (iota i).base := by
    rintro _ ⟨p, rfl⟩
    have hspec : p ⤳ x0 :=
      primeSpec_specializes (IsLocalRing.le_maximalIdeal p.2.ne_top)
    exact hspec.mem_open Uopen.isOpen hx0
  let g' : Spec (CommRingCat.of A) ⟶ chartU i := IsOpenImmersion.lift (iota i) g hrange
  have hg' : g' ≫ iota i = g := IsOpenImmersion.lift_fac (iota i) g hrange
  refine ⟨i, (Spec.fullyFaithful.preimage g').unop.hom, ?_⟩
  have hmap : Spec.map (CommRingCat.ofHom (Spec.fullyFaithful.preimage g').unop.hom) = g' :=
    Spec.fullyFaithful.map_preimage g'
  rw [hmap, hg']

/-- Helper: two morphisms `Spec (ConeRing i) ← Spec A → Spec (ConeRing j)` agreeing in `X` factor through `InterRing i j`. -/
lemma factor_chart_overlap {A : Type} [CommRing A] (i j : Fin 8)
    (φ₁ : ConeRing i →+* A) (φ₂ : ConeRing j →+* A)
    (heq : Spec.map (CommRingCat.ofHom φ₁) ≫ iota i =
           Spec.map (CommRingCat.ofHom φ₂) ≫ iota j) :
    ∃ ψ : InterRing i j →+* A,
      ψ.comp (homIJ i j) = φ₁ ∧ ψ.comp (homIJRight i j) = φ₂ := by
  let hc := toricGlue.vPullbackConeIsLimit i j
  let liftV : Spec (CommRingCat.of A) ⟶ chartV (i, j) :=
    hc.lift (PullbackCone.mk (Spec.map (CommRingCat.ofHom φ₁)) (Spec.map (CommRingCat.ofHom φ₂)) (show _ ≫ toricGlue.ι i = _ ≫ toricGlue.ι j from heq))
  have h1 : liftV ≫ mapF i j = Spec.map (CommRingCat.ofHom φ₁) :=
    hc.fac _ WalkingCospan.left
  have h2 : liftV ≫ mapT i j ≫ mapF j i = Spec.map (CommRingCat.ofHom φ₂) :=
    hc.fac _ WalkingCospan.right
  let ψ : InterRing i j →+* A := (Spec.fullyFaithful.preimage liftV).unop.hom
  have hψ : Spec.map (CommRingCat.ofHom ψ) = liftV := Spec.fullyFaithful.map_preimage liftV
  have ring_of_spec : ∀ {B : Type} [CommRing B] (α β : B →+* A),
      Spec.map (CommRingCat.ofHom α) = Spec.map (CommRingCat.ofHom β) → α = β := by
    intro B _ α β h
    have hop : (CommRingCat.ofHom α).op = (CommRingCat.ofHom β).op :=
      Spec.fullyFaithful.map_injective h
    exact CommRingCat.hom_ext_iff.mp (Quiver.Hom.op_inj hop)
  refine ⟨ψ, ?_, ?_⟩
  · apply ring_of_spec
    rw [CommRingCat.ofHom_comp, Spec.map_comp, hψ]; exact h1
  · apply ring_of_spec
    have htf : mapT i j ≫ mapF j i = Spec.map (CommRingCat.ofHom (homIJRight i j)) :=
      specMap_subIncl_comp _ _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, hψ, ← htf, h2]

lemma glue_chart_comm (i j : Fin 8) :
    mapF i j ≫ iota i =
      Spec.map (CommRingCat.ofHom (homIJRight i j)) ≫ iota j := by
  have htf : mapT i j ≫ mapF j i = Spec.map (CommRingCat.ofHom (homIJRight i j)) :=
    specMap_subIncl_comp _ _
  have hgc : mapF i j ≫ iota i = mapT i j ≫ mapF j i ≫ iota j :=
    (toricGlue.glue_condition i j).symm
  rw [hgc, ← Category.assoc (mapT i j), htf]

lemma projF_valuative_existence : ValuativeCriterion.Existence projF := by
  intro S
  let _ := S.commRing; let _ := S.domain; let _ := S.valuationRing
  let _ := S.field; let _ := S.algebra; let _ := S.isFractionRing
  obtain ⟨i, φ, hφ⟩ := factor_local_through_chart S.i₁
  obtain ⟨j, ρ, _, ψ, hψi, hψj⟩ := ring_valuative_lift (R := S.R) (K := S.K) i φ
  refine ⟨⟨Spec.map (CommRingCat.ofHom ρ) ≫ iota j, ?_, hom_to_baseZ_ext _ _⟩⟩
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hψj,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← glue_chart_comm i j,
    ← Category.assoc, mapF, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψi, hφ]

lemma projF_valuative_uniqueness : ValuativeCriterion.Uniqueness projF := by
  intro S
  let _ := S.commRing; let _ := S.domain; let _ := S.valuationRing
  let _ := S.field; let _ := S.algebra; let _ := S.isFractionRing
  refine ⟨fun l₁ l₂ => ?_⟩
  obtain ⟨i, ρ₁, hρ₁⟩ := factor_local_through_chart l₁.l
  obtain ⟨j, ρ₂, hρ₂⟩ := factor_local_through_chart l₂.l
  have hK' : Spec.map (CommRingCat.ofHom ((algebraMap S.R S.K).comp ρ₁)) ≫ iota i =
      Spec.map (CommRingCat.ofHom ((algebraMap S.R S.K).comp ρ₂)) ≫ iota j := by
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
      Category.assoc, Category.assoc, hρ₁, hρ₂, l₁.fac_left, l₂.fac_left]
  obtain ⟨ψ, hψ₁, hψ₂⟩ := factor_chart_overlap i j _ _ hK'
  have hinj : Function.Injective (algebraMap S.R S.K) := IsFractionRing.injective S.R S.K
  have hu_unit : IsUnit (ρ₁ (mono (sepVec i j) (sepVec_mem_dual i j))) := by
    refine mk_isUnit _ (ρ₂ (mono (sepVec j i) (sepVec_mem_dual j i))) (hinj ?_)
    rw [map_mul, map_one]
    have e1 : algebraMap S.R S.K (ρ₁ (mono (sepVec i j) (sepVec_mem_dual i j))) =
        ψ (homIJ i j (mono (sepVec i j) (sepVec_mem_dual i j))) :=
      (RingHom.congr_fun hψ₁ _).symm
    have e2 : algebraMap S.R S.K (ρ₂ (mono (sepVec j i) (sepVec_mem_dual j i))) =
        ψ (homIJRight i j (mono (sepVec j i) (sepVec_mem_dual j i))) :=
      (RingHom.congr_fun hψ₂ _).symm
    rw [e1, e2, homIJ, homIJRight, subIncl_mono, subIncl_mono, ← map_mul, ← mono_add]
    exact (congrArg ψ (mono_eq (by rw [sepVec_neg]; simp) _ (interMon i j).zero_mem)).trans
      (map_one ψ)
  let _ : Algebra (ConeRing i) (InterRing i j) := (homIJ i j).toAlgebra
  have : IsLocalization.Away (mono (sepVec i j) (sepVec_mem_dual i j)) (InterRing i j) :=
    isLocalization_away_subIncl _ (sepVec_mem_dual i j) (neg_sepVec_mem_inter i j)
      (fun _ hm => inter_localize i j hm)
  let σ : InterRing i j →+* S.R :=
    IsLocalization.Away.lift (mono (sepVec i j) (sepVec_mem_dual i j)) hu_unit
  have hσ₁ : σ.comp (homIJ i j) = ρ₁ :=
    RingHom.ext (fun x => IsLocalization.Away.lift_eq
      (mono (sepVec i j) (sepVec_mem_dual i j)) hu_unit x)
  have hσK : (algebraMap S.R S.K).comp σ = ψ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (mono (sepVec i j) (sepVec_mem_dual i j)))
    rw [RingHom.comp_assoc]; exact hσ₁.symm ▸ hψ₁.symm
  have hσ₂ : σ.comp (homIJRight i j) = ρ₂ :=
    RingHom.ext fun x => hinj (by
      calc algebraMap S.R S.K (σ (homIJRight i j x))
          = ((algebraMap S.R S.K).comp σ) (homIJRight i j x) := rfl
        _ = (ψ.comp (homIJRight i j)) x := by rw [hσK]; rfl
        _ = algebraMap S.R S.K (ρ₂ x) := by rw [hψ₂]; rfl)
  have hll : l₁.l = l₂.l := by
    rw [← hρ₁, ← hρ₂, ← hσ₁, ← hσ₂, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
      Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
    congr 1
    exact glue_chart_comm i j
  cases l₁; cases l₂; congr

lemma X_compact : CompactSpace X := by
  have huniv : (Set.univ : Set X) = ⋃ i : Fin 8, Set.range (iota i).base := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    exact iota_surj x
  refine ⟨by
    rw [huniv]
    refine isCompact_iUnion fun i => ?_
    have _ : CompactSpace (toricGlue.U i) := by
      change CompactSpace (PrimeSpectrum (ConeRing i)); infer_instance
    exact isCompact_range (iota i).continuous⟩

lemma chart_inter_isCompact (i j : Fin 8) (r₁ : ConeRing i) (r₂ : ConeRing j) :
    IsCompact (((iota i).base '' ((PrimeSpectrum.basicOpen r₁ : Set (PrimeSpectrum (ConeRing i))))) ∩
               ((iota j).base '' ((PrimeSpectrum.basicOpen r₂ : Set (PrimeSpectrum (ConeRing j)))))) := by
  have _ : IsOpenImmersion (mapF i j) := mapF_open i j
  let ψ : chartV (i, j) ⟶ X := mapF i j ≫ iota i
  have hψj : ψ = Spec.map (CommRingCat.ofHom (homIJRight i j)) ≫ iota j :=
    glue_chart_comm i j
  have heq : (((iota i).base '' ((PrimeSpectrum.basicOpen r₁ : Set (PrimeSpectrum (ConeRing i))))) ∩
              ((iota j).base '' ((PrimeSpectrum.basicOpen r₂ : Set (PrimeSpectrum (ConeRing j)))))) =
      ψ.base '' (PrimeSpectrum.basicOpen (homIJ i j r₁ * homIJRight i j r₂) :
        Set (PrimeSpectrum (InterRing i j))) := by
    ext x; constructor
    · rintro ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hy₂eq⟩⟩
      let hc := toricGlue.vPullbackConeIsLimit i j
      have _ : y₁.asIdeal.IsPrime := y₁.isPrime
      let k := FractionRing (ConeRing i ⧸ y₁.asIdeal)
      let qhom : ConeRing i →+* k :=
        (algebraMap (ConeRing i ⧸ y₁.asIdeal) k).comp (Ideal.Quotient.mk y₁.asIdeal)
      let p₁ : Spec (CommRingCat.of k) ⟶ chartU i := Spec.map (CommRingCat.ofHom qhom)
      let pt0 : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
      have hp1_base : p₁.base pt0 = y₁ := PrimeSpectrum.ext (Ideal.ext fun r => by
        change qhom r = 0 ↔ r ∈ y₁.asIdeal
        simp only [qhom, RingHom.comp_apply]
        rw [(IsFractionRing.injective (ConeRing i ⧸ y₁.asIdeal) k).eq_iff' (map_zero _),
          Ideal.Quotient.eq_zero_iff_mem])
      have hp : (p₁ ≫ iota i).base pt0 = (iota j).base y₂ := by
        change (iota i).base (p₁.base pt0) = _; rw [hp1_base, hy₂eq]
      have hrange_j : Set.range (p₁ ≫ iota i).base ⊆ Set.range (iota j).base := by
        rintro _ ⟨pt, rfl⟩
        have hpt : pt = pt0 := PrimeSpectrum.ext (by
          have hpr := pt.isPrime
          ext a; simp only [pt0, Ideal.mem_bot]
          exact ⟨fun ha => by_contra fun hne => hpr.ne_top (pt.asIdeal.eq_top_of_isUnit_mem ha (Ne.isUnit hne)),
                 fun h0 => h0 ▸ pt.asIdeal.zero_mem⟩)
        rw [hpt, hp]; exact ⟨y₂, rfl⟩
      let p₂ : Spec (CommRingCat.of k) ⟶ chartU j :=
        IsOpenImmersion.lift (iota j) (p₁ ≫ iota i) hrange_j
      have hp₂_eq : p₁ ≫ iota i = p₂ ≫ iota j :=
        (IsOpenImmersion.lift_fac (iota j) (p₁ ≫ iota i) hrange_j).symm
      let pV : Spec (CommRingCat.of k) ⟶ chartV (i, j) :=
        hc.lift (PullbackCone.mk p₁ p₂ (show p₁ ≫ toricGlue.ι i = p₂ ≫ toricGlue.ι j from hp₂_eq))
      let z : chartV (i, j) := pV.base pt0
      have hz1 : (mapF i j).base z = y₁ := by
        change (pV ≫ mapF i j).base pt0 = y₁
        have hfac : pV ≫ mapF i j = p₁ := hc.fac _ WalkingCospan.left
        rw [hfac, hp1_base]
      have hz2 : (Spec.map (CommRingCat.ofHom (homIJRight i j))).base z = y₂ := by
        apply (iota j).isOpenEmbedding.injective
        change (Spec.map (CommRingCat.ofHom (homIJRight i j)) ≫ iota j).base z = _
        rw [← hψj]; change (iota i).base ((mapF i j).base z) = _
        rw [hz1, hy₂eq]
      refine ⟨z, ?_, ?_⟩
      · change ¬ (homIJ i j r₁ * homIJRight i j r₂ ∈ z.asIdeal)
        rw [z.isPrime.mul_mem_iff_mem_or_mem, not_or]
        exact ⟨by rwa [← hz1] at hy₁, by rwa [← hz2] at hy₂⟩
      · change (iota i).base ((mapF i j).base z) = _; rw [hz1]
    · rintro ⟨z, hz, rfl⟩
      change ¬ (homIJ i j r₁ * homIJRight i j r₂ ∈ z.asIdeal) at hz
      rw [z.isPrime.mul_mem_iff_mem_or_mem, not_or] at hz
      refine ⟨⟨(mapF i j).base z, hz.1, rfl⟩,
              ⟨(Spec.map (CommRingCat.ofHom (homIJRight i j))).base z, hz.2, ?_⟩⟩
      change (Spec.map (CommRingCat.ofHom (homIJRight i j)) ≫ iota j).base z = _
      rw [← hψj]
  rw [heq]
  exact (PrimeSpectrum.isCompact_basicOpen _).image ψ.continuous

lemma X_quasiSeparated : QuasiSeparatedSpace X := by
  refine ⟨fun U V hUo hUc hVo hVc => ?_⟩
  let B : (Σ i : Fin 8, ConeRing i) → Set X := fun p =>
    (iota p.1).base '' ((PrimeSpectrum.basicOpen p.2 : Set (PrimeSpectrum (ConeRing p.1))))
  have hB_open : ∀ p, IsOpen (B p) := fun p => by
    have _ := toricGlue.ι_isOpenImmersion p.1
    exact (iota p.1).isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen p.2).isOpen
  have cover_open : ∀ {W : Set X}, IsOpen W → IsCompact W →
      ∃ F : Finset (Σ i : Fin 8, ConeRing i), W = ⋃ p ∈ F, B p := by
    intro W hWo hWc
    have hnbhd : ∀ x ∈ W, ∃ p, x ∈ B p ∧ B p ⊆ W := by
      intro x hx
      obtain ⟨i, y, rfl⟩ := iota_surj x
      have hy : y ∈ (iota i).base ⁻¹' W := hx
      obtain ⟨_, ⟨r, rfl⟩, hyr, hrW⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp
          (PrimeSpectrum.isBasis_basic_opens (R := ConeRing i))
          (x := y) (U := ⟨(iota i).base ⁻¹' W, hWo.preimage (iota i).continuous⟩) hy
      exact ⟨⟨i, r⟩, ⟨y, hyr, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hrW hz⟩
    choose p hp_mem hp_sub using hnbhd
    obtain ⟨F0, hF0⟩ := hWc.elim_finite_subcover (fun x : W => B (p x.1 x.2))
      (fun x => hB_open _) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hp_mem x hx⟩)
    classical
    refine ⟨F0.image (fun x : W => p x.1 x.2), Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨w, hwF, hxw⟩ := Set.mem_iUnion₂.mp (hF0 hx)
      exact Set.mem_iUnion₂.mpr ⟨p w.1 w.2, Finset.mem_image_of_mem _ hwF, hxw⟩
    · intro x hx
      obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hq
      exact hp_sub w.1 w.2 hxq
  obtain ⟨FU, rfl⟩ := cover_open hUo hUc
  obtain ⟨FV, rfl⟩ := cover_open hVo hVc
  have hdist : (⋃ p ∈ FU, B p) ∩ (⋃ q ∈ FV, B q) = ⋃ p ∈ FU, ⋃ q ∈ FV, B p ∩ B q := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]; aesop
  rw [hdist]
  exact FU.isCompact_biUnion fun p _ => FV.isCompact_biUnion fun q _ =>
    chart_inter_isCompact p.1 q.1 p.2 q.2

lemma projF_isProper : IsProper projF := by
  have _ : CompactSpace X := X_compact
  have _ : QuasiSeparatedSpace X := X_quasiSeparated
  have hqc : QuasiCompact projF := by
    let isoTerm : baseZ ≅ ⊤_ Scheme :=
      { hom := terminal.from baseZ
        inv := toBaseZ (⊤_ Scheme)
        hom_inv_id := hom_to_baseZ_ext _ _
        inv_hom_id := terminal.hom_ext _ _ }
    have h1 : QuasiCompact (terminal.from X) := (compactSpace_iff_quasiCompact X).mp X_compact
    have h2 : projF = terminal.from X ≫ isoTerm.inv := hom_to_baseZ_ext _ _
    rw [h2]
    have _ : QuasiCompact (terminal.from X) := h1
    infer_instance
  have hqs : QuasiSeparated projF := inferInstance
  have hlft : LocallyOfFiniteType projF := by
    have _ : ∀ i : toricGlue.openCover.I₀, IsAffine (toricGlue.openCover.X i) :=
      fun i => inferInstanceAs (IsAffine (chartU i))
    rw [HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType) toricGlue.openCover]
    intro i
    have hcomp : toricGlue.openCover.f i ≫ projF =
        Spec.map (CommRingCat.ofHom (algebraMap ℤ (ConeRing i))) :=
      hom_to_baseZ_ext _ _
    have hspec : LocallyOfFiniteType
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ConeRing i)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr (coneRing_finiteType i)
    rw [← hcomp] at hspec
    have hft := hspec.finiteType_appLE (isAffineOpen_top baseZ)
      (isAffineOpen_top (chartU i)) (fun _ _ => trivial)
    have heq : (toricGlue.openCover.f i ≫ projF).appLE ⊤ ⊤ (fun _ _ => trivial) =
        (toricGlue.openCover.f i ≫ projF).appTop := by
      change _ ≫ (chartU i).presheaf.map _ = _
      exact (congrArg (_ ≫ ·) ((chartU i).presheaf.map_id (op ⊤))).trans (Category.comp_id _)
    rwa [← heq]
  have hvc : ValuativeCriterion projF := fun S => by
    have ⟨l⟩ := (projF_valuative_existence S).exists_lift
    have hsub := projF_valuative_uniqueness S
    exact ⟨{ default := l, uniq := fun a => hsub.elim a l }⟩
  rw [IsProper.eq_valuativeCriterion]
  exact ⟨⟨⟨hvc, hqc⟩, hqs⟩, hlft⟩

def fin4to8 (r : Fin 4) : Fin 8 := ⟨r.val, by omega⟩

/-! ## Section 4: The explicit section `secS : Spec ℤ ⟶ X` for `(14/15, 6/35, 10/21)` -/

def secQ : Fin 3 → ℚ := ![14 / 15, 6 / 35, 10 / 21]

def secQpow (m : Lat) : ℚ := (secQ 0) ^ (m 0) * (secQ 1) ^ (m 1) * (secQ 2) ^ (m 2)

lemma secQ_ne (t : Fin 3) : secQ t ≠ 0 := by fin_cases t <;> norm_num [secQ]

lemma secQpow_zero : secQpow 0 = 1 := by simp [secQpow]

lemma secQpow_add (m₁ m₂ : Lat) : secQpow (m₁ + m₂) = secQpow m₁ * secQpow m₂ := by
  simp only [secQpow, Pi.add_apply, zpow_add₀ (secQ_ne _)]
  ring

def secDen : Fin 4 → ℤ
  | 0 => 105
  | 1 => 70
  | 2 => 42
  | 3 => 30

def secPrime : Fin 4 → ℤ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7

lemma secDen_ne_zero (r : Fin 4) : (secDen r : ℚ) ≠ 0 := by
  fin_cases r <;> norm_num [secDen]

lemma secGens_div (r : Fin 4) :
    ∀ g ∈ coneGens (fin4to8 r), ∃ (a : ℤ) (k : ℕ),
      secQpow g * (secDen r : ℚ) ^ k = (secPrime r * a : ℤ) := by
  fin_cases r
  · intro g hg; change g ∈ coneGens 0 at hg
    simp only [coneGens, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨49, 1, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
    · exact ⟨9, 1, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
    · exact ⟨25, 1, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
  · intro g hg; change g ∈ coneGens 1 at hg
    simp only [coneGens, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨470596, 3, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
    · exact ⟨49, 1, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
    · exact ⟨4, 1, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
  · intro g hg; change g ∈ coneGens 2 at hg
    simp only [coneGens, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨27 * 108, 3, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
    · exact ⟨9, 1, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
    · exact ⟨4, 1, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
  · intro g hg; change g ∈ coneGens 3 at hg
    simp only [coneGens, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨62500, 3, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
    · exact ⟨25, 1, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩
    · exact ⟨4, 1, by dsimp [secQpow, secQ, secDen, secPrime]; norm_num⟩

lemma secDual_in_loc (r : Fin 4) {m : Lat} (hm : m ∈ dualMon (fin4to8 r)) :
    ∃ (a : ℤ) (k : ℕ), secQpow m * (secDen r : ℚ) ^ k = a ∧ (m ≠ 0 → secPrime r ∣ a) := by
  refine AddSubmonoid.closure_induction (fun g hg => ?_) ?_
    (fun m₁ m₂ _ _ ih₁ ih₂ => ?_) (dualMon_le_closure (fin4to8 r) hm)
  · obtain ⟨a, k, hk⟩ := secGens_div r g hg
    exact ⟨secPrime r * a, k, hk, fun _ => dvd_mul_right _ _⟩
  · exact ⟨1, 0, by simp [secQpow_zero], fun h => absurd rfl h⟩
  · obtain ⟨a₁, k₁, h₁, hd₁⟩ := ih₁
    obtain ⟨a₂, k₂, h₂, hd₂⟩ := ih₂
    refine ⟨a₁ * a₂, k₁ + k₂, ?_, fun hne => ?_⟩
    · rw [secQpow_add, pow_add, show secQpow m₁ * secQpow m₂ * ((secDen r : ℚ) ^ k₁ * (secDen r : ℚ) ^ k₂) =
        (secQpow m₁ * (secDen r : ℚ) ^ k₁) * (secQpow m₂ * (secDen r : ℚ) ^ k₂) by ring,
        h₁, h₂, Int.cast_mul]
    · by_cases h10 : m₁ = 0
      · subst h10; exact dvd_mul_of_dvd_right (hd₂ (by simpa using hne)) a₁
      · exact dvd_mul_of_dvd_left (hd₁ h10) a₂

noncomputable def locToQ {d : ℤ} (hd : (d : ℚ) ≠ 0) : Localization.Away d →+* ℚ :=
  IsLocalization.Away.lift d (Ne.isUnit (show algebraMap ℤ ℚ d ≠ 0 from hd))

lemma locToQ_inj {d : ℤ} (hd : (d : ℚ) ≠ 0) : Function.Injective (locToQ hd) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s0⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) x
  dsimp only at hx ⊢
  obtain ⟨k, hsk⟩ := s0.2
  let sk : Submonoid.powers d := ⟨d ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers d) k⟩
  have hs_eq : s0 = sk := Subtype.ext hsk.symm
  subst hs_eq
  have hmul : locToQ hd (IsLocalization.mk' (Localization.Away d) a sk) *
      (d : ℚ) ^ k = (a : ℚ) := by
    have : (d : ℚ) ^ k = locToQ hd (algebraMap ℤ (Localization.Away d) (d ^ k)) := by
      simp [locToQ]
    rw [this, ← map_mul, IsLocalization.mk'_spec]
    simp [locToQ]
  rw [hx, zero_mul] at hmul
  have ha0 : a = 0 := Int.cast_eq_zero.mp hmul.symm
  simp [ha0]

lemma secRingHom_aux (r : Fin 4) (x : dualMon (fin4to8 r)) :
    ∃ z : Localization.Away (secDen r), locToQ (secDen_ne_zero r) z = secQpow x.1 := by
  obtain ⟨a, k, hk, _⟩ := secDual_in_loc r x.2
  refine ⟨IsLocalization.mk' _ a ⟨secDen r ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero k (secDen_ne_zero r))
  rw [hk]
  have : (secDen r : ℚ) ^ k = locToQ (secDen_ne_zero r) (algebraMap ℤ _ (secDen r ^ k)) := by
    simp [locToQ]
  rw [this, ← map_mul, IsLocalization.mk'_spec]
  simp [locToQ]

noncomputable def secRingHom (r : Fin 4) :
    ConeRing (fin4to8 r) →+* Localization.Away (secDen r) :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _)
    { toFun := fun x => Classical.choose (secRingHom_aux r (Multiplicative.toAdd x))
      map_one' := locToQ_inj (secDen_ne_zero r) (by
        rw [Classical.choose_spec (secRingHom_aux r 0), map_one]; exact secQpow_zero)
      map_mul' := fun x y => locToQ_inj (secDen_ne_zero r) (by
        rw [toAdd_mul, Classical.choose_spec (secRingHom_aux r _), map_mul,
          Classical.choose_spec (secRingHom_aux r _), Classical.choose_spec (secRingHom_aux r _)]
        exact secQpow_add _ _) }
    (fun _ _ => Commute.all _ _)

lemma secRingHom_toQ (r : Fin 4) (m : Lat) (hm : m ∈ dualMon (fin4to8 r)) :
    locToQ (secDen_ne_zero r) (secRingHom r (mono m hm)) = secQpow m := by
  simp only [secRingHom, mono, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  exact Classical.choose_spec (secRingHom_aux r ⟨m, hm⟩)

noncomputable def secChartMap (r : Fin 4) :
    Spec (CommRingCat.of (Localization.Away (secDen r))) ⟶ X :=
  Spec.map (CommRingCat.ofHom (secRingHom r)) ≫ iota (fin4to8 r)

noncomputable def zLocMap (r : Fin 4) :
    Spec (CommRingCat.of (Localization.Away (secDen r))) ⟶ baseZ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (secDen r))))

lemma zLocMap_open (r : Fin 4) : IsOpenImmersion (zLocMap r) :=
  IsOpenImmersion.of_isLocalization (secDen r)

lemma zLocMap_covers (z : baseZ) : ∃ r : Fin 4, z ∈ Set.range (zLocMap r).base := by
  by_contra hall
  push Not at hall
  have hmem : ∀ r : Fin 4, secDen r ∈ z.asIdeal := by
    intro r
    have hr : z ∉ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (secDen r)))) := hall r
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (secDen r)) (secDen r)] at hr
    exact Classical.not_not.mp hr
  have h1 : (1 : ℤ) ∈ z.asIdeal := by
    have hexact : (1 : ℤ) = (-13) * secDen 0 + 13 * secDen 1 + 13 * secDen 2 + (-3) * secDen 3 := by
      norm_num [secDen]
    rw [hexact]
    exact z.asIdeal.add_mem
      (z.asIdeal.add_mem
        (z.asIdeal.add_mem (z.asIdeal.mul_mem_left _ (hmem 0)) (z.asIdeal.mul_mem_left _ (hmem 1)))
        (z.asIdeal.mul_mem_left _ (hmem 2)))
      (z.asIdeal.mul_mem_left _ (hmem 3))
  exact z.isPrime.ne_top (z.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)

lemma secChartMap_compat (r₁ r₂ : Fin 4) :
    pullback.fst (zLocMap r₁) (zLocMap r₂) ≫ secChartMap r₁ =
      pullback.snd (zLocMap r₁) (zLocMap r₂) ≫ secChartMap r₂ := by
  let d : ℤ := secDen r₁ * secDen r₂
  have hd : (d : ℚ) ≠ 0 := by dsimp [d]; push_cast; exact mul_ne_zero (secDen_ne_zero r₁) (secDen_ne_zero r₂)
  let h1 : Localization.Away (secDen r₁) →+* Localization.Away d :=
    IsLocalization.Away.lift (secDen r₁)
      (isUnit_of_dvd_unit ⟨algebraMap ℤ _ (secDen r₂), map_mul _ _ _⟩
        (IsLocalization.Away.algebraMap_isUnit d))
  have hd2 : algebraMap ℤ (Localization.Away d) d =
      algebraMap ℤ (Localization.Away d) (secDen r₂) * algebraMap ℤ (Localization.Away d) (secDen r₁) := by
    rw [← map_mul, mul_comm]
  let h2 : Localization.Away (secDen r₂) →+* Localization.Away d :=
    IsLocalization.Away.lift (secDen r₂)
      (isUnit_of_dvd_unit ⟨algebraMap ℤ _ (secDen r₁), hd2⟩
        (IsLocalization.Away.algebraMap_isUnit d))
  let W := Spec (CommRingCat.of (Localization.Away d))
  let p1 : W ⟶ Spec (CommRingCat.of (Localization.Away (secDen r₁))) :=
    Spec.map (CommRingCat.ofHom h1)
  let p2 : W ⟶ Spec (CommRingCat.of (Localization.Away (secDen r₂))) :=
    Spec.map (CommRingCat.ofHom h2)
  have hp_comm : p1 ≫ zLocMap r₁ = p2 ≫ zLocMap r₂ := hom_to_baseZ_ext _ _
  -- Build overlap ring hom `InterRing r₁ r₂ →+* Localization.Away d` (noting `210 ∣ d` when `r₁ ≠ r₂`)
  by_cases hrr : r₁ = r₂
  · subst hrr
    have _ := zLocMap_open r₁
    have : pullback.fst (zLocMap r₁) (zLocMap r₁) = pullback.snd (zLocMap r₁) (zLocMap r₁) := by
      rw [← cancel_mono (zLocMap r₁)]; exact pullback.condition
    rw [this]
  · have h210 : ∀ t : Fin 3, IsUnit (secQ t) ∧
        ∃ (z zinv : Localization.Away d),
          locToQ hd z = secQ t ∧ locToQ hd zinv = (secQ t)⁻¹ := by
      intro t
      have hdvd : (210 : ℤ) ∣ d := ((by decide : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → (210 : ℤ) ∣ secDen r₁ * secDen r₂) r₁ r₂ hrr)
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨Ne.isUnit (secQ_ne t), ?_⟩
      have mkQ : ∀ (num den : ℤ) (m : ℤ), d = den * m →
          ∃ z : Localization.Away d, locToQ hd z = (num : ℚ) / (den : ℚ) := by
        intro num den m hdm
        refine ⟨IsLocalization.mk' _ (num * m) ⟨d, Submonoid.mem_powers d⟩, ?_⟩
        apply mul_right_cancel₀ hd
        have hlhs : locToQ hd (IsLocalization.mk' _ (num * m) ⟨d, Submonoid.mem_powers d⟩) * (d : ℚ) =
            (num * m : ℤ) := by
          have : (d : ℚ) = locToQ hd (algebraMap ℤ _ d) := by
            simp [locToQ]
          rw [this, ← map_mul, IsLocalization.mk'_spec]
          simp [locToQ]
        rw [hlhs, hdm]; push_cast
        have hden : (den : ℚ) ≠ 0 := fun h0 => hd (by rw [hdm]; push_cast; rw [h0, zero_mul])
        field_simp
      fin_cases t
      · obtain ⟨z, hz⟩ := mkQ 14 15 (14 * c) (by linarith)
        obtain ⟨zi, hzi⟩ := mkQ 15 14 (15 * c) (by linarith)
        exact ⟨z, zi, by simpa [secQ] using hz, by simpa [secQ] using hzi⟩
      · obtain ⟨z, hz⟩ := mkQ 6 35 (6 * c) (by linarith)
        obtain ⟨zi, hzi⟩ := mkQ 35 6 (35 * c) (by linarith)
        exact ⟨z, zi, by simpa [secQ] using hz, by simpa [secQ] using hzi⟩
      · obtain ⟨z, hz⟩ := mkQ 10 21 (10 * c) (by linarith)
        obtain ⟨zi, hzi⟩ := mkQ 21 10 (21 * c) (by linarith)
        exact ⟨z, zi, by simpa [secQ] using hz, by simpa [secQ] using hzi⟩
    have u_t : ∀ t : Fin 3, ∃ u : (Localization.Away d)ˣ, locToQ hd (u : Localization.Away d) = secQ t := by
      intro t
      obtain ⟨_, z, zi, hz, hzi⟩ := h210 t
      have hmul : z * zi = 1 := locToQ_inj hd (by
        rw [map_mul, map_one, hz, hzi, mul_inv_cancel₀ (secQ_ne t)])
      exact ⟨⟨z, zi, hmul, mul_comm z zi ▸ hmul⟩, hz⟩
    choose ut hut using u_t
    let gInter : Multiplicative (interMon (fin4to8 r₁) (fin4to8 r₂)) →* Localization.Away d :=
      { toFun := fun x =>
          let m := (Multiplicative.toAdd x).1
          ((ut 0 ^ m 0 * ut 1 ^ m 1 * ut 2 ^ m 2 : (Localization.Away d)ˣ) : Localization.Away d)
        map_one' := by change (((ut 0 ^ (0 : ℤ) * ut 1 ^ (0 : ℤ) * ut 2 ^ (0 : ℤ) : (Localization.Away d)ˣ) : Localization.Away d)) = 1; simp
        map_mul' := fun x y => by
          change ((ut 0 ^ (x.toAdd.1 0 + y.toAdd.1 0) * ut 1 ^ (x.toAdd.1 1 + y.toAdd.1 1) *
            ut 2 ^ (x.toAdd.1 2 + y.toAdd.1 2) : (Localization.Away d)ˣ) : Localization.Away d) = _
          simp only [zpow_add, Units.val_mul]
          ring }
    let ψ : InterRing (fin4to8 r₁) (fin4to8 r₂) →+* Localization.Away d :=
      AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) gInter (fun _ _ => Commute.all _ _)
    have hψ_comp : ∀ (s : Fin 4) (hs : Localization.Away (secDen s) →+* Localization.Away d)
        (hle : dualMon (fin4to8 s) ≤ interMon (fin4to8 r₁) (fin4to8 r₂)),
        (∀ x, locToQ hd (hs x) = locToQ (secDen_ne_zero s) x) →
        ψ.comp (subIncl hle) = hs.comp (secRingHom s) := by
      intro s hs hle hloc
      apply AddMonoidAlgebra.ringHom_ext'
      · exact RingHom.ext_int _ _
      · ext x
        apply locToQ_inj hd
        change locToQ hd (ψ (subIncl hle (mono x.1 x.2))) =
          locToQ hd (hs (secRingHom s (mono x.1 x.2)))
        rw [hloc, secRingHom_toQ, subIncl_mono]
        have hval : ψ (mono x.1 (hle x.2)) =
            ((ut 0 ^ x.1 0 * ut 1 ^ x.1 1 * ut 2 ^ x.1 2 : (Localization.Away d)ˣ) : Localization.Away d) := by
          simp only [ψ, gInter, mono, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul,
            MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        have hpu : ∀ (t : Fin 3) (k : ℤ),
            locToQ hd (((ut t ^ k : (Localization.Away d)ˣ) : Localization.Away d)) = secQ t ^ k :=
          fun t k => by
            cases k with
            | ofNat n => simp [hut]
            | negSucc n =>
              rw [zpow_negSucc, zpow_negSucc]
              have hpnz : secQ t ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (secQ_ne t)
              apply mul_right_cancel₀ hpnz
              rw [inv_mul_cancel₀ hpnz]
              have hpeq : secQ t ^ (n + 1) = locToQ hd ↑(ut t ^ (n + 1)) := by simp [hut]
              rw [hpeq, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        rw [hval, Units.val_mul, Units.val_mul, map_mul, map_mul, hpu, hpu, hpu]; rfl
    have hloc1 : ∀ x, locToQ hd (h1 x) = locToQ (secDen_ne_zero r₁) x := by
      have : (locToQ hd).comp h1 = locToQ (secDen_ne_zero r₁) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (secDen r₁))
        ext; simp
      exact RingHom.congr_fun this
    have hloc2 : ∀ x, locToQ hd (h2 x) = locToQ (secDen_ne_zero r₂) x := by
      have : (locToQ hd).comp h2 = locToQ (secDen_ne_zero r₂) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (secDen r₂))
        ext; simp
      exact RingHom.congr_fun this
    have hW : p1 ≫ secChartMap r₁ = p2 ≫ secChartMap r₂ := by
      simp only [p1, p2, secChartMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [← hψ_comp r₁ h1 (mkDual_anti Finset.inter_subset_left) hloc1,
          ← hψ_comp r₂ h2 (mkDual_anti Finset.inter_subset_right) hloc2]
      simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      congr 1
      exact glue_chart_comm (fin4to8 r₁) (fin4to8 r₂)
    -- Show `pullback.lift p1 p2 hp_comm : W ⟶ pullback (zLocMap r₁) (zLocMap r₂)` is epi (in fact iso)!
    have _ := zLocMap_open r₁
    have _ := zLocMap_open r₂
    let liftP : W ⟶ pullback (zLocMap r₁) (zLocMap r₂) := pullback.lift p1 p2 hp_comm
    suffices hsurj : Function.Surjective liftP.base by
      have hp1_open : IsOpenImmersion p1 := by
        have : p1 ≫ zLocMap r₁ = Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away d))) :=
          hom_to_baseZ_ext _ _
        have hcomp_open : IsOpenImmersion (p1 ≫ zLocMap r₁) := by
          rw [this]; exact IsOpenImmersion.of_isLocalization d
        exact IsOpenImmersion.of_comp p1 (zLocMap r₁)
      have hlift_open : IsOpenImmersion liftP := by
        have hfst : liftP ≫ pullback.fst (zLocMap r₁) (zLocMap r₂) = p1 := pullback.lift_fst _ _ _
        rw [← hfst] at hp1_open
        exact IsOpenImmersion.of_comp liftP (pullback.fst (zLocMap r₁) (zLocMap r₂))
      have _ : IsIso liftP := isIso_of_openImm_surj liftP hsurj
      rw [← cancel_epi liftP, ← Category.assoc, ← Category.assoc,
        pullback.lift_fst, pullback.lift_snd, hW]
    intro pt
    let hmap := pullback.fst (zLocMap r₁) (zLocMap r₂) ≫ zLocMap r₁
    let q : baseZ := hmap.base pt
    have hq1 : q ∈ PrimeSpectrum.basicOpen (secDen r₁) := by
      have : q ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (secDen r₁)))) :=
        ⟨(pullback.fst (zLocMap r₁) (zLocMap r₂)).base pt, rfl⟩
      rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away (secDen r₁))
        (secDen r₁)] at this
    have hq2 : q ∈ PrimeSpectrum.basicOpen (secDen r₂) := by
      have : q ∈ Set.range (zLocMap r₂).base := by
        refine ⟨(pullback.snd (zLocMap r₁) (zLocMap r₂)).base pt, ?_⟩
        change (pullback.snd (zLocMap r₁) (zLocMap r₂) ≫ zLocMap r₂).base pt = q
        rw [← pullback.condition]
      change q ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (secDen r₂)))) at this
      rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away (secDen r₂))
        (secDen r₂)] at this
    have hqd : q ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away d)))).base := by
      change q ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away d)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
      exact (PrimeSpectrum.basicOpen_mul (secDen r₁) (secDen r₂)).symm ▸ ⟨hq1, hq2⟩
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, hmap.isOpenEmbedding.injective ?_⟩
    change (liftP ≫ hmap).base w = q
    rw [← Category.assoc, pullback.lift_fst,
      show p1 ≫ zLocMap r₁ = Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away d))) from
        hom_to_baseZ_ext _ _]
    exact hw

noncomputable def zCover : baseZ.OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 4)
    (fun r => Spec (CommRingCat.of (Localization.Away (secDen r))))
    zLocMap (fun z => by obtain ⟨r, y, hy⟩ := zLocMap_covers z; exact ⟨r, y, hy⟩) zLocMap_open

noncomputable def secS : baseZ ⟶ X :=
  zCover.glueMorphisms secChartMap secChartMap_compat

lemma secS_comp_projF : secS ≫ projF = 𝟙 baseZ := hom_to_baseZ_ext _ _

lemma zLoc_secS (r : Fin 4) : zLocMap r ≫ secS = secChartMap r :=
  zCover.ι_glueMorphisms secChartMap secChartMap_compat r

/-- Evaluation at the torus-fixed point of `chartU r` over `secPrime r`. -/
lemma dualMon_add_eq_zero {i : Fin 8} {x y : dualMon i} (h : x + y = 0) : x = 0 := by
  have hdec := coneNorm_decomp i x.1 x.2
  have hall : ∀ c : Fin 3, dot x.1 (ray (coneRayVec i c)) = 0 := by
    intro c
    have hm := (coneRay_mem_iff i _).mpr ⟨c, rfl⟩
    have p1 := x.2 _ hm; have p2 := y.2 _ hm
    have p0 : dot (x.1 + y.1) (ray (coneRayVec i c)) = 0 := by
      rw [show x.1 + y.1 = 0 from congrArg Subtype.val h, dot_zero_left]
    rw [dot_add_left] at p0; omega
  rw [hall 0, hall 1, hall 2] at hdec
  simp only [Int.toNat_zero, zero_smul, add_zero] at hdec
  have hD : (coneDet i : ℤ) ≠ 0 := ((by decide : ∀ i : Fin 8, (coneDet i : ℤ) ≠ 0) i)
  apply Subtype.ext; funext t
  have ht := congrFun hdec t
  change (coneDet i : ℤ) * x.1 t = 0 at ht
  exact (mul_eq_zero.mp ht).resolve_left hD

noncomputable def evalFixedHom (r : Fin 4) :
    ConeRing (fin4to8 r) →+* ZMod (secPrime r).natAbs :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _)
    { toFun := fun x => if Multiplicative.toAdd x = 0 then 1 else 0
      map_one' := rfl
      map_mul' := fun x y => by
        change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then _ else _) = _
        by_cases hx : Multiplicative.toAdd x = 0
        · by_cases hy : Multiplicative.toAdd y = 0 <;> simp [hx, hy]
        · have hne : Multiplicative.toAdd x + Multiplicative.toAdd y ≠ 0 :=
            fun h0 => hx (dualMon_add_eq_zero h0)
          simp [hx, hne] }
    (fun _ _ => Commute.all _ _)

lemma evalFixedHom_apply (r : Fin 4) (g : ConeRing (fin4to8 r)) :
    evalFixedHom r g = ((g.coeff 0) : ZMod (secPrime r).natAbs) := by
  refine subRing_ind (P := fun g => evalFixedHom r g = ((g.coeff 0) : ZMod (secPrime r).natAbs)) (by simp) (fun f₁ f₂ h₁ h₂ => by
    rw [map_add, h₁, h₂, ← Int.cast_add]; rfl)
    (fun a c => ?_) g
  simp only [evalFixedHom, AddMonoidAlgebra.liftNCRingHom_single]
  by_cases ha : a = 0
  · subst ha; simp
  · simp [ha, AddMonoidAlgebra.coeff_single, Ne.symm ha]

noncomputable def fixedPoint (r : Fin 4) : PrimeSpectrum (ConeRing (fin4to8 r)) where
  asIdeal := RingHom.ker (evalFixedHom r)
  isPrime := by
    have _ : Fact (Nat.Prime (secPrime r).natAbs) :=
      ⟨((by decide : ∀ r : Fin 4, Nat.Prime (secPrime r).natAbs) r)⟩
    exact RingHom.ker_isPrime _

lemma fixedPoint_mem_basicOpen_iff (r : Fin 4) (g : ConeRing (fin4to8 r)) :
    fixedPoint r ∈ PrimeSpectrum.basicOpen g ↔ ¬ (secPrime r ∣ g.coeff 0) := by
  change evalFixedHom r g ≠ 0 ↔ _
  rw [evalFixedHom_apply, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((secPrime r).natAbs : ℤ) = secPrime r :=
    ((by decide : ∀ r : Fin 4, ((secPrime r).natAbs : ℤ) = secPrime r) r)
  rw [hcast]

lemma secS_hits_fixedPoint (r : Fin 4) :
    ∃ z : baseZ, secS.base z = (iota (fin4to8 r)).base (fixedPoint r) := by
  have hp_prime : Prime (secPrime r) := by
    rw [Int.prime_iff_natAbs_prime]; fin_cases r <;> decide
  let zp : baseZ := ⟨Ideal.span {secPrime r}, Ideal.span_singleton_prime hp_prime.ne_zero |>.mpr hp_prime⟩
  have hndvd : ¬ (secPrime r ∣ secDen r) := by fin_cases r <;> decide
  have hzp : zp ∈ Set.range (zLocMap r).base := by
    change zp ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (secDen r))))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (secDen r))
      (secDen r)]
    change secDen r ∉ Ideal.span {secPrime r}
    rwa [Ideal.mem_span_singleton]
  obtain ⟨w, hwzp⟩ := hzp
  refine ⟨(zLocMap r).base w, ?_⟩
  change (zLocMap r ≫ secS).base w = _
  rw [zLoc_secS r, secChartMap]
  change (iota (fin4to8 r)).base ((Spec.map (CommRingCat.ofHom (secRingHom r))).base w) = _
  congr 1
  have hw_p : algebraMap ℤ (Localization.Away (secDen r)) (secPrime r) ∈ w.asIdeal := by
    have : secPrime r ∈ ((zLocMap r).base w).asIdeal := by
      rw [hwzp]; exact Ideal.subset_span (Set.mem_singleton _)
    exact this
  apply PrimeSpectrum.ext; ext g
  change secRingHom r g ∈ w.asIdeal ↔ g ∈ (fixedPoint r).asIdeal
  have hmem_iff : ∀ f : ConeRing (fin4to8 r),
      secRingHom r f ∈ w.asIdeal ↔ secPrime r ∣ f.coeff 0 := by
    intro f
    have hdiff : secRingHom r (f - (f.coeff 0 : ConeRing (fin4to8 r))) ∈ w.asIdeal := by
      have hsingle_mem : ∀ (a : dualMon (fin4to8 r)) (c : ℤ), a ≠ 0 →
          secRingHom r (AddMonoidAlgebra.single a c) ∈ w.asIdeal := by
        intro a c ha0
        have hsc : AddMonoidAlgebra.single a c = (c : ConeRing (fin4to8 r)) * mono a.1 a.2 := by
          change _ = AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single a 1
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [hsc, map_mul]
        refine w.asIdeal.mul_mem_left _ ?_
        obtain ⟨b, k, hbk, hdvd⟩ := secDual_in_loc r a.2
        obtain ⟨q, rfl⟩ := hdvd (fun hv => ha0 (Subtype.ext hv))
        have hmul : secRingHom r (mono a.1 a.2) *
            algebraMap ℤ (Localization.Away (secDen r)) (secDen r) ^ k =
            algebraMap ℤ (Localization.Away (secDen r)) (secPrime r) *
            algebraMap ℤ (Localization.Away (secDen r)) q := by
          apply locToQ_inj (secDen_ne_zero r)
          rw [map_mul, map_pow, secRingHom_toQ r a.1 a.2, map_mul]
          simp only [locToQ, IsLocalization.Away.lift_eq]
          push_cast at hbk ⊢
          exact hbk
        have hmem_mul : secRingHom r (mono a.1 a.2) *
            algebraMap ℤ (Localization.Away (secDen r)) (secDen r) ^ k ∈ w.asIdeal := by
          rw [hmul]; exact w.asIdeal.mul_mem_right _ hw_p
        obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (secDen r)) (secDen r)).pow k
        have hcancel := w.asIdeal.mul_mem_right (↑(u⁻¹) : Localization.Away (secDen r)) hmem_mul
        rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at hcancel
      have hall : ∀ e : ConeRing (fin4to8 r), e.coeff 0 = 0 → secRingHom r e ∈ w.asIdeal := by
        intro e he0
        have hsum : e = e.coeff.support.sum (fun a => AddMonoidAlgebra.single a (e.coeff a)) :=
          (AddMonoidAlgebra.sum_coeff_single e).symm
        rw [hsum, map_sum]
        refine Ideal.sum_mem w.asIdeal fun a _ => ?_
        by_cases ha0 : a = 0
        · subst ha0; simp [he0]
        · exact hsingle_mem a (e.coeff a) ha0
      refine hall _ ?_
      change f.coeff 0 - (AddMonoidAlgebra.single (0 : dualMon (fin4to8 r)) (f.coeff 0)).coeff 0 = 0
      simp [AddMonoidAlgebra.coeff_single]
    have hsplit : f = (f.coeff 0 : ConeRing (fin4to8 r)) + (f - (f.coeff 0 : ConeRing (fin4to8 r))) := by abel
    conv_lhs => rw [hsplit, map_add]
    rw [Ideal.add_mem_iff_left _ hdiff, map_intCast, ← map_intCast (algebraMap ℤ (Localization.Away (secDen r)))]
    change f.coeff 0 ∈ ((zLocMap r).base w).asIdeal ↔ _
    rw [hwzp]
    change f.coeff 0 ∈ Ideal.span {secPrime r} ↔ _
    rw [Ideal.mem_span_singleton]
  rw [hmem_iff g]
  have hfp := fixedPoint_mem_basicOpen_iff r g
  change g ∉ (fixedPoint r).asIdeal ↔ ¬ (secPrime r ∣ g.coeff 0) at hfp
  tauto

/-- The generic point of `secS` lands inside the torus of `chartU 0`. -/
def genericZ : baseZ := ⟨⊥, Ideal.isPrime_bot⟩

lemma secS_generic_in_chart0 : ∃ y : chartU 0, secS.base genericZ = (iota 0).base y := by
  have hz0 : genericZ ∈ Set.range (zLocMap 0).base := by
    change genericZ ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (secDen 0))))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (secDen 0)) (secDen 0)]
    change secDen 0 ∉ (⊥ : Ideal ℤ)
    simp [secDen]
  obtain ⟨w, hw⟩ := hz0
  refine ⟨(Spec.map (CommRingCat.ofHom (secRingHom 0))).base w, ?_⟩
  rw [← hw]; change (zLocMap 0 ≫ secS).base w = _
  rw [zLoc_secS 0, secChartMap]; rfl

/-! ## Section 5: Newton-polytope UFD proof that no affine open contains `secS` -/

abbrev LaurQ := AddMonoidAlgebra ℚ Lat

noncomputable def coneToLaur (i : Fin 8) : ConeRing i →+* LaurQ :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp (Int.castRingHom ℚ))
    { toFun := fun x => AddMonoidAlgebra.single (Multiplicative.toAdd x).1 1
      map_one' := rfl
      map_mul' := fun x y => by simp [AddMonoidAlgebra.single_mul_single] }
    (fun _ _ => Commute.all _ _)

noncomputable def interToLaur (i j : Fin 8) : InterRing i j →+* LaurQ :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp (Int.castRingHom ℚ))
    { toFun := fun x => AddMonoidAlgebra.single (Multiplicative.toAdd x).1 1
      map_one' := rfl
      map_mul' := fun x y => by simp [AddMonoidAlgebra.single_mul_single] }
    (fun _ _ => Commute.all _ _)

lemma interToLaur_comp (i j : Fin 8) :
    (interToLaur i j).comp (homIJ i j) = coneToLaur i := by
  apply AddMonoidAlgebra.ringHom_ext'
  · ext; simp [interToLaur, coneToLaur]
  · ext x; simp [interToLaur, coneToLaur, homIJ, subIncl_single]

lemma interToLaur_comp_right (i j : Fin 8) :
    (interToLaur i j).comp (homIJRight i j) = coneToLaur j := by
  apply AddMonoidAlgebra.ringHom_ext'
  · ext; simp [interToLaur, coneToLaur]
  · ext x; simp [interToLaur, coneToLaur, homIJRight, subIncl_single]

lemma coneToLaur_apply (i : Fin 8) (f : ConeRing i) (m : Lat) :
    (coneToLaur i f).coeff m = if hm : m ∈ dualMon i then (f.coeff ⟨m, hm⟩ : ℚ) else 0 := by
  refine subRing_ind (P := fun f => (coneToLaur i f).coeff m = if hm : m ∈ dualMon i then (f.coeff ⟨m, hm⟩ : ℚ) else 0) (by simp) (fun f₁ f₂ h₁ h₂ => by
    rw [map_add]
    change (coneToLaur i f₁).coeff m + (coneToLaur i f₂).coeff m =
      if hm : m ∈ dualMon i then ((f₁.coeff ⟨m, hm⟩ + f₂.coeff ⟨m, hm⟩ : ℤ) : ℚ) else 0
    rw [h₁, h₂]; split_ifs <;> simp) (fun a c => ?_) f
  have hsingle : coneToLaur i (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single a.1 (c : ℚ) := by
    rw [coneToLaur, AddMonoidAlgebra.liftNCRingHom_single]
    change AddMonoidAlgebra.single 0 (c : ℚ) * AddMonoidAlgebra.single a.1 1 = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [hsingle]
  split_ifs with hm
  · by_cases heq : a.1 = m
    · have ha : a = ⟨m, hm⟩ := Subtype.ext heq
      subst ha; simp
    · have ha : a ≠ ⟨m, hm⟩ := fun h => heq (congrArg Subtype.val h)
      simp [AddMonoidAlgebra.coeff_single, heq, ha]
  · have heq : a.1 ≠ m := fun h => hm (h ▸ a.2)
    simp [AddMonoidAlgebra.coeff_single, heq]

lemma coneToLaur_inj (i : Fin 8) : Function.Injective (coneToLaur i) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext ⟨m, hm⟩
  have : (coneToLaur i f).coeff m = 0 := by rw [hf]; rfl
  simp [coneToLaur_apply, hm] at this
  exact this

lemma laur_supp_nonempty {A : LaurQ} (hA : A ≠ 0) : A.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h => hA (AddMonoidAlgebra.ext_iff.mpr h)

lemma laur_mem_supp {A : LaurQ} {m : Lat} : m ∈ A.coeff.support ↔ A.coeff m ≠ 0 :=
  Finsupp.mem_support_iff

lemma coneToLaur_supp (i : Fin 8) (f : ConeRing i) {m : Lat} (hm : m ∈ (coneToLaur i f).coeff.support) :
    m ∈ dualMon i := by
  rw [laur_mem_supp, coneToLaur_apply] at hm
  by_contra h
  simp [h] at hm

lemma coneToLaur_zero_coeff (i : Fin 8) (f : ConeRing i) :
    (coneToLaur i f).coeff 0 = (f.coeff 0 : ℚ) := by
  rw [coneToLaur_apply, dif_pos (dualMon i).zero_mem]; rfl

def latLt (a b : Lat) : Prop :=
  a 0 < b 0 ∨ (a 0 = b 0 ∧ (a 1 < b 1 ∨ (a 1 = b 1 ∧ a 2 < b 2)))

lemma lat_mul_min_mem_support {A B : LaurQ} (hA : A ≠ 0) (hB : B ≠ 0) (v : Lat) :
    (A.coeff.support.inf' (laur_supp_nonempty hA) (fun m => dot m v)) +
    (B.coeff.support.inf' (laur_supp_nonempty hB) (fun m => dot m v)) ≤
    ((A * B).coeff.support.inf' (laur_supp_nonempty (by
      -- Show `A * B ≠ 0` by picking the `latLt`-minimum of `A.coeff.support` and `B.coeff.support`!
      have pickMin : ∀ S : Finset Lat, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, x ≠ m → latLt m x := by
        intro S hS
        let m0 := S.inf' hS (fun x => x 0)
        let S0 := S.filter (fun x => x 0 = m0)
        have hS0 : S0.Nonempty := by
          obtain ⟨x, hx, hx0⟩ := S.exists_mem_eq_inf' hS (fun x => x 0)
          exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx0.symm⟩⟩
        let m1 := S0.inf' hS0 (fun x => x 1)
        let S1 := S0.filter (fun x => x 1 = m1)
        have hS1 : S1.Nonempty := by
          obtain ⟨x, hx, hx1⟩ := S0.exists_mem_eq_inf' hS0 (fun x => x 1)
          exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx1.symm⟩⟩
        obtain ⟨m, hm, hm2⟩ := S1.exists_mem_eq_inf' hS1 (fun x => x 2)
        have hmS0 := (Finset.mem_filter.mp hm).1
        have hmS := (Finset.mem_filter.mp hmS0).1
        have em0 : m 0 = m0 := (Finset.mem_filter.mp hmS0).2
        have em1 : m 1 = m1 := (Finset.mem_filter.mp hm).2
        refine ⟨m, hmS, fun x hx hne => ?_⟩
        have l0 : m 0 ≤ x 0 := em0 ▸ S.inf'_le (fun y => y 0) hx
        rcases lt_or_eq_of_le l0 with h0 | h0
        · exact Or.inl h0
        · refine Or.inr ⟨h0, ?_⟩
          have hx0 : x ∈ S0 := Finset.mem_filter.mpr ⟨hx, h0.symm.trans em0⟩
          have l1 : m 1 ≤ x 1 := em1 ▸ S0.inf'_le (fun y => y 1) hx0
          rcases lt_or_eq_of_le l1 with h1 | h1
          · exact Or.inl h1
          · refine Or.inr ⟨h1, ?_⟩
            have hx1 : x ∈ S1 := Finset.mem_filter.mpr ⟨hx0, h1.symm.trans em1⟩
            have l2 : m 2 ≤ x 2 := hm2.symm ▸ S1.inf'_le (fun y => y 2) hx1
            refine lt_of_le_of_ne l2 fun h2 => hne ?_
            funext t; fin_cases t <;> simp [h0, h1, h2]
      obtain ⟨a, ha, ha_min⟩ := pickMin A.coeff.support (laur_supp_nonempty hA)
      obtain ⟨b, hb, hb_min⟩ := pickMin B.coeff.support (laur_supp_nonempty hB)
      intro h0
      have hcoeff : (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
        rw [AddMonoidAlgebra.coeff_mul]; simp only [Finsupp.sum]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro hnb; exact absurd hb hnb
        · intro a' ha' hnea
          refine Finset.sum_eq_zero fun b' hb' => ?_
          split_ifs with heq
          · exfalso
            have la := ha_min a' ha' hnea
            by_cases hneb : b' = b
            · subst hneb; exact hnea (add_right_cancel heq)
            · have lb := hb_min b' hb' hneb
              have e0 := congrFun heq 0; have e1 := congrFun heq 1; have e2 := congrFun heq 2
              simp only [Pi.add_apply] at e0 e1 e2
              simp only [latLt] at la lb; omega
          · rfl
        · intro hna; exact absurd ha hna
      rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
      exact mul_ne_zero (laur_mem_supp.mp ha) (laur_mem_supp.mp hb) hcoeff.symm
    )) (fun m => dot m v)) ∧
    ∃ m ∈ (A * B).coeff.support,
      dot m v = A.coeff.support.inf' (laur_supp_nonempty hA) (fun m => dot m v) +
                B.coeff.support.inf' (laur_supp_nonempty hB) (fun m => dot m v) := by
  let α := A.coeff.support.inf' (laur_supp_nonempty hA) (fun m => dot m v)
  let β := B.coeff.support.inf' (laur_supp_nonempty hB) (fun m => dot m v)
  have pickMin : ∀ S : Finset Lat, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, x ≠ m → latLt m x := by
    intro S hS
    let m0 := S.inf' hS (fun x => x 0)
    let S0 := S.filter (fun x => x 0 = m0)
    have hS0 : S0.Nonempty := by
      obtain ⟨x, hx, hx0⟩ := S.exists_mem_eq_inf' hS (fun x => x 0)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx0.symm⟩⟩
    let m1 := S0.inf' hS0 (fun x => x 1)
    let S1 := S0.filter (fun x => x 1 = m1)
    have hS1 : S1.Nonempty := by
      obtain ⟨x, hx, hx1⟩ := S0.exists_mem_eq_inf' hS0 (fun x => x 1)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx1.symm⟩⟩
    obtain ⟨m, hm, hm2⟩ := S1.exists_mem_eq_inf' hS1 (fun x => x 2)
    have hmS0 := (Finset.mem_filter.mp hm).1
    have hmS := (Finset.mem_filter.mp hmS0).1
    have em0 : m 0 = m0 := (Finset.mem_filter.mp hmS0).2
    have em1 : m 1 = m1 := (Finset.mem_filter.mp hm).2
    refine ⟨m, hmS, fun x hx hne => ?_⟩
    have l0 : m 0 ≤ x 0 := em0 ▸ S.inf'_le (fun y => y 0) hx
    rcases lt_or_eq_of_le l0 with h0 | h0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, ?_⟩
      have hx0 : x ∈ S0 := Finset.mem_filter.mpr ⟨hx, h0.symm.trans em0⟩
      have l1 : m 1 ≤ x 1 := em1 ▸ S0.inf'_le (fun y => y 1) hx0
      rcases lt_or_eq_of_le l1 with h1 | h1
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ?_⟩
        have hx1 : x ∈ S1 := Finset.mem_filter.mpr ⟨hx0, h1.symm.trans em1⟩
        have l2 : m 2 ≤ x 2 := hm2.symm ▸ S1.inf'_le (fun y => y 2) hx1
        refine lt_of_le_of_ne l2 fun h2 => hne ?_
        funext t; fin_cases t <;> simp [h0, h1, h2]
  constructor
  · refine Finset.le_inf' _ _ fun m hm => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ∈ A.coeff.support, ∃ b ∈ B.coeff.support, a + b = m := by
      by_contra hno; push Not at hno
      refine laur_mem_supp.mp hm ?_
      rw [AddMonoidAlgebra.coeff_mul]; simp only [Finsupp.sum]
      exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by
        rw [if_neg (hno a ha b hb)]
    rw [dot_add_left]
    exact add_le_add (Finset.inf'_le _ ha) (Finset.inf'_le _ hb)
  · let SA := A.coeff.support.filter (fun m => dot m v = α)
    let SB := B.coeff.support.filter (fun m => dot m v = β)
    have hSA : SA.Nonempty := by
      obtain ⟨x, hx, hxv⟩ := A.coeff.support.exists_mem_eq_inf' _ (fun m => dot m v)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxv.symm⟩⟩
    have hSB : SB.Nonempty := by
      obtain ⟨x, hx, hxv⟩ := B.coeff.support.exists_mem_eq_inf' _ (fun m => dot m v)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxv.symm⟩⟩
    obtain ⟨a, ha, ha_min⟩ := pickMin SA hSA
    obtain ⟨b, hb, hb_min⟩ := pickMin SB hSB
    have haS := (Finset.mem_filter.mp ha).1
    have hbS := (Finset.mem_filter.mp hb).1
    have hav : dot a v = α := (Finset.mem_filter.mp ha).2
    have hbv : dot b v = β := (Finset.mem_filter.mp hb).2
    refine ⟨a + b, laur_mem_supp.mpr ?_, by rw [dot_add_left, hav, hbv]⟩
    have hcoeff : (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
      rw [AddMonoidAlgebra.coeff_mul]; simp only [Finsupp.sum]; rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro hnb; exact absurd hbS hnb
      · intro a' ha' hnea
        refine Finset.sum_eq_zero fun b' hb' => ?_
        split_ifs with heq
        · exfalso
          have la' : α ≤ dot a' v := Finset.inf'_le _ ha'
          have lb' : β ≤ dot b' v := Finset.inf'_le _ hb'
          have hsum : dot a' v + dot b' v = α + β := by
            rw [← dot_add_left, heq, dot_add_left, hav, hbv]
          have ea' : dot a' v = α := by omega
          have eb' : dot b' v = β := by omega
          have la := ha_min a' (Finset.mem_filter.mpr ⟨ha', ea'⟩) hnea
          by_cases hneb : b' = b
          · subst hneb; exact hnea (add_right_cancel heq)
          · have lb := hb_min b' (Finset.mem_filter.mpr ⟨hb', eb'⟩) hneb
            have e0 := congrFun heq 0; have e1 := congrFun heq 1; have e2 := congrFun heq 2
            simp only [Pi.add_apply] at e0 e1 e2
            simp only [latLt] at la lb; omega
        · rfl
      · intro hna; exact absurd haS hna
    rw [hcoeff]
    exact mul_ne_zero (laur_mem_supp.mp haS) (laur_mem_supp.mp hbS)

lemma laur_no_zero_div {A B : LaurQ} (hA : A ≠ 0) (hB : B ≠ 0) : A * B ≠ 0 := by
  obtain ⟨_, m, hm, _⟩ := lat_mul_min_mem_support hA hB 0
  exact (fun h0 => laur_mem_supp.mp hm (by rw [h0]; rfl))

instance instIsDomainLaurQ : IsDomain LaurQ := by
  have _ : NoZeroDivisors LaurQ :=
    ⟨fun {a b} hab => by
      by_contra h; push Not at h; exact laur_no_zero_div h.1 h.2 hab⟩
  exact NoZeroDivisors.to_isDomain LaurQ

instance instIsDomainConeRing (i : Fin 8) : IsDomain (ConeRing i) :=
  Function.Injective.isDomain (coneToLaur i) (coneToLaur_inj i)

/-- Shift between `MvPolynomial (Fin 3) ℚ` and `LaurQ`. -/
noncomputable def mvToLaur : MvPolynomial (Fin 3) ℚ →+* LaurQ :=
  MvPolynomial.eval₂Hom (AddMonoidAlgebra.singleZeroRingHom)
    (fun t => AddMonoidAlgebra.single (Pi.single t 1) 1)

lemma mvToLaur_monomial (e : Fin 3 →₀ ℕ) (c : ℚ) :
    mvToLaur (MvPolynomial.monomial e c) =
      AddMonoidAlgebra.single (fun t => (e t : ℤ)) c := by
  simp only [mvToLaur, MvPolynomial.eval₂Hom_monomial]
  have hprod : e.prod (fun t n => (AddMonoidAlgebra.single (Pi.single t (1 : ℤ)) (1 : ℚ)) ^ n) =
      AddMonoidAlgebra.single (fun t => (e t : ℤ)) 1 := by
    have hpow : ∀ (t : Fin 3) (n : ℕ),
        (AddMonoidAlgebra.single (Pi.single t (1 : ℤ)) (1 : ℚ)) ^ n =
        AddMonoidAlgebra.single (Pi.single t (n : ℤ) : Lat) 1 := by
      intro t n
      induction n with
      | zero =>
        have : (Pi.single t (0 : ℤ) : Lat) = 0 := Pi.single_zero t
        rw [Nat.cast_zero, this]; rfl
      | succ n ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; funext s; by_cases h : s = t <;> simp [h]
    rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_three, hpow 0, hpow 1, hpow 2,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, one_mul]
    congr 1; funext s; fin_cases s <;> simp
  rw [hprod]
  change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (fun t => (e t : ℤ)) 1 = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma mvToLaur_inj : Function.Injective mvToLaur := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext e
  have : (mvToLaur p).coeff (fun t => (e t : ℤ)) = 0 := by rw [hp]; rfl
  have sum_coeff : ∀ (S : Finset (Fin 3 →₀ ℕ)) (g : (Fin 3 →₀ ℕ) → LaurQ) (m : Lat),
      (S.sum g).coeff m = S.sum (fun x => (g x).coeff m) := by
    intro S g m
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hp_sum : mvToLaur p = p.support.sum
      (fun x => mvToLaur (MvPolynomial.monomial x (MvPolynomial.coeff x p))) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    exact map_sum mvToLaur _ p.support
  rw [hp_sum, sum_coeff] at this
  simp only [mvToLaur_monomial, AddMonoidAlgebra.coeff_single] at this
  rw [Finset.sum_eq_single e] at this
  · simpa using this
  · intro e' _ hne
    rw [Finsupp.single_eq_of_ne]; intro h
    apply hne; ext t; exact Int.ofNat.inj (congrFun h.symm t)
  · intro hne; simp [MvPolynomial.notMem_support_iff.mp hne]

lemma exists_shift_mv (f : LaurQ) :
    ∃ (N : ℕ) (p : MvPolynomial (Fin 3) ℚ),
      f * AddMonoidAlgebra.single (fun _ => (N : ℤ)) 1 = mvToLaur p := by
  let N : ℕ := f.coeff.support.sum (fun m => (-m 0).toNat + (-m 1).toNat + (-m 2).toNat)
  have hnn_aux : ∀ (m : Lat) (K : ℕ), (-m 0).toNat + (-m 1).toNat + (-m 2).toNat ≤ K →
      ∀ t : Fin 3, 0 ≤ m t + (K : ℤ) := by
    intro m K hK t
    have c0 : (-m 0).toNat ≤ K := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hK)
    have c1 : (-m 1).toNat ≤ K := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hK)
    have c2 : (-m 2).toNat ≤ K := Nat.le_trans (Nat.le_add_left _ _) hK
    have fix1 : ∀ (z : ℤ), (-z).toNat ≤ K → 0 ≤ z + (K : ℤ) := fun _ _ => by omega
    fin_cases t
    · exact fix1 (m 0) c0
    · exact fix1 (m 1) c1
    · exact fix1 (m 2) c2
  have hnn : ∀ m ∈ f.coeff.support, ∀ t : Fin 3, 0 ≤ m t + (N : ℤ) := fun m hm =>
    hnn_aux m N (Finset.single_le_sum
      (f := fun m : Lat => (-m 0).toNat + (-m 1).toNat + (-m 2).toNat)
      (fun _ _ => Nat.zero_le _) hm)
  refine ⟨N, f.coeff.support.sum (fun m =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun t => (m t + (N : ℤ)).toNat) (f.coeff m)), ?_⟩
  rw [map_sum]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mvToLaur_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1; funext t
  simp [Int.toNat_of_nonneg (hnn m hm t)]

/-- Key 5-line inequality killing all non-constant poles across the 4 unimodular cones `0, 1, 2, 3`. -/
lemma four_cone_newton_trivial (a : Fin 6 → ℤ) (μ : Fin 4 → Lat)
    (heq : ∀ r : Fin 4, ∀ i ∈ coneRays (fin4to8 r), dot (μ r) (ray i) = a i)
    (hle : ∀ r : Fin 4, ∀ j : Fin 6, dot (μ r) (ray j) ≤ a j) :
    ∀ j : Fin 6, a j = dot (μ 0) (ray j) := by
  let a' : Fin 6 → ℤ := fun j => a j - dot (μ 0) (ray j)
  let μ' : Fin 4 → Lat := fun r => μ r - μ 0
  have heq' : ∀ r : Fin 4, ∀ i ∈ coneRays (fin4to8 r), dot (μ' r) (ray i) = a' i := by
    intro r i hi; simp [μ', a', dot_sub_left, heq r i hi]
  have hle' : ∀ r : Fin 4, ∀ j : Fin 6, dot (μ' r) (ray j) ≤ a' j := by
    intro r j; simp [μ', a', dot_sub_left, hle r j]
  have z0 : a' 0 = 0 := by have := heq' 0 0 (by decide); simp [μ', dot_zero_left] at this; omega
  have z1 : a' 1 = 0 := by have := heq' 0 1 (by decide); simp [μ', dot_zero_left] at this; omega
  have z2 : a' 2 = 0 := by have := heq' 0 2 (by decide); simp [μ', dot_zero_left] at this; omega
  have p3 : 0 ≤ a' 3 := by have := hle' 0 3; simp [μ', dot_zero_left] at this; omega
  have p4 : 0 ≤ a' 4 := by have := hle' 0 4; simp [μ', dot_zero_left] at this; omega
  have p5 : 0 ≤ a' 5 := by have := hle' 0 5; simp [μ', dot_zero_left] at this; omega
  -- Cone 1 = {0, 3, 1} vs ray 5 gives `2 * a' 3 ≤ a' 5`
  have c1 : 2 * a' 3 ≤ a' 5 := by
    have e0 := heq' 1 0 (by decide); have e3 := heq' 1 3 (by decide); have e1 := heq' 1 1 (by decide)
    have l5 := hle' 1 5
    simp [dot, ray] at e0 e3 e1 l5; omega
  -- Cone 2 = {1, 4, 2} vs ray 3 gives `2 * a' 4 ≤ a' 3`
  have c2 : 2 * a' 4 ≤ a' 3 := by
    have e1 := heq' 2 1 (by decide); have e4 := heq' 2 4 (by decide); have e2 := heq' 2 2 (by decide)
    have l3 := hle' 2 3
    simp [dot, ray] at e1 e4 e2 l3; omega
  -- Cone 3 = {2, 5, 0} vs ray 4 gives `2 * a' 5 ≤ a' 4`
  have c3 : 2 * a' 5 ≤ a' 4 := by
    have e2 := heq' 3 2 (by decide); have e5 := heq' 3 5 (by decide); have e0 := heq' 3 0 (by decide)
    have l4 := hle' 3 4
    simp [dot, ray] at e2 e5 e0 l4; omega
  intro j; fin_cases j <;> dsimp [a'] at * <;> omega

/-- Reduce `F0 / G0` in `LaurQ` to coprime polynomials `P, Q ∈ MvPolynomial (Fin 3) ℚ`, and deduce `mvToLaur Q ∣ Gr`. -/
lemma coprime_mv_of_laur (F0 G0 : LaurQ) (hG0 : G0 ≠ 0) :
    ∃ P Q : MvPolynomial (Fin 3) ℚ, Q ≠ 0 ∧ IsRelPrime Q P ∧
      mvToLaur P * G0 = mvToLaur Q * F0 := by
  obtain ⟨NF, pF, hpF⟩ := exists_shift_mv F0
  obtain ⟨NG, pG, hpG⟩ := exists_shift_mv G0
  let P0 : MvPolynomial (Fin 3) ℚ :=
    pF * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => NG) 1
  let Q0 : MvPolynomial (Fin 3) ℚ :=
    pG * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => NF) 1
  let vsh : Lat := fun _ => ((NF + NG : ℕ) : ℤ)
  let sh : LaurQ := AddMonoidAlgebra.single vsh 1
  have hsh : sh ≠ 0 := by
    intro h
    have hc : (AddMonoidAlgebra.single vsh (1 : ℚ)).coeff vsh = 0 := by change sh.coeff vsh = 0; rw [h]; rfl
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
    exact one_ne_zero hc
  have hP0 : mvToLaur P0 = F0 * sh := by
    dsimp only [P0, sh, vsh]
    rw [map_mul, ← hpF, mvToLaur_monomial, mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul]
    refine congrArg (fun v : Lat => F0 * AddMonoidAlgebra.single v 1) (funext fun _ => ?_)
    change (NF : ℤ) + (NG : ℤ) = ((NF + NG : ℕ) : ℤ); omega
  have hQ0 : mvToLaur Q0 = G0 * sh := by
    dsimp only [Q0, sh, vsh]
    rw [map_mul, ← hpG, mvToLaur_monomial, mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul]
    refine congrArg (fun v : Lat => G0 * AddMonoidAlgebra.single v 1) (funext fun _ => ?_)
    change (NG : ℤ) + (NF : ℤ) = ((NF + NG : ℕ) : ℤ); omega
  have hQ0_ne : Q0 ≠ 0 := fun h => by
    rw [h, map_zero] at hQ0; exact mul_ne_zero hG0 hsh hQ0.symm
  let _ : GCDMonoid (MvPolynomial (Fin 3) ℚ) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 3) ℚ)
  let d := GCDMonoid.gcd P0 Q0
  have hd_ne : d ≠ 0 := fun h => hQ0_ne (zero_dvd_iff.mp (h ▸ GCDMonoid.gcd_dvd_right P0 Q0))
  obtain ⟨P, hP⟩ := GCDMonoid.gcd_dvd_left P0 Q0
  obtain ⟨Q, hQ⟩ := GCDMonoid.gcd_dvd_right P0 Q0
  have hQ_ne : Q ≠ 0 := fun h => hQ0_ne (by rw [hQ, h, mul_zero])
  have hcop : IsRelPrime Q P := by
    intro u huQ huP
    have h1 : u * d ∣ P0 := by rw [hP, mul_comm d P]; exact mul_dvd_mul_right huP d
    have h2 : u * d ∣ Q0 := by rw [hQ, mul_comm d Q]; exact mul_dvd_mul_right huQ d
    obtain ⟨v, hv⟩ := GCDMonoid.dvd_gcd h1 h2
    have huv : d * (u * v) = d * 1 := by rw [mul_one, show d * (u * v) = u * d * v by ring, ← hv]
    exact mk_isUnit u v (mul_left_cancel₀ hd_ne huv)
  refine ⟨P, Q, hQ_ne, hcop, ?_⟩
  apply mul_right_cancel₀ hsh
  have h1 : mvToLaur P0 * mvToLaur Q = mvToLaur Q0 * mvToLaur P := by
    have eP : mvToLaur P0 = mvToLaur d * mvToLaur P := by rw [hP, map_mul]
    have eQ : mvToLaur Q0 = mvToLaur d * mvToLaur Q := by rw [hQ, map_mul]
    rw [eP, eQ]; ring
  rw [hP0, hQ0] at h1
  calc mvToLaur P * G0 * sh = G0 * sh * mvToLaur P := by ring
    _ = F0 * sh * mvToLaur Q := h1.symm
    _ = mvToLaur Q * F0 * sh := by ring

lemma coprime_mv_dvd_denom {P Q : MvPolynomial (Fin 3) ℚ} (hcop : IsRelPrime Q P)
    {F0 G0 Fr Gr : LaurQ} (hG0 : G0 ≠ 0)
    (hPQ0 : mvToLaur P * G0 = mvToLaur Q * F0) (hcross : F0 * Gr = Fr * G0) :
    ∃ B : LaurQ, mvToLaur Q * B = Gr := by
  obtain ⟨NGr, pGr, hpGr⟩ := exists_shift_mv Gr
  obtain ⟨NFr, pFr, hpFr⟩ := exists_shift_mv Fr
  let Gr' : MvPolynomial (Fin 3) ℚ :=
    pGr * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => NFr) 1
  let Fr' : MvPolynomial (Fin 3) ℚ :=
    pFr * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => NGr) 1
  have hcr : mvToLaur P * Gr = mvToLaur Q * Fr := by
    apply mul_right_cancel₀ hG0
    calc mvToLaur P * Gr * G0 = mvToLaur P * G0 * Gr := by ring
      _ = mvToLaur Q * (F0 * Gr) := by rw [hPQ0]; ring
      _ = mvToLaur Q * (Fr * G0) := by rw [hcross]
      _ = mvToLaur Q * Fr * G0 := by ring
  have heq_mv : P * Gr' = Q * Fr' := by
    apply mvToLaur_inj
    let sG : LaurQ := AddMonoidAlgebra.single (fun _ => (NGr : ℤ)) 1
    let sF : LaurQ := AddMonoidAlgebra.single (fun _ => (NFr : ℤ)) 1
    have hGr' : mvToLaur Gr' = Gr * sG * sF := by
      simp only [Gr', sG, sF, map_mul, ← hpGr, mvToLaur_monomial]; rfl
    have hFr' : mvToLaur Fr' = Fr * sF * sG := by
      simp only [Fr', sG, sF, map_mul, ← hpFr, mvToLaur_monomial]; rfl
    rw [map_mul mvToLaur P Gr', map_mul mvToLaur Q Fr', hGr', hFr']
    calc mvToLaur P * (Gr * sG * sF) = mvToLaur P * Gr * (sG * sF) := by ring
      _ = mvToLaur Q * Fr * (sG * sF) := by rw [hcr]
      _ = mvToLaur Q * (Fr * sF * sG) := by ring
  obtain ⟨U, hU⟩ := hcop.dvd_of_dvd_mul_left ⟨Fr', heq_mv⟩
  let sInv : LaurQ := AddMonoidAlgebra.single (fun _ => -((NGr + NFr : ℕ) : ℤ)) 1
  refine ⟨mvToLaur U * sInv, ?_⟩
  have hU' : Gr * AddMonoidAlgebra.single (fun _ => (NGr : ℤ)) 1 *
      AddMonoidAlgebra.single (fun _ => (NFr : ℤ)) 1 = mvToLaur Q * mvToLaur U := by
    have h0 : mvToLaur Gr' = mvToLaur Q * mvToLaur U := by rw [hU, map_mul]
    have h1 : mvToLaur Gr' = Gr * AddMonoidAlgebra.single (fun _ => (NGr : ℤ)) 1 *
        AddMonoidAlgebra.single (fun _ => (NFr : ℤ)) 1 := by
      simp only [Gr', map_mul, ← hpGr, mvToLaur_monomial]; rfl
    exact h1.symm.trans h0
  have hunit : (AddMonoidAlgebra.single (fun _ : Fin 3 => (NGr : ℤ)) (1 : ℚ)) *
      AddMonoidAlgebra.single (fun _ => (NFr : ℤ)) 1 * sInv = 1 := by
    simp only [sInv, AddMonoidAlgebra.single_mul_single, one_mul]
    have hz : ((fun _ : Fin 3 => (NGr : ℤ)) + (fun _ => (NFr : ℤ)) +
        (fun _ => -((NGr + NFr : ℕ) : ℤ))) = 0 := by funext _; simp [Nat.cast_add]
    rw [hz]; rfl
  calc mvToLaur Q * (mvToLaur U * sInv) = mvToLaur Q * mvToLaur U * sInv := by ring
    _ = Gr * (AddMonoidAlgebra.single (fun _ => (NGr : ℤ)) 1 *
          AddMonoidAlgebra.single (fun _ => (NFr : ℤ)) 1 * sInv) := by rw [← hU']; ring
    _ = Gr := by rw [hunit, mul_one]

/-- Any rational function regular at the 4 torus-fixed points of cones `0, 1, 2, 3` is a constant in `ℚ`! -/
lemma rational_regular_at_four_cones_is_const
    (F G : Fin 4 → LaurQ)
    (hG_supp : ∀ r : Fin 4, ∀ m ∈ (G r).coeff.support, m ∈ dualMon (fin4to8 r))
    (hG_zero : ∀ r : Fin 4, (G r).coeff 0 ≠ 0)
    (hF_supp : ∀ r : Fin 4, ∀ m ∈ (F r).coeff.support, m ∈ dualMon (fin4to8 r))
    (hcross : ∀ r : Fin 4, F 0 * G r = F r * G 0) :
    ∃ q : ℚ, F 0 = AddMonoidAlgebra.single 0 q * G 0 := by
  have hG_ne : ∀ r : Fin 4, G r ≠ 0 := fun r h0 => hG_zero r (by simp [h0])
  by_cases hF0 : F 0 = 0
  · exact ⟨0, by simp [hF0]⟩
  obtain ⟨P, Q, hQ_ne, hcop, hPQ0⟩ := coprime_mv_of_laur (F 0) (G 0) (hG_ne 0)
  let A : LaurQ := mvToLaur Q
  have hA_ne : A ≠ 0 := fun h => hQ_ne (mvToLaur_inj (h.trans (map_zero _).symm))
  have hA_dvd : ∀ r : Fin 4, ∃ B : LaurQ, A * B = G r := fun r =>
    coprime_mv_dvd_denom hcop (hG_ne 0) hPQ0 (hcross r)
  -- Extract Newton vertex `μ r = -m_r` for each `r : Fin 4`!
  let hAsupp := laur_supp_nonempty hA_ne
  let a : Fin 6 → ℤ := fun j => -(A.coeff.support.inf' hAsupp (fun m => dot m (ray j)))
  have hμ : ∀ r : Fin 4, ∃ μ : Lat,
      (∀ i ∈ coneRays (fin4to8 r), dot μ (ray i) = a i) ∧
      (∀ j : Fin 6, dot μ (ray j) ≤ a j) ∧
      (-μ) ∈ A.coeff.support := by
    intro r
    obtain ⟨B, hB⟩ := hA_dvd r
    have hB_ne : B ≠ 0 := fun h0 => hG_ne r (by rw [← hB, h0, mul_zero])
    have h0mem : (0 : Lat) ∈ (A * B).coeff.support := by
      rw [hB, laur_mem_supp]; exact hG_zero r
    obtain ⟨mr, hmr, nr, hnr, hsum0⟩ : ∃ mr ∈ A.coeff.support, ∃ nr ∈ B.coeff.support, mr + nr = 0 := by
      by_contra hno; push Not at hno
      refine laur_mem_supp.mp h0mem ?_
      rw [AddMonoidAlgebra.coeff_mul]; simp only [Finsupp.sum]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
        rw [if_neg (hno x hx y hy)]
    refine ⟨-mr, fun i hi => ?_, fun j => ?_, by simpa using hmr⟩
    · obtain ⟨_, m, hm, hmv⟩ := lat_mul_min_mem_support hA_ne hB_ne (ray i)
      rw [hB] at hm
      have hm_nn : 0 ≤ dot m (ray i) := hG_supp r m hm i hi
      have hα : A.coeff.support.inf' hAsupp (fun x => dot x (ray i)) ≤ dot mr (ray i) :=
        Finset.inf'_le _ hmr
      have hβ : B.coeff.support.inf' (laur_supp_nonempty hB_ne)
          (fun x => dot x (ray i)) ≤ dot nr (ray i) := Finset.inf'_le _ hnr
      have hmn0 : dot mr (ray i) + dot nr (ray i) = 0 := by
        rw [← dot_add_left, hsum0, dot_zero_left]
      rw [dot_neg_left]; dsimp [a]; omega
    · have : A.coeff.support.inf' hAsupp (fun x => dot x (ray j)) ≤ dot mr (ray j) :=
        Finset.inf'_le _ hmr
      rw [dot_neg_left]; dsimp [a]; omega
  choose μ hμ_spec using hμ
  have ha_eq := four_cone_newton_trivial a μ (fun r => (hμ_spec r).1) (fun r => (hμ_spec r).2.1)
  -- Hence `A.coeff.support = {-μ 0}` (a single monomial)!
  let m0 := -μ 0
  have hA_single : ∀ m ∈ A.coeff.support, m = m0 := by
    intro m hm
    suffices m - m0 = 0 from sub_eq_zero.mp this
    refine eq_zero_of_all_rays fun j => ?_
    rw [dot_sub_left]
    have hinf : -a j ≤ dot m (ray j) := by
      have : A.coeff.support.inf' hAsupp (fun x => dot x (ray j)) ≤ dot m (ray j) :=
        Finset.inf'_le _ hm
      dsimp [a]; omega
    have hm0j : dot m0 (ray j) = -a j := by simp [m0, dot_neg_left, ha_eq j]
    omega
  have hc0_ne : A.coeff m0 ≠ 0 := laur_mem_supp.mp (hμ_spec 0).2.2
  have hA_eq : A = AddMonoidAlgebra.single m0 (A.coeff m0) := by
    ext m
    by_cases hm : m = m0
    · subst hm; simp
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hm]
      by_contra hne
      exact hm (hA_single m (laur_mem_supp.mpr hne))
  -- Therefore `H = (A.coeff m0)⁻¹ * X^{-m0} * mvToLaur P ∈ LaurQ` satisfies `H * G r = F r` for all `r`!
  let H : LaurQ := AddMonoidAlgebra.single (-m0) (A.coeff m0)⁻¹ * mvToLaur P
  have hH_ne : H ≠ 0 := by
    intro h0
    have hinv : AddMonoidAlgebra.single m0 (A.coeff m0) * H = mvToLaur P := by
      simp only [H, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
        mul_inv_cancel₀ hc0_ne, add_neg_cancel]
      exact one_mul _
    rw [h0, mul_zero] at hinv
    have : mvToLaur P * G 0 = 0 := by rw [← hinv, zero_mul]
    rw [hPQ0] at this
    exact hF0 ((mul_eq_zero.mp this).resolve_left hA_ne)
  have hHG : ∀ r : Fin 4, H * G r = F r := by
    intro r
    apply mul_left_cancel₀ hA_ne
    have hAH : A * H = mvToLaur P := by
      rw [hA_eq]; simp only [H, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
        mul_inv_cancel₀ hc0_ne, add_neg_cancel]
      exact one_mul _
    rw [← mul_assoc, hAH]
    apply mul_right_cancel₀ (hG_ne 0)
    calc mvToLaur P * G r * G 0 = (mvToLaur P * G 0) * G r := by ring
      _ = A * (F 0 * G r) := by rw [hPQ0]; ring
      _ = A * (F r * G 0) := by rw [hcross r]
      _ = A * F r * G 0 := by ring
  -- Now every `m ∈ H.coeff.support` has `0 ≤ dot m (ray j)` for ALL `j : Fin 6`, so `m = 0`!
  have hH_ray : ∀ j : Fin 6, ∀ m ∈ H.coeff.support, 0 ≤ dot m (ray j) := by
    have fromCone : ∀ r : Fin 4, ∀ j ∈ coneRays (fin4to8 r), ∀ m ∈ H.coeff.support, 0 ≤ dot m (ray j) := by
      intro r j hj m hm
      have hGinf : (G r).coeff.support.inf' (laur_supp_nonempty (hG_ne r))
          (fun x => dot x (ray j)) = 0 := by
        apply le_antisymm
        · have : (0 : Lat) ∈ (G r).coeff.support := laur_mem_supp.mpr (hG_zero r)
          exact (Finset.inf'_le (fun x => dot x (ray j)) this).trans (dot_zero_left _).le
        · exact Finset.le_inf' _ _ fun x hx => hG_supp r x hx j hj
      obtain ⟨_, w, hw, hwv⟩ := lat_mul_min_mem_support hH_ne (hG_ne r) (ray j)
      rw [hHG r] at hw
      have hwnn : 0 ≤ dot w (ray j) := hF_supp r w hw j hj
      have hminf : H.coeff.support.inf' (laur_supp_nonempty hH_ne)
          (fun x => dot x (ray j)) ≤ dot m (ray j) := Finset.inf'_le _ hm
      omega
    intro j
    fin_cases j
    · exact fromCone 0 0 (by decide)
    · exact fromCone 0 1 (by decide)
    · exact fromCone 0 2 (by decide)
    · exact fromCone 1 3 (by decide)
    · exact fromCone 2 4 (by decide)
    · exact fromCone 3 5 (by decide)
  have hH_const : H = AddMonoidAlgebra.single 0 (H.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hm]
      by_contra hne
      exact hm (eq_zero_of_all_rays fun j => hH_ray j m (laur_mem_supp.mpr hne))
  exact ⟨H.coeff 0, by rw [← hHG 0, ← hH_const]⟩

/-- Canonical map `ConeRing i →+* Γ(chartU i, basicOpen g)` is `IsLocalization.Away g`. -/
noncomputable def toSpecOpen {R : Type} [CommRing R] (U : (Spec (CommRingCat.of R)).Opens) :
    R →+* Γ(Spec (CommRingCat.of R), U) :=
  ((Spec (CommRingCat.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

lemma toSpecOpen_isLoc {R : Type} [CommRing R] (g : R) :
    @IsLocalization.Away R _ g Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen g) _
      (toSpecOpen (PrimeSpectrum.basicOpen g)).toAlgebra := by
  have halg : (toSpecOpen (PrimeSpectrum.basicOpen g)).toAlgebra =
      StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen g)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [halg]
  exact StructureSheaf.IsLocalization.to_basicOpen R g

lemma specMap_toSpecOpen {R S : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (U : (Spec (CommRingCat.of R)).Opens) (W : (Spec (CommRingCat.of S)).Opens)
    (hW : W ≤ (Spec.map (CommRingCat.ofHom h)) ⁻¹ᵁ U) (β : R) :
    (Spec.map (CommRingCat.ofHom h)).appLE U W hW (toSpecOpen U β) = toSpecOpen W (h β) := by
  have h1 : (Spec.map (CommRingCat.ofHom h)).appLE U W hW (toSpecOpen U β) =
      ((Spec (CommRingCat.of S)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op)
        ((Spec.map (CommRingCat.ofHom h)).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv β)) := by
    have hmap : (Spec (CommRingCat.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫
        (Spec.map (CommRingCat.ofHom h)).appLE U W hW =
        (Spec.map (CommRingCat.ofHom h)).appTop ≫
        (Spec (CommRingCat.of S)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
      rw [Scheme.Hom.appLE, Scheme.Hom.appTop,
        (Spec.map (CommRingCat.ofHom h)).naturality_assoc, ← Functor.map_comp]
      rfl
    exact ConcreteCategory.congr_hom hmap ((Scheme.ΓSpecIso (CommRingCat.of R)).inv β)
  rw [h1]
  have hnat : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec.map (CommRingCat.ofHom h)).appTop =
      CommRingCat.ofHom h ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h3 : (Spec.map (CommRingCat.ofHom h)).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv β) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv (h β) :=
    ConcreteCategory.congr_hom hnat β
  rw [h3]; rfl

noncomputable def toChartBasic (i : Fin 8) (g : ConeRing i) :
    ConeRing i →+* Γ(chartU i, PrimeSpectrum.basicOpen g) :=
  toSpecOpen (PrimeSpectrum.basicOpen g)

lemma toChartBasic_isLoc (i : Fin 8) (g : ConeRing i) :
    @IsLocalization.Away _ _ g Γ(chartU i, PrimeSpectrum.basicOpen g) _
      (toChartBasic i g).toAlgebra :=
  toSpecOpen_isLoc g

/-- Represent `s ∈ Γ(X, U)` as `f / g^n` on `(iota i)⁻¹(U) ⊇ basicOpen g`, and prove cross-multiplication in `LaurQ`. -/
lemma rep_section_on_chart (U : X.Opens) (s : Γ(X, U)) (i : Fin 8) (g : ConeRing i)
    (hgU : PrimeSpectrum.basicOpen g ≤ (iota i) ⁻¹ᵁ U) :
    ∃ (f : ConeRing i) (n : ℕ),
      toChartBasic i g f =
        toChartBasic i g (g ^ n) * (iota i).appLE U (PrimeSpectrum.basicOpen g) hgU s := by
  let _ : Algebra (ConeRing i) Γ(chartU i, PrimeSpectrum.basicOpen g) :=
    (toChartBasic i g).toAlgebra
  have _ : IsLocalization.Away g Γ(chartU i, PrimeSpectrum.basicOpen g) :=
    toChartBasic_isLoc i g
  obtain ⟨⟨f, _, n, rfl⟩, hfn⟩ :=
    IsLocalization.surj (Submonoid.powers g)
      ((iota i).appLE U (PrimeSpectrum.basicOpen g) hgU s)
  refine ⟨f, n, ?_⟩
  change algebraMap (ConeRing i) _ f = algebraMap (ConeRing i) _ (g ^ n) * _
  rw [mul_comm, hfn]

lemma rep_cross_mul (U : X.Opens) (s : Γ(X, U)) (i j : Fin 8)
    (gi : ConeRing i) (hgi : PrimeSpectrum.basicOpen gi ≤ (iota i) ⁻¹ᵁ U)
    (fi : ConeRing i) (ni : ℕ)
    (hfi : toChartBasic i gi fi =
      toChartBasic i gi (gi ^ ni) * (iota i).appLE U (PrimeSpectrum.basicOpen gi) hgi s)
    (gj : ConeRing j) (hgj : PrimeSpectrum.basicOpen gj ≤ (iota j) ⁻¹ᵁ U)
    (fj : ConeRing j) (nj : ℕ)
    (hfj : toChartBasic j gj fj =
      toChartBasic j gj (gj ^ nj) * (iota j).appLE U (PrimeSpectrum.basicOpen gj) hgj s)
    (hgi_ne : gi ≠ 0) (hgj_ne : gj ≠ 0) :
    coneToLaur i fi * coneToLaur j (gj ^ nj) =
      coneToLaur j fj * coneToLaur i (gi ^ ni) := by
  -- Pull both equations back to `basicOpen d ⊆ chartV (i, j)` where `d = homIJ i j gi * homIJRight i j gj`!
  let p₁ : chartV (i, j) ⟶ chartU i := mapF i j
  let p₂ : chartV (i, j) ⟶ chartU j := Spec.map (CommRingCat.ofHom (homIJRight i j))
  have hglue : p₁ ≫ iota i = p₂ ≫ iota j := glue_chart_comm i j
  let d : InterRing i j := homIJ i j gi * homIJRight i j gj
  let W : (chartV (i, j)).Opens := PrimeSpectrum.basicOpen d
  have hW1 : W ≤ p₁ ⁻¹ᵁ PrimeSpectrum.basicOpen gi := fun _ hz =>
    ((PrimeSpectrum.basicOpen_mul (homIJ i j gi) (homIJRight i j gj)).le hz).1
  have hW2 : W ≤ p₂ ⁻¹ᵁ PrimeSpectrum.basicOpen gj := fun _ hz =>
    ((PrimeSpectrum.basicOpen_mul (homIJ i j gi) (homIJRight i j gj)).le hz).2
  let toW : InterRing i j →+* Γ(chartV (i, j), W) := toSpecOpen W
  have pull_comm : ∀ {k : Fin 8} (α : InterRing i j) (β : ConeRing k)
      (h : ConeRing k →+* InterRing i j) (gk : ConeRing k)
      (hWk : W ≤ (Spec.map (CommRingCat.ofHom h)) ⁻¹ᵁ PrimeSpectrum.basicOpen gk),
      α = h β →
      (Spec.map (CommRingCat.ofHom h)).appLE (PrimeSpectrum.basicOpen gk) W hWk
        (toChartBasic k gk β) = toW α := by
    intro k α β h gk hWk hα
    subst hα
    exact specMap_toSpecOpen h (PrimeSpectrum.basicOpen gk) W hWk β
  let sW := (p₁ ≫ iota i).appLE U W (fun _ hz => hgi (hW1 hz)) s
  have hs1 : p₁.appLE (PrimeSpectrum.basicOpen gi) W hW1
      ((iota i).appLE U (PrimeSpectrum.basicOpen gi) hgi s) = sW := by
    have hc := Scheme.Hom.appLE_comp_appLE p₁ (iota i) U (PrimeSpectrum.basicOpen gi) W hgi hW1
    exact ConcreteCategory.congr_hom hc s
  have hs2 : p₂.appLE (PrimeSpectrum.basicOpen gj) W hW2
      ((iota j).appLE U (PrimeSpectrum.basicOpen gj) hgj s) = sW := by
    have congrApp : ∀ (q₁ q₂ : chartV (i, j) ⟶ X), q₁ = q₂ →
        ∀ (e₁ : W ≤ q₁ ⁻¹ᵁ U) (e₂ : W ≤ q₂ ⁻¹ᵁ U), q₁.appLE U W e₁ = q₂.appLE U W e₂ := by
      rintro q _ rfl _ _; rfl
    have hsw_eq : sW = (p₂ ≫ iota j).appLE U W (fun _ hz => hgj (hW2 hz)) s :=
      ConcreteCategory.congr_hom (congrApp _ _ hglue _ _) s
    rw [hsw_eq]
    have hc := Scheme.Hom.appLE_comp_appLE p₂ (iota j) U (PrimeSpectrum.basicOpen gj) W hgj hW2
    exact ConcreteCategory.congr_hom hc s
  have eq1 : toW (homIJ i j fi) = toW (homIJ i j (gi ^ ni)) * sW := by
    have h0 := congrArg (p₁.appLE (PrimeSpectrum.basicOpen gi) W hW1).hom hfi
    rw [map_mul] at h0
    change p₁.appLE _ W hW1 (toChartBasic i gi fi) =
      p₁.appLE _ W hW1 (toChartBasic i gi (gi ^ ni)) *
      p₁.appLE _ W hW1 ((iota i).appLE U _ hgi s) at h0
    rw [hs1] at h0
    dsimp only [p₁, mapF] at h0
    rwa [pull_comm _ fi (homIJ i j) gi hW1 rfl,
      pull_comm _ (gi ^ ni) (homIJ i j) gi hW1 rfl] at h0
  have eq2 : toW (homIJRight i j fj) = toW (homIJRight i j (gj ^ nj)) * sW := by
    have h0 := congrArg (p₂.appLE (PrimeSpectrum.basicOpen gj) W hW2).hom hfj
    rw [map_mul] at h0
    change p₂.appLE _ W hW2 (toChartBasic j gj fj) =
      p₂.appLE _ W hW2 (toChartBasic j gj (gj ^ nj)) *
      p₂.appLE _ W hW2 ((iota j).appLE U _ hgj s) at h0
    rwa [hs2, pull_comm _ fj (homIJRight i j) gj hW2 rfl,
      pull_comm _ (gj ^ nj) (homIJRight i j) gj hW2 rfl] at h0
  have eqW : toW (homIJ i j fi * homIJRight i j (gj ^ nj)) =
      toW (homIJRight i j fj * homIJ i j (gi ^ ni)) := by
    rw [map_mul, map_mul, eq1, eq2]; ring
  let _ : Algebra (InterRing i j) Γ(chartV (i, j), W) := toW.toAlgebra
  have _ : IsLocalization.Away d Γ(chartV (i, j), W) :=
    toSpecOpen_isLoc d
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers d) _).mp eqW
  have hLaur := congrArg (interToLaur i j) hm
  simp only [map_mul, map_pow, ← RingHom.comp_apply, interToLaur_comp, interToLaur_comp_right] at hLaur
  have hd_ne : interToLaur i j d ≠ 0 := by
    simp only [d, map_mul, ← RingHom.comp_apply, interToLaur_comp, interToLaur_comp_right]
    exact mul_ne_zero
      (fun h => hgi_ne (coneToLaur_inj i (h.trans (map_zero _).symm)))
      (fun h => hgj_ne (coneToLaur_inj j (h.trans (map_zero _).symm)))
  simpa only [map_pow] using mul_left_cancel₀ (pow_ne_zero m hd_ne) hLaur

/-- Every section `s ∈ Γ(X, U)` on an open `U` containing `secS` is constant in `ℚ`! -/
lemma global_section_on_U_is_const (U : X.Opens)
    (hsU : ∀ z : baseZ, secS.base z ∈ U) :
    ∃ (g0 : ConeRing 0) (hg0U : PrimeSpectrum.basicOpen g0 ≤ (iota 0) ⁻¹ᵁ U),
      g0.coeff 0 ≠ 0 ∧
      ∀ s : Γ(X, U), ∀ (f : ConeRing 0) (n : ℕ),
        toChartBasic 0 g0 f =
          toChartBasic 0 g0 (g0 ^ n) *
            (iota 0).appLE U (PrimeSpectrum.basicOpen g0) hg0U s →
        ∃ q : ℚ, coneToLaur 0 f = AddMonoidAlgebra.single 0 q * coneToLaur 0 (g0 ^ n) := by
  have hex_g : ∀ r : Fin 4, ∃ gr : ConeRing (fin4to8 r),
      gr.coeff 0 ≠ 0 ∧ PrimeSpectrum.basicOpen gr ≤ (iota (fin4to8 r)) ⁻¹ᵁ U := by
    intro r
    obtain ⟨z, hz⟩ := secS_hits_fixedPoint r
    have hmem : fixedPoint r ∈ (iota (fin4to8 r)) ⁻¹ᵁ U := by
      change (iota (fin4to8 r)).base (fixedPoint r) ∈ U
      rw [← hz]; exact hsU z
    obtain ⟨_, ⟨gr, rfl⟩, hfp, hle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp
        (PrimeSpectrum.isBasis_basic_opens (R := ConeRing (fin4to8 r))) hmem
    have hndvd := (fixedPoint_mem_basicOpen_iff r gr).mp hfp
    exact ⟨gr, fun h0 => hndvd (h0 ▸ dvd_zero _), hle⟩
  choose gr hgr0 hgrU using hex_g
  have hgr_ne : ∀ r : Fin 4, gr r ≠ 0 := fun r h => hgr0 r (by simp [h])
  refine ⟨gr 0, hgrU 0, hgr0 0, fun s f0 n0 hf0 => ?_⟩
  have hrep : ∀ r : Fin 4, ∃ (fr : ConeRing (fin4to8 r)) (nr : ℕ),
      toChartBasic (fin4to8 r) (gr r) fr =
        toChartBasic (fin4to8 r) (gr r) (gr r ^ nr) *
          (iota (fin4to8 r)).appLE U (PrimeSpectrum.basicOpen (gr r)) (hgrU r) s :=
    fun r => rep_section_on_chart U s (fin4to8 r) (gr r) (hgrU r)
  choose fr nr hfr using hrep
  let F : Fin 4 → LaurQ := fun r =>
    if h : r = 0 then coneToLaur 0 f0 else coneToLaur (fin4to8 r) (fr r)
  let G : Fin 4 → LaurQ := fun r =>
    if h : r = 0 then coneToLaur 0 (gr 0 ^ n0) else coneToLaur (fin4to8 r) (gr r ^ nr r)
  have hpow0 : ∀ (i : Fin 8) (g : ConeRing i) (n : ℕ), g.coeff 0 ≠ 0 → (coneToLaur i (g ^ n)).coeff 0 ≠ 0 := by
    intro i g n hg0
    induction n with
    | zero => rw [pow_zero, map_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]; simp
    | succ n ih =>
      rw [pow_succ, map_mul, AddMonoidAlgebra.coeff_mul]; simp only [Finsupp.sum]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp only [add_zero, ↓reduceIte]
          rw [coneToLaur_zero_coeff i g]
          exact mul_ne_zero ih (Int.cast_ne_zero.mpr hg0)
        · intro b _ hb; simp [hb]
        · intro h0; exact absurd (laur_mem_supp.mpr
            (by rw [coneToLaur_zero_coeff]; exact Int.cast_ne_zero.mpr hg0)) h0
      · intro a ha ha0
        refine Finset.sum_eq_zero fun b hb => ?_
        split_ifs with hab
        · exfalso
          have hma := coneToLaur_supp i (g ^ n) ha
          have hmb := coneToLaur_supp i g hb
          apply ha0
          have hdec := coneNorm_decomp i a hma
          have h0b : ∀ c : Fin 3, dot a (ray (coneRayVec i c)) = 0 := by
            intro c
            have hmem := (coneRay_mem_iff i _).mpr ⟨c, rfl⟩
            have p1 := hma _ hmem; have p2 := hmb _ hmem
            have p0 : dot a (ray (coneRayVec i c)) + dot b (ray (coneRayVec i c)) = 0 := by
              rw [← dot_add_left, hab, dot_zero_left]
            omega
          rw [h0b 0, h0b 1, h0b 2] at hdec
          simp only [Int.toNat_zero, zero_smul, add_zero] at hdec
          have hD : (coneDet i : ℤ) ≠ 0 := by fin_cases i <;> decide
          funext t
          have ht := congrFun hdec t
          simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at ht
          exact (mul_eq_zero.mp ht).resolve_left hD
        · rfl
      · intro h0; exact absurd (laur_mem_supp.mpr ih) h0
  refine rational_regular_at_four_cones_is_const F G (fun r m hm => ?_) (fun r => ?_)
    (fun r m hm => ?_) (fun r => ?_)
  · dsimp [G] at hm; split_ifs at hm with h
    · subst h; exact coneToLaur_supp 0 _ hm
    · exact coneToLaur_supp (fin4to8 r) _ hm
  · dsimp [G]; split_ifs with h
    · exact hpow0 0 (gr 0) n0 (hgr0 0)
    · exact hpow0 (fin4to8 r) (gr r) (nr r) (hgr0 r)
  · dsimp [F] at hm; split_ifs at hm with h
    · subst h; exact coneToLaur_supp 0 _ hm
    · exact coneToLaur_supp (fin4to8 r) _ hm
  · dsimp [F, G]; split_ifs with h
    · ring
    · exact rep_cross_mul U s 0 (fin4to8 r) (gr 0) (hgrU 0) f0 n0 hf0
        (gr r) (hgrU r) (fr r) (nr r) (hfr r) (hgr_ne 0) (hgr_ne r)

/-- Final theorem: no affine open `U` of `X` contains the image of `secS : Spec ℤ ⟶ X`! -/
theorem no_affine_open_contains_secS (U : X.Opens) (hU : IsAffineOpen U)
    (hsU : ∀ z : baseZ, secS.base z ∈ U) : False := by
  obtain ⟨g0, hg0U, hg0, hconst⟩ := global_section_on_U_is_const U hsU
  have hg0_ne : g0 ≠ 0 := fun h => hg0 (by simp [h])
  obtain ⟨y, hy_sec⟩ := secS_generic_in_chart0
  let U0 : X.Opens := (iota 0).opensRange
  have hyU0 : secS.base genericZ ∈ U ⊓ U0 := ⟨hsU genericZ, ⟨y, hy_sec.symm⟩⟩
  obtain ⟨b, hb_le, hy_b⟩ := hU.exists_basicOpen_le (⟨secS.base genericZ, hyU0.2⟩ : U0) hyU0.1
  have hbU0 : X.basicOpen b ≤ U0 := hb_le
  have hbU : X.basicOpen b ≤ U := X.basicOpen_le b
  -- Pull back `X.basicOpen b` to `chartU 0`: contains `y`, hence contains some `basicOpen h` with `y ∈ basicOpen h`!
  have hy_pre : y ∈ (iota 0) ⁻¹ᵁ X.basicOpen b := by
    change (iota 0).base y ∈ X.basicOpen b
    rwa [← hy_sec]
  obtain ⟨_, ⟨h, rfl⟩, hy_h, hh_le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      (PrimeSpectrum.isBasis_basic_opens (R := ConeRing 0)) hy_pre
  have hh_ne : h ≠ 0 := fun h0 => by
    subst h0; rw [PrimeSpectrum.basicOpen_zero] at hy_h; exact hy_h
  -- Restrict the non-constant coordinate `x0 = mono ![1, 0, 0] ∈ Γ(chartU 0, ⊤)` to `X.basicOpen b`!
  let x0 : ConeRing 0 := mono ![1, 0, 0] (by decide)
  let x0_top : Γ(chartU 0, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (ConeRing 0))).inv x0
  let x0_U0 : Γ(X, U0) := ((iota 0).isoOpensRange.inv.appTop ≫ U0.topIso.hom) x0_top
  let x0_b : Γ(X, X.basicOpen b) := (X.presheaf.map (homOfLE hbU0).op) x0_U0
  -- Since `hU : IsAffineOpen U`, `Γ(X, X.basicOpen b)` is `IsLocalization.Away b` over `Γ(X, U)`!
  let _ : Algebra Γ(X, U) Γ(X, X.basicOpen b) :=
    (X.presheaf.map (homOfLE hbU).op).hom.toAlgebra
  have _ : IsLocalization.Away b Γ(X, X.basicOpen b) := hU.isLocalization_basicOpen b
  obtain ⟨⟨a, _, N, rfl⟩, haN⟩ := IsLocalization.surj (Submonoid.powers b) x0_b
  -- `haN : x0_b * (b^N)|_{basicOpen b} = a|_{basicOpen b}` in `Γ(X, X.basicOpen b)`!
  -- Pull `haN` back along `iota 0` to `basicOpen (g0 * h) ⊆ chartU 0`!
  let d : ConeRing 0 := g0 * h
  have hd_ne : d ≠ 0 := mul_ne_zero hg0_ne hh_ne
  let W : (chartU 0).Opens := PrimeSpectrum.basicOpen d
  have hWg0 : W ≤ PrimeSpectrum.basicOpen g0 := fun _ hz =>
    ((PrimeSpectrum.basicOpen_mul g0 h).le hz).1
  have hWh : W ≤ PrimeSpectrum.basicOpen h := fun _ hz =>
    ((PrimeSpectrum.basicOpen_mul g0 h).le hz).2
  have hWb : W ≤ (iota 0) ⁻¹ᵁ X.basicOpen b := hWh.trans hh_le
  have hx0_W : (iota 0).appLE (X.basicOpen b) W hWb x0_b = toChartBasic 0 d x0 := by
    have htop : U0.topIso.hom ≫ (iota 0).appLE U0 ⊤ (fun z _ => ⟨z, rfl⟩) =
        (iota 0).isoOpensRange.hom.appTop := by
      have h4' : U0.ι.appLE U0 ⊤ (fun z _ => z.2) ≫ (iota 0).isoOpensRange.hom.appTop =
          (iota 0).appLE U0 ⊤ (fun z _ => ⟨z, rfl⟩) := by
        have hc := Scheme.Hom.appLE_comp_appLE (iota 0).isoOpensRange.hom U0.ι
          U0 (⊤ : U0.toScheme.Opens) (⊤ : (chartU 0).Opens) (fun z _ => z.2) (fun _ _ => trivial)
        have htop_eq : (iota 0).isoOpensRange.hom.appLE (⊤ : U0.toScheme.Opens)
            (⊤ : (chartU 0).Opens) (fun _ _ => trivial) = (iota 0).isoOpensRange.hom.appTop := by
          change (iota 0).isoOpensRange.hom.app ⊤ ≫ (chartU 0).presheaf.map _ =
            (iota 0).isoOpensRange.hom.app ⊤
          exact (congrArg ((iota 0).isoOpensRange.hom.app ⊤ ≫ ·)
            ((chartU 0).presheaf.map_id (op ⊤))).trans (Category.comp_id _)
        rw [← htop_eq, hc]
        have congrApp : ∀ (q₁ q₂ : chartU 0 ⟶ X), q₁ = q₂ →
            ∀ (e₁ : (⊤ : (chartU 0).Opens) ≤ q₁ ⁻¹ᵁ U0) (e₂ : (⊤ : (chartU 0).Opens) ≤ q₂ ⁻¹ᵁ U0),
              q₁.appLE U0 ⊤ e₁ = q₂.appLE U0 ⊤ e₂ := by
          rintro q _ rfl _ _; rfl
        exact congrApp _ _ (Scheme.Hom.isoOpensRange_hom_ι (iota 0)) _ _
      rw [← h4', ← Category.assoc]
      have h5 : U0.topIso.hom ≫ U0.ι.appLE U0 ⊤ (fun z _ => z.2) = 𝟙 _ := by
        have hmap_comp : ∀ {A B C : X.Opensᵒᵖ} (f1 : A ⟶ B) (f2 : B ⟶ C) (f3 : C ⟶ A),
            X.presheaf.map f1 ≫ X.presheaf.map f2 ≫ X.presheaf.map f3 = 𝟙 (X.presheaf.obj A) := by
          intro A B C f1 f2 f3
          rw [← X.presheaf.map_comp, ← X.presheaf.map_comp,
            show f1 ≫ f2 ≫ f3 = 𝟙 A from Subsingleton.elim _ _, X.presheaf.map_id]
        rw [Scheme.Opens.topIso_hom]
        change X.presheaf.map _ ≫ U0.ι.app U0 ≫ U0.toScheme.presheaf.map _ = 𝟙 _
        rw [Scheme.Opens.toScheme_presheaf_map, Scheme.Opens.ι_app]
        exact hmap_comp _ _ _
      rw [h5, Category.id_comp]
    have heval : (iota 0).appLE U0 ⊤ (fun z _ => ⟨z, rfl⟩) x0_U0 = x0_top := by
      change ((iota 0).isoOpensRange.inv.appTop ≫ U0.topIso.hom ≫
        (iota 0).appLE U0 ⊤ (fun z _ => ⟨z, rfl⟩)) x0_top = x0_top
      rw [htop, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]; rfl
    change _ = ((chartU 0).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op) x0_top
    rw [← heval]
    have hnat : X.presheaf.map (homOfLE hbU0).op ≫
        (iota 0).app (X.basicOpen b) ≫
        (chartU 0).presheaf.map (homOfLE hWb).op =
        (iota 0).app U0 ≫ (chartU 0).presheaf.map (homOfLE (fun z _ => ⟨z, rfl⟩)).op ≫
        (chartU 0).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
      have hmc : ∀ {A B C : (chartU 0).Opensᵒᵖ} (f1 : A ⟶ B) (f2 : B ⟶ C) (f3 : A ⟶ C),
          (chartU 0).presheaf.map f3 = (chartU 0).presheaf.map f1 ≫ (chartU 0).presheaf.map f2 := by
        intro A B C f1 f2 f3
        rw [← (chartU 0).presheaf.map_comp]; congr 1
      rw [(iota 0).naturality_assoc, ← Functor.map_comp]; exact congrArg ((iota 0).app _ ≫ ·) (hmc _ _ _)
    exact ConcreteCategory.congr_hom hnat x0_U0
  -- Represent `a` and `b` on `basicOpen g0` as `fa / g0^na` and `fb / g0^nb`!
  obtain ⟨fa, na, hfa⟩ := rep_section_on_chart U a 0 g0 hg0U
  obtain ⟨fb, nb, hfb⟩ := rep_section_on_chart U b 0 g0 hg0U
  obtain ⟨qa, hqa⟩ := hconst a fa na hfa
  obtain ⟨qb, hqb⟩ := hconst b fb nb hfb
  -- First show `qb ≠ 0` (since `y ∈ basicOpen h` and `basicOpen h ⊆ ι_0⁻¹(X.basicOpen b)`, `b` is a unit on `W`!)
  let resW : Γ(chartU 0, PrimeSpectrum.basicOpen g0) →+* Γ(chartU 0, W) :=
    ((chartU 0).presheaf.map (homOfLE hWg0).op).hom
  have resW_basic : ∀ c : ConeRing 0, resW (toChartBasic 0 g0 c) = toChartBasic 0 d c :=
    fun _ => rfl
  have res_sec : ∀ s : Γ(X, U),
      resW ((iota 0).appLE U (PrimeSpectrum.basicOpen g0) hg0U s) =
      (iota 0).appLE (X.basicOpen b) W hWb
        (X.presheaf.map (homOfLE hbU).op s) := by
    intro s
    have hnat : X.presheaf.map (homOfLE hbU).op ≫ (iota 0).app (X.basicOpen b) ≫
        (chartU 0).presheaf.map (homOfLE hWb).op =
        (iota 0).app U ≫ (chartU 0).presheaf.map (homOfLE hg0U).op ≫
        (chartU 0).presheaf.map (homOfLE hWg0).op := by
      have hmc : ∀ {A B C : (chartU 0).Opensᵒᵖ} (f1 : A ⟶ B) (f2 : B ⟶ C) (f3 : A ⟶ C),
          (chartU 0).presheaf.map f3 = (chartU 0).presheaf.map f1 ≫ (chartU 0).presheaf.map f2 := by
        intro A B C f1 f2 f3
        rw [← (chartU 0).presheaf.map_comp]; congr 1
      rw [(iota 0).naturality_assoc, ← Functor.map_comp]; exact congrArg ((iota 0).app _ ≫ ·) (hmc _ _ _)
    exact (ConcreteCategory.congr_hom hnat s).symm
  have hfb_W : toChartBasic 0 d fb =
      toChartBasic 0 d (g0 ^ nb) *
        (iota 0).appLE (X.basicOpen b) W hWb (algebraMap Γ(X, U) _ b) := by
    have := congrArg resW hfb
    rwa [map_mul, resW_basic, resW_basic, res_sec] at this
  have hfa_W : toChartBasic 0 d fa =
      toChartBasic 0 d (g0 ^ na) *
        (iota 0).appLE (X.basicOpen b) W hWb (algebraMap Γ(X, U) _ a) := by
    have := congrArg resW hfa
    rwa [map_mul, resW_basic, resW_basic, res_sec] at this
  have hfb_unit : IsUnit (toChartBasic 0 d fb) := by
    rw [hfb_W]
    refine IsUnit.mul ?_ ?_
    · have hg0_unit : IsUnit (toChartBasic 0 d g0) := by
        let _ : Algebra (ConeRing 0) Γ(chartU 0, W) := (toChartBasic 0 d).toAlgebra
        have _ : IsLocalization.Away d Γ(chartU 0, W) := toChartBasic_isLoc 0 d
        exact isUnit_of_dvd_unit ⟨algebraMap (ConeRing 0) _ h, map_mul _ g0 h⟩ (IsLocalization.Away.algebraMap_isUnit d)
      simpa only [map_pow] using hg0_unit.pow nb
    · exact (IsLocalization.Away.algebraMap_isUnit b).map
        ((iota 0).appLE (X.basicOpen b) W hWb).hom
  have hfb_ne : fb ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hfb_unit
    have hW_nontriv : Nontrivial Γ(chartU 0, W) := by
      let _ : Algebra (ConeRing 0) Γ(chartU 0, W) := (toChartBasic 0 d).toAlgebra
      have _ : IsLocalization.Away d Γ(chartU 0, W) := toChartBasic_isLoc 0 d
      refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
      have h01' : algebraMap (ConeRing 0) Γ(chartU 0, W) 0 =
          algebraMap (ConeRing 0) Γ(chartU 0, W) 1 := by
        rw [map_zero, map_one]; exact h01
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers d) _).mp h01'
      change d ^ m * 0 = d ^ m * 1 at hm
      rw [mul_zero, mul_one] at hm
      exact pow_ne_zero m hd_ne hm.symm
    exact not_isUnit_zero hfb_unit
  have hqb_ne : qb ≠ 0 := by
    intro h0
    rw [h0, AddMonoidAlgebra.single_zero, zero_mul] at hqb
    exact hfb_ne (coneToLaur_inj 0 (hqb.trans (map_zero _).symm))
  -- Combine `haN`, `hfa_W`, `hfb_W` in `Γ(chartU 0, W)`:
  -- `toChartBasic 0 d (x0 * fb ^ N * g0 ^ na) = toChartBasic 0 d (fa * (g0 ^ nb) ^ N)`!
  have haN_W := congrArg ((iota 0).appLE (X.basicOpen b) W hWb).hom haN
  change (iota 0).appLE (X.basicOpen b) W hWb (x0_b * algebraMap Γ(X, U) _ (b ^ N)) =
    (iota 0).appLE (X.basicOpen b) W hWb (algebraMap Γ(X, U) _ a) at haN_W
  rw [map_mul, map_pow, map_pow, hx0_W] at haN_W
  have hcomb : toChartBasic 0 d (x0 * fb ^ N * g0 ^ na) =
      toChartBasic 0 d (fa * (g0 ^ nb) ^ N) := by
    simp only [map_mul, map_pow, hfb_W, hfa_W, mul_pow]
    calc toChartBasic 0 d x0 *
          ((toChartBasic 0 d g0 ^ nb) ^ N *
            (iota 0).appLE (X.basicOpen b) W hWb (algebraMap Γ(X, U) _ b) ^ N) *
          toChartBasic 0 d g0 ^ na
        = toChartBasic 0 d g0 ^ na *
            (toChartBasic 0 d x0 *
              (iota 0).appLE (X.basicOpen b) W hWb (algebraMap Γ(X, U) _ b) ^ N) *
            (toChartBasic 0 d g0 ^ nb) ^ N := by ring
      _ = toChartBasic 0 d g0 ^ na *
            (iota 0).appLE (X.basicOpen b) W hWb (algebraMap Γ(X, U) _ a) *
            (toChartBasic 0 d g0 ^ nb) ^ N := by rw [haN_W]
  let _ : Algebra (ConeRing 0) Γ(chartU 0, W) := (toChartBasic 0 d).toAlgebra
  have _ : IsLocalization.Away d Γ(chartU 0, W) := toChartBasic_isLoc 0 d
  obtain ⟨⟨_, M, rfl⟩, hM⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers d) _).mp hcomb
  have hLaur := congrArg (coneToLaur 0) hM
  have hdL_ne : coneToLaur 0 d ≠ 0 :=
    fun h0 => hd_ne (coneToLaur_inj 0 (h0.trans (map_zero _).symm))
  have hcancel := mul_left_cancel₀ (pow_ne_zero M hdL_ne) (by simpa only [map_mul, map_pow] using hLaur)
  rw [hqb, hqa, mul_pow] at hcancel
  have hg0L_ne : coneToLaur 0 g0 ≠ 0 :=
    fun h0 => hg0_ne (coneToLaur_inj 0 (h0.trans (map_zero _).symm))
  have hfactor : coneToLaur 0 x0 * (AddMonoidAlgebra.single 0 qb) ^ N *
      (coneToLaur 0 (g0 ^ nb) ^ N * coneToLaur 0 (g0 ^ na)) =
      AddMonoidAlgebra.single 0 qa *
      (coneToLaur 0 (g0 ^ nb) ^ N * coneToLaur 0 (g0 ^ na)) := by
    calc coneToLaur 0 x0 * AddMonoidAlgebra.single 0 qb ^ N *
            (coneToLaur 0 (g0 ^ nb) ^ N * coneToLaur 0 (g0 ^ na))
        = coneToLaur 0 x0 * (AddMonoidAlgebra.single 0 qb ^ N * coneToLaur 0 (g0 ^ nb) ^ N) *
            coneToLaur 0 (g0 ^ na) := by ring
      _ = AddMonoidAlgebra.single 0 qa * coneToLaur 0 (g0 ^ na) *
            coneToLaur 0 (g0 ^ nb) ^ N := by simpa only [map_pow] using hcancel
      _ = AddMonoidAlgebra.single 0 qa *
            (coneToLaur 0 (g0 ^ nb) ^ N * coneToLaur 0 (g0 ^ na)) := by ring
  have hg_prod_ne : coneToLaur 0 (g0 ^ nb) ^ N * coneToLaur 0 (g0 ^ na) ≠ 0 := by
    simp only [map_pow]
    exact mul_ne_zero (pow_ne_zero N (pow_ne_zero nb hg0L_ne)) (pow_ne_zero na hg0L_ne)
  have hx0_eq := mul_right_cancel₀ hg_prod_ne hfactor
  have hqb_pow : ∀ k : ℕ, (AddMonoidAlgebra.single (0 : Lat) qb : LaurQ) ^ k =
      AddMonoidAlgebra.single 0 (qb ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, AddMonoidAlgebra.one_def]
    | succ k ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, add_zero, pow_succ]
  rw [hqb_pow N] at hx0_eq
  have hx0_single : coneToLaur 0 x0 = AddMonoidAlgebra.single ![1, 0, 0] 1 := by
    simp [x0, mono, coneToLaur]
  rw [hx0_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul] at hx0_eq
  have hcoeff := congrArg (fun z : LaurQ => z.coeff ![1, 0, 0]) hx0_eq
  have hne10 : (0 : Lat) ≠ ![1, 0, 0] := by
    intro h0; have := congrFun h0 0; simp at this
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne10.symm] at hcoeff
  exact pow_ne_zero N hqb_ne hcoeff

end Mo344932Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344932.main) := by
  rintro ⟨h1, _⟩
  obtain ⟨U, hU, hsU⟩ := h1 Mo344932Proof.X Mo344932Proof.projF
    Mo344932Proof.projF_isProper Mo344932Proof.secS Mo344932Proof.secS_comp_projF
  exact Mo344932Proof.no_affine_open_contains_secS U hU hsU
