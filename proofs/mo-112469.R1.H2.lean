import OMAReductions.R_mo_112469_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-112469.lean (author @julianibarz)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_112469), followed by this step's proof.


/- References:
Stefan Kohl, Characterization of the elements of an infinite simple group, MathOverflow (2012), https://mathoverflow.net/questions/112469 (problem source).
-/

-- Problem: Characterization of the elements of an infinite simple group
-- Upstream: formal-conjectures statements/mo-112469.lean:0 (declaration OMA.S_mo_112469.main)

namespace OMA.CTProof
open OMA.S_mo_112469

private theorem coord_sign {r m k : ℤ} (hr : 0 ≤ r) (hm : r < m) :
    0 ≤ r + k * m ↔ 0 ≤ k := by
  constructor
  · intro h
    by_contra! hn
    have h' := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show 0 ≤ m by omega)
    linarith
  · intro h
    exact add_nonneg hr (mul_nonneg h (by omega))

private theorem mem_residue {r m x : ℤ} (hr : 0 ≤ r) (hm : r < m) :
    x ∈ residueClass r m ↔ x % m = r := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr hm]
  · intro h
    exact ⟨x / m, by change r + x / m * m = x; rw [← h, Int.emod_add_ediv_mul]⟩

private theorem affine_mul {f g : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hg : IsResidueClassWiseAffine g) : IsResidueClassWiseAffine (f * g) := by
  obtain ⟨n, hn, hf⟩ := hf
  obtain ⟨m, hm, hg⟩ := hg
  refine ⟨m * n, mul_pos hm hn, fun r _ _ => ?_⟩
  obtain ⟨a,b,h⟩ := hg (r % m) (Int.emod_nonneg _ hm.ne') (Int.emod_lt_of_pos _ hm)
  let s := a * (r / m) + b
  obtain ⟨c,d,h'⟩ := hf (s % n) (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
  refine ⟨c * a, c * (s / n) + d, fun k => ?_⟩
  rw [Equiv.Perm.mul_apply]
  have he : r + k * (m * n) = r % m + (r / m + k * n) * m := by
    linear_combination -(Int.emod_add_ediv_mul r m)
  rw [he, h]
  have he' : a * (r / m + k * n) + b = s % n + (s / n + a*k) * n := by
    dsimp [s] at *
    linear_combination -(Int.emod_add_ediv_mul (a * (r / m) + b) n)
  rw [he', h']
  ring

private theorem gen_good {f : Equiv.Perm ℤ} (hf : IsClassTransposition f) :
    f⁻¹ = f ∧ IsResidueClassWiseAffine f ∧ (∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) := by
  obtain ⟨r,s,m,n,hr,hm,hs,hn,hd,h,hfix⟩ := hf
  have on : ∀ x, f (f x) = x ∧ (0 ≤ f x ↔ 0 ≤ x) := by
    intro x
    by_cases ha : x ∈ residueClass r m
    · obtain ⟨k,rfl⟩ := ha
      rw [(h k).1, (h k).2, coord_sign hs hn, coord_sign hr hm]
      simp
    · by_cases hb : x ∈ residueClass s n
      · obtain ⟨k,rfl⟩ := hb
        rw [(h k).2, (h k).1, coord_sign hs hn, coord_sign hr hm]
        simp
      · simp [hfix x ha hb]
  refine ⟨?_, ⟨m*n, mul_pos (by omega) (by omega), fun t _ _ => ?_⟩, fun x => (on x).2⟩
  · ext x
    change f.symm x = f x
    apply f.injective
    rw [f.apply_symm_apply, (on x).1]
  · have h₁ (k : ℤ) : (t+k*(m*n)) % m = t % m := by
      rw [show t + k * (m*n) = t + (k*n)*m by ring, Int.add_mul_emod_self_right]
    have h₂ (k : ℤ) : (t+k*(m*n)) % n = t % n := by
      rw [← mul_assoc, Int.add_mul_emod_self_right]
    by_cases ha : t % m = r
    · refine ⟨n*n,s+(t/m)*n,fun k => ?_⟩
      have he : t+k*(m*n) = r+(t/m+k*n)*m := by linear_combination -(Int.emod_add_ediv_mul t m) + ha
      rw [he, (h _).1]
      ring
    · by_cases hb : t % n = s
      · refine ⟨m*m,r+(t/n)*m,fun k => ?_⟩
        have he : t+k*(m*n) = s+(t/n+k*m)*n := by linear_combination -(Int.emod_add_ediv_mul t n) + hb
        rw [he, (h _).2]
        ring
      · refine ⟨m*n,t,fun k => ?_⟩
        rw [hfix _ (by simpa only [mem_residue hr hm, h₁] using ha)
          (by simpa only [mem_residue hs hn, h₂] using hb)]
        ring

theorem forward {f : Equiv.Perm ℤ} (hf : f ∈ classTranspositionGroup) :
    IsResidueClassWiseAffine f ∧ ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x := by
  suffices H : ∀ f ∈ classTranspositionGroup,
      (IsResidueClassWiseAffine f ∧ ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) ∧
      (IsResidueClassWiseAffine f⁻¹ ∧ ∀ x : ℤ, 0 ≤ f⁻¹ x ↔ 0 ≤ x) by
    exact (H f hf).1
  have hmul (f g : Equiv.Perm ℤ)
      (hf : IsResidueClassWiseAffine f ∧ ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x)
      (hg : IsResidueClassWiseAffine g ∧ ∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x) :
      IsResidueClassWiseAffine (f*g) ∧ ∀ x : ℤ, 0 ≤ (f*g) x ↔ 0 ≤ x :=
    ⟨affine_mul hf.1 hg.1, fun x => (hf.2 (g x)).trans (hg.2 x)⟩
  intro f hf
  induction hf using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨h, h'⟩ := gen_good hf
    rw [h]
    exact ⟨h',h'⟩
  | one =>
    have h : IsResidueClassWiseAffine (1 : Equiv.Perm ℤ) :=
      ⟨1,by decide,fun r _ _ => ⟨1,r,fun k => by simp [add_comm]⟩⟩
    exact ⟨⟨h,fun _ => Iff.rfl⟩, by simpa using And.intro h (show ∀ x : ℤ, 0 ≤ x ↔ 0 ≤ x by simp)⟩
  | mul f g _ _ hf hg =>
    exact ⟨hmul f g hf.1 hg.1, by rw [mul_inv_rev]; exact hmul _ _ hg.2 hf.2⟩
  | inv f _ hf =>
    exact ⟨hf.2, by rw [inv_inv]; exact hf.1⟩

private theorem affine_normal {f : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hs : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) : ∃ m : ℤ, 0 < m ∧
    ∀ r : ℤ, 0 ≤ r → r < m → ∃ a b : ℤ, 0 ≤ b ∧ b < a ∧
      ∀ k : ℤ, f (r+k*m) = b+k*a := by
  obtain ⟨m,hm,h⟩ := hf
  refine ⟨m,hm,fun r hr hmr => ?_⟩
  obtain ⟨a,b,h⟩ := h r hr hmr
  have h₀ := (hs (r+0*m)).2 (by simpa using hr)
  have h₁ : ¬ 0 ≤ f (r+(-1)*m) := mt (hs _).1 (by linarith)
  rw [h] at h₀ h₁
  simp at h₀ h₁
  exact ⟨a,b,h₀,by linarith,fun k => by rw [h]; ring⟩

structure Tile where
  r : ℤ
  m : ℤ
  nonneg : 0 ≤ r
  lt : r < m
  deriving DecidableEq

namespace Tile

def put (A : Tile) (k : ℤ) : ℤ := A.r + k * A.m

def area (A : Tile) : Set ℤ := residueClass A.r A.m

theorem pos (A : Tile) : 0 < A.m := lt_of_le_of_lt A.nonneg A.lt

theorem put_inj (A : Tile) : Function.Injective A.put := by
  intro i j h
  unfold put at h
  exact mul_right_cancel₀ A.pos.ne' (by linarith)

theorem mem_put (A : Tile) (k : ℤ) : A.put k ∈ A.area := ⟨k,rfl⟩

theorem eq_of_put {A B : Tile} (h : ∀ k, A.put k = B.put k) : A = B := by
  have h₀ := h 0
  have h₁ := h 1
  simp [put] at h₀ h₁
  cases A; cases B; simp_all

def child (A : Tile) {n : ℕ} (i : Fin n) : Tile :=
  ⟨A.put i.val, (n : ℤ)*A.m, (coord_sign A.nonneg A.lt).2 (by positivity), by
    have hi : (i.val : ℤ) + 1 ≤ n := by exact_mod_cast i.isLt
    have h := mul_le_mul_of_nonneg_right hi A.pos.le
    unfold put
    nlinarith only [h, A.lt]⟩

theorem child_put (A : Tile) {n : ℕ} (i : Fin n) (k : ℤ) :
    (A.child i).put k = A.put ((i.val : ℤ)+k*n) := by
  simp [child, put]
  ring

theorem child_sub (A : Tile) {n : ℕ} (i : Fin n) : (A.child i).area ⊆ A.area := by
  rintro x ⟨k,rfl⟩
  exact ⟨_, (A.child_put i k).symm⟩

theorem child_inj (A : Tile) (n : ℕ) : Function.Injective (A.child (n := n)) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast A.put_inj (congrArg Tile.r h)

theorem child_disj (A : Tile) {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    Disjoint (A.child i).area (A.child j).area := by
  rw [Set.disjoint_left]
  rintro x ⟨k,rfl⟩ ⟨l,hl⟩
  simp only [← show ∀ (B : Tile) (z : ℤ), B.put z = B.r + z * B.m from fun _ _ => rfl,
    child_put] at hl
  have he := A.put_inj hl
  have he' := congrArg (fun z : ℤ => z % (n : ℤ)) he
  have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  simp only [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) hi,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hj] at he'
  apply h
  apply Fin.ext
  exact_mod_cast he'.symm

theorem child_cover (A : Tile) {n : ℕ} (hn : 0 < n) {x : ℤ} (hx : x ∈ A.area) :
    ∃ i : Fin n, x ∈ (A.child i).area := by
  obtain ⟨k,rfl⟩ := hx
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h₀ := Int.emod_nonneg k hn'.ne'
  have h₁ := Int.emod_lt_of_pos k hn'
  let i : Fin n := ⟨(k % n).toNat, by omega⟩
  have hi : (i.val : ℤ) = k % n := Int.toNat_of_nonneg h₀
  refine ⟨i, k / n, ?_⟩
  change (A.child i).put _ = A.put k
  rw [child_put, hi, Int.emod_add_ediv_mul]

def children (A : Tile) (n : ℕ) : Finset Tile := Finset.univ.image (A.child (n := n))

@[simp] theorem mem_children {A B : Tile} {n : ℕ} :
    B ∈ A.children n ↔ ∃ i : Fin n, A.child i = B := by
  simp [children]

@[simp] theorem card_children (A : Tile) (n : ℕ) : (A.children n).card = n := by
  simp [children, Finset.card_image_of_injective _ (A.child_inj n)]

end Tile

def Fits (f : Equiv.Perm ℤ) (A B : Tile) : Prop := ∀ k : ℤ, f (A.put k) = B.put k

private theorem fits_child {f : Equiv.Perm ℤ} {A B : Tile} (h : Fits f A B) {n : ℕ} (i : Fin n) :
    Fits f (A.child i) (B.child i) := fun k => by rw [Tile.child_put, Tile.child_put, h]

private theorem fits_inv {f : Equiv.Perm ℤ} {A B : Tile} (h : Fits f A B) : Fits f⁻¹ B A := by
  intro k
  rw [← h k]
  exact f.symm_apply_apply _

private theorem fits_disj {f : Equiv.Perm ℤ} {A B C D : Tile}
    (h : Fits f A C) (h' : Fits f B D) (hd : Disjoint A.area B.area) :
    Disjoint C.area D.area := by
  rw [Set.disjoint_left] at hd ⊢
  rintro x ⟨i,hi⟩ ⟨j,hj⟩
  change C.put i = x at hi
  change D.put j = x at hj
  have he := f.injective ((h i).trans (hi.trans (hj.symm.trans (h' j).symm)))
  exact hd (A.mem_put i) (he ▸ B.mem_put j)

private theorem fits_tile_unique {f : Equiv.Perm ℤ} {A B C : Tile}
    (h : Fits f A B) (h' : Fits f A C) : B = C :=
  Tile.eq_of_put fun k => (h k).symm.trans (h' k)

noncomputable def swapFun (A B : Tile) (x : ℤ) : ℤ := by
  classical
  exact if x ∈ A.area then B.put ((x-A.r)/A.m)
        else if x ∈ B.area then A.put ((x-B.r)/B.m) else x

@[simp] theorem swapFun_left (A B : Tile) (k : ℤ) : swapFun A B (A.put k) = B.put k := by
  rw [swapFun, if_pos (A.mem_put k)]
  simp [Tile.put, Int.mul_ediv_cancel _ A.pos.ne']

@[simp] theorem swapFun_right {A B : Tile} (h : Disjoint A.area B.area) (k : ℤ) :
    swapFun A B (B.put k) = A.put k := by
  have h' := Set.disjoint_left.mp h.symm (B.mem_put k)
  rw [swapFun, if_neg h', if_pos (B.mem_put k)]
  simp [Tile.put, Int.mul_ediv_cancel _ B.pos.ne']

noncomputable def tileSwap {A B : Tile} (h : Disjoint A.area B.area) : Equiv.Perm ℤ :=
  (show Function.Involutive (swapFun A B) from by
    intro x
    by_cases ha : x ∈ A.area
    · obtain ⟨k,hk⟩ := ha
      change A.put k = x at hk
      rw [← hk, swapFun_left, swapFun_right h]
    · by_cases hb : x ∈ B.area
      · obtain ⟨k,hk⟩ := hb
        change B.put k = x at hk
        rw [← hk, swapFun_right h, swapFun_left]
      · have hx : swapFun A B x = x := by rw [swapFun, if_neg ha, if_neg hb]
        rw [hx,hx]).toPerm _

private theorem swap_mem {A B : Tile} (h : Disjoint A.area B.area) :
    tileSwap h ∈ classTranspositionGroup := by
  apply Subgroup.subset_closure
  exact ⟨A.r,B.r,A.m,B.m,A.nonneg,A.lt,B.nonneg,B.lt,h,
    fun k => ⟨swapFun_left _ _ _,swapFun_right h _⟩,
    fun x ha hb => by change swapFun A B x = x; simp [swapFun, Tile.area, ha, hb]⟩

private theorem swap_left {A B : Tile} (h : Disjoint A.area B.area) : Fits (tileSwap h) A B :=
  swapFun_left _ _

private theorem swap_right {A B : Tile} (h : Disjoint A.area B.area) : Fits (tileSwap h) B A :=
  swapFun_right h

private theorem swap_fix {A B C : Tile} (h : Disjoint A.area B.area)
    (ha : Disjoint C.area A.area) (hb : Disjoint C.area B.area) : Fits (tileSwap h) C C := by
  intro k
  change swapFun A B (C.put k) = _
  simp [swapFun, Set.disjoint_left.mp ha (C.mem_put k), Set.disjoint_left.mp hb (C.mem_put k)]

abbrev Tiles := Finset Tile

def Apart (P : Tiles) : Prop := ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A.area B.area

def Covers (P : Tiles) : Prop := ∀ x : ℤ, ∃ A ∈ P, x ∈ A.area

def Matches (f : Equiv.Perm ℤ) (P Q : Tiles) : Prop :=
  (∀ A ∈ P, ∃ B ∈ Q, Fits f A B) ∧ (∀ B ∈ Q, ∃ A ∈ P, Fits f A B)

def Related (P Q : Tiles) : Prop := ∃ f ∈ classTranspositionGroup, Matches f P Q

namespace Related

theorem refl (P : Tiles) : Related P P :=
  ⟨1, Subgroup.one_mem _, fun A ha => ⟨A,ha,fun _ => rfl⟩, fun A ha => ⟨A,ha,fun _ => rfl⟩⟩

theorem symm {P Q : Tiles} : Related P Q → Related Q P := by
  rintro ⟨f,hf,h,h'⟩
  refine ⟨f⁻¹, Subgroup.inv_mem _ hf, ?_, ?_⟩
  · intro A ha; obtain ⟨B,hb,hab⟩ := h' A ha; exact ⟨B,hb,fits_inv hab⟩
  · intro B hb; obtain ⟨A,ha,hab⟩ := h B hb; exact ⟨A,ha,fits_inv hab⟩

theorem trans {P Q R : Tiles} : Related P Q → Related Q R → Related P R := by
  rintro ⟨f,hf,h,h'⟩ ⟨g,hg,j,j'⟩
  have comp {A B C} (ha : Fits f A B) (hb : Fits g B C) : Fits (g*f) A C :=
    fun k => by rw [Equiv.Perm.mul_apply, ha, hb]
  refine ⟨g*f,Subgroup.mul_mem _ hg hf, ?_, ?_⟩
  · intro A ha; obtain ⟨B,hb,hab⟩ := h A ha; obtain ⟨C,hc,hbc⟩ := j B hb
    exact ⟨C,hc,comp hab hbc⟩
  · intro C hc; obtain ⟨B,hb,hbc⟩ := j' C hc; obtain ⟨A,ha,hab⟩ := h' B hb
    exact ⟨A,ha,comp hab hbc⟩

end Related

def splitTile (P : Tiles) (A : Tile) (n : ℕ) : Tiles := P.erase A ∪ A.children n

private theorem split_apart {P : Tiles} (hP : Apart P) {A : Tile} (hA : A ∈ P) (n : ℕ) :
    Apart (splitTile P A n) := by
  intro B hB C hC hne
  simp only [splitTile, Finset.mem_union, Finset.mem_erase, Tile.mem_children] at hB hC
  rcases hB with ⟨hba,hb⟩ | ⟨i,rfl⟩ <;> rcases hC with ⟨hca,hc⟩ | ⟨j,rfl⟩
  · exact hP _ hb _ hc hne
  · exact (hP _ hb _ hA hba).mono_right (A.child_sub j)
  · exact (hP _ hA _ hc hca.symm).mono_left (A.child_sub i)
  · exact A.child_disj (fun h => hne (congrArg _ h))

private theorem split_card {P : Tiles} (hP : Apart P) {A : Tile} (hA : A ∈ P) (n : ℕ) :
    (splitTile P A n).card + 1 = P.card + n := by
  have hd : Disjoint (P.erase A) (A.children n) := by
    rw [Finset.disjoint_left]
    intro B hb hc
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨i,rfl⟩ := Tile.mem_children.mp hc
    exact Set.disjoint_left.mp (hP _ hb _ hA hne) ((A.child i).mem_put 0)
      (A.child_sub i ((A.child i).mem_put 0))
  rw [splitTile, Finset.card_union_of_disjoint hd, Tile.card_children,
    add_right_comm, Finset.card_erase_add_one hA]

private theorem split_cover {P : Tiles} (hP : Covers P) {A : Tile} {n : ℕ} (hn : 0 < n) :
    Covers (splitTile P A n) := by
  intro x
  obtain ⟨B,hb,hx⟩ := hP x
  by_cases h : B = A
  · subst B
    obtain ⟨i,hi⟩ := A.child_cover hn hx
    exact ⟨_, Finset.mem_union_right _ (Tile.mem_children.mpr ⟨i,rfl⟩),hi⟩
  · exact ⟨B,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h,hb⟩),hx⟩

private theorem matches_split {f : Equiv.Perm ℤ} {P Q : Tiles} {A B : Tile} {n : ℕ}
    (h : Matches f P Q) (hab : Fits f A B) : Matches f (splitTile P A n) (splitTile Q B n) := by
  have aux (f : Equiv.Perm ℤ) (P Q : Tiles) (A B : Tile)
      (h : ∀ C ∈ P, ∃ D ∈ Q, Fits f C D) (hab : Fits f A B) :
      ∀ C ∈ splitTile P A n, ∃ D ∈ splitTile Q B n, Fits f C D := by
    intro C hc
    simp only [splitTile, Finset.mem_union, Finset.mem_erase, Tile.mem_children] at hc ⊢
    rcases hc with ⟨hca,hc⟩ | ⟨i,rfl⟩
    · obtain ⟨D,hd,hcd⟩ := h C hc
      have hdb : D ≠ B := by
        rintro rfl
        exact hca (fits_tile_unique (fits_inv hcd) (fits_inv hab))
      exact ⟨D,Or.inl ⟨hdb,hd⟩,hcd⟩
    · exact ⟨_, Or.inr ⟨i,rfl⟩,fits_child hab i⟩
  refine ⟨aux f P Q A B h.1 hab, ?_⟩
  intro D hd
  obtain ⟨C,hc,he⟩ := aux f⁻¹ Q P B A (fun D hd => by
    obtain ⟨C,hc,h'⟩ := h.2 D hd; exact ⟨C,hc,fits_inv h'⟩) (fits_inv hab) D hd
  exact ⟨C,hc,by simpa only [inv_inv] using fits_inv he⟩

private theorem swap_matches {P : Tiles} (hP : Apart P) {A B : Tile} (ha : A ∈ P) (hb : B ∈ P)
    (hne : A ≠ B) : Matches (tileSwap (hP A ha B hb hne)) P P := by
  let hd := hP A ha B hb hne
  have go (C : Tile) (hc : C ∈ P) :
      ∃ D ∈ P, Fits (tileSwap hd) C D ∧ Fits (tileSwap hd) D C := by
    by_cases hca : C = A
    · subst C; exact ⟨B,hb,swap_left hd,swap_right hd⟩
    by_cases hcb : C = B
    · subst C; exact ⟨A,ha,swap_right hd,swap_left hd⟩
    have fix := swap_fix hd (hP C hc A ha hca) (hP C hc B hb hcb)
    exact ⟨C,hc,fix,fix⟩
  exact ⟨fun C hc => by obtain ⟨D,hd,he,_⟩ := go C hc; exact ⟨D,hd,he⟩,
    fun C hc => by obtain ⟨D,hd,_,he⟩ := go C hc; exact ⟨D,hd,he⟩⟩

private theorem related_split_same {P : Tiles} (hP : Apart P) {A B : Tile} (ha : A ∈ P) (hb : B ∈ P) (n : ℕ) :
    Related (splitTile P A n) (splitTile P B n) := by
  by_cases h : A = B
  · subst B; exact Related.refl _
  exact ⟨_,swap_mem (hP _ ha _ hb h),matches_split (swap_matches hP ha hb h) (swap_left _)⟩

inductive History : Tiles → List ℕ → Tiles → Prop
  | nil (P) : History P [] P
  | cons {P Q A n l} (ha : A ∈ P) (hn : 0 < n) (tail : History (splitTile P A n) l Q) :
      History P (n :: l) Q

namespace History

theorem append {P Q R : Tiles} {l l' : List ℕ} (h : History P l Q) (h' : History Q l' R) :
    History P (l ++ l') R := by
  induction h with
  | nil => exact h'
  | cons ha hn _ ih => exact .cons ha hn (ih h')

theorem apart {P Q : Tiles} {l : List ℕ} (h : History P l Q) (hp : Apart P) : Apart Q := by
  induction h with
  | nil => exact hp
  | cons ha _ _ ih => exact ih (split_apart hp ha _)

theorem cover {P Q : Tiles} {l : List ℕ} (h : History P l Q) (hp : Covers P) : Covers Q := by
  induction h with
  | nil => exact hp
  | cons _ hn _ ih => exact ih (split_cover hp hn)

theorem card {P Q : Tiles} {l : List ℕ} (h : History P l Q) (hp : Apart P) :
    Q.card + l.length = P.card + l.sum := by
  induction h with
  | nil => simp
  | @cons _ _ _ n _ ha hn _ ih =>
    have h := split_card hp ha n
    have h' := ih (split_apart hp ha n)
    simp only [List.length_cons, List.sum_cons]
    omega

theorem transport {P Q R : Tiles} {l : List ℕ} {f : Equiv.Perm ℤ}
    (h : History P l R) (hf : Matches f P Q) : ∃ S, History Q l S ∧ Matches f R S := by
  induction h generalizing Q with
  | nil => exact ⟨Q, .nil _, hf⟩
  | cons ha hn _ ih =>
    obtain ⟨B,hb,hab⟩ := hf.1 _ ha
    obtain ⟨S,hs,hs'⟩ := ih (matches_split hf hab)
    exact ⟨S,.cons hb hn hs,hs'⟩

theorem same {P Q R : Tiles} {l : List ℕ} (h : History P l Q) (h' : History P l R)
    (hp : Apart P) : Related Q R := by
  induction h generalizing R with
  | nil => cases h'; exact Related.refl _
  | cons ha hn tail ih =>
    cases h' with
    | cons hb _ tail' =>
      obtain ⟨f,hf,he⟩ := related_split_same hp hb ha _
      obtain ⟨S,hs,hs'⟩ := tail'.transport he
      exact (ih hs (split_apart hp ha _)).trans (Related.symm ⟨f,hf,hs'⟩)

end History

private theorem not_mem_children_of_ne {P : Tiles} (hp : Apart P) {A B : Tile}
    (ha : A ∈ P) (hb : B ∈ P) (hab : B ≠ A) (n : ℕ) : B ∉ A.children n := by
  intro h
  obtain ⟨i,rfl⟩ := Tile.mem_children.mp h
  exact Set.disjoint_left.mp (hp _ hb _ ha hab) ((A.child i).mem_put 0)
    (A.child_sub i ((A.child i).mem_put 0))

private theorem split_commute {P : Tiles} (hp : Apart P) {A B : Tile}
    (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B) (n m : ℕ) :
    splitTile (splitTile P A n) B m = splitTile (splitTile P B m) A n := by
  have h₁ := not_mem_children_of_ne hp ha hb hne.symm n
  have h₂ := not_mem_children_of_ne hp hb ha hne m
  ext C
  simp only [splitTile, Finset.mem_erase, Finset.mem_union]
  by_cases hca : C = A
  · subst C; simp [hne, h₂]
  by_cases hcb : C = B
  · subst C; simp [hne.symm, h₁]
  tauto

private theorem other_tile {P : Tiles} (hp : 1 < P.card) (A : Tile) :
    ∃ B ∈ P, B ≠ A := by
  obtain ⟨C,D,hc,hd,hcd⟩ := Finset.one_lt_card_iff.mp hp
  by_cases h : C = A
  · exact ⟨D,hd,h ▸ hcd.symm⟩
  exact ⟨C,hc,h⟩

namespace History

-- To commute successive splits, move the second split to another old tile.
-- The resulting two splits are on disjoint tiles and commute literally.
theorem reorder {l l' : List ℕ} (h : l.Perm l') {P Q : Tiles}
    (hp : Apart P) (hbig : 1 < P.card) (hist : History P l Q) :
    ∃ R, History P l' R ∧ Related Q R := by
  induction h generalizing P Q with
  | nil => exact ⟨Q,hist,Related.refl _⟩
  | cons n _ ih =>
    cases hist with
    | cons ha hn tail =>
      have hcard := split_card hp ha n
      obtain ⟨R,hR,hQR⟩ := ih (split_apart hp ha n) (by omega) tail
      exact ⟨R,.cons ha hn hR,hQR⟩
  | swap m n l =>
    cases hist with
    | @cons _ _ A _ _ ha hn tail =>
      cases tail with
      | cons hb hm tail =>
        obtain ⟨B,hB,hBA⟩ := other_tile hbig A
        have hB' : B ∈ splitTile P A n := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hBA,hB⟩)
        obtain ⟨f,hf,he⟩ := related_split_same (split_apart hp ha n) hb hB' m
        obtain ⟨R,hr,hr'⟩ := tail.transport he
        rw [split_commute hp ha hB hBA.symm] at hr
        have hA' : A ∈ splitTile P B m := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hBA.symm,ha⟩)
        exact ⟨R,.cons hB hm (.cons hA' hn hr),f,hf,hr'⟩
  | trans _ _ ih ih' =>
    obtain ⟨R,hR,hQR⟩ := ih hp hbig hist
    obtain ⟨S,hS,hRS⟩ := ih' hp hbig hR
    exact ⟨S,hS,hQR.trans hRS⟩

end History

private theorem matches_comp {f g : Equiv.Perm ℤ} {P Q R : Tiles} (hf : Matches f P Q)
    (hg : Matches g Q R) : Matches (g*f) P R := by
  have comp {A B C} (ha : Fits f A B) (hb : Fits g B C) : Fits (g*f) A C :=
    fun k => by rw [Equiv.Perm.mul_apply, ha, hb]
  refine ⟨?_,?_⟩
  · intro A ha; obtain ⟨B,hb,hab⟩ := hf.1 A ha; obtain ⟨C,hc,hbc⟩ := hg.1 B hb
    exact ⟨C,hc,comp hab hbc⟩
  · intro C hc; obtain ⟨B,hb,hbc⟩ := hg.2 C hc; obtain ⟨A,ha,hab⟩ := hf.2 B hb
    exact ⟨A,ha,comp hab hbc⟩

private theorem matches_inv {f : Equiv.Perm ℤ} {P Q : Tiles} (h : Matches f P Q) : Matches f⁻¹ Q P := by
  constructor
  · intro A ha; obtain ⟨B,hb,hab⟩ := h.2 A ha; exact ⟨B,hb,fits_inv hab⟩
  · intro B hb; obtain ⟨A,ha,hab⟩ := h.1 B hb; exact ⟨A,ha,fits_inv hab⟩

private theorem realize_on {P : Tiles} (hp : Apart P) {f : Equiv.Perm ℤ} (hf : Matches f P P) :
    ∃ g ∈ classTranspositionGroup, (∀ A ∈ P, ∀ k, g (A.put k) = f (A.put k)) ∧
      (∀ x, (∀ A ∈ P, x ∉ A.area) → g x = x) := by
  induction P using Finset.induction_on generalizing f with
  | empty => exact ⟨1, Subgroup.one_mem _, by simp, fun _ _ => rfl⟩
  | @insert A P ha ih =>
    have hA : A ∈ insert A P := Finset.mem_insert_self _ _
    obtain ⟨B,hB,hAB⟩ := hf.1 A hA
    have ex : ∃ s ∈ classTranspositionGroup, Matches s (insert A P) (insert A P) ∧ Fits s B A ∧
        (∀ x, (∀ C ∈ insert A P, x ∉ C.area) → s x = x) := by
      by_cases he : A = B
      · subst B
        exact ⟨1, Subgroup.one_mem _, ⟨fun C h => ⟨C,h,fun _ => rfl⟩,
          fun C h => ⟨C,h,fun _ => rfl⟩⟩, fun _ => rfl, fun _ _ => rfl⟩
      let hd := hp A hA B hB he
      refine ⟨tileSwap hd,swap_mem hd,swap_matches hp hA hB he,swap_right hd,fun x hx => ?_⟩
      change swapFun A B x = x
      rw [swapFun, if_neg (hx _ hA), if_neg (hx _ hB)]
    obtain ⟨s,hs,hsM,hsF,hsI⟩ := ex
    have hfix : Fits (s*f) A A := fun k => by rw [Equiv.Perm.mul_apply,hAB,hsF]
    have hM := matches_comp hf hsM
    have hSub : Matches (s*f) P P := by
      constructor
      · intro C hc
        obtain ⟨D,hd,hcd⟩ := hM.1 C (Finset.mem_insert_of_mem hc)
        rcases Finset.mem_insert.mp hd with rfl | hd
        · have := fits_tile_unique (fits_inv hcd) (fits_inv hfix)
          exact False.elim (ha (this ▸ hc))
        · exact ⟨D,hd,hcd⟩
      · intro D hd
        obtain ⟨C,hc,hcd⟩ := hM.2 D (Finset.mem_insert_of_mem hd)
        rcases Finset.mem_insert.mp hc with rfl | hc
        · have := fits_tile_unique hcd hfix
          exact False.elim (ha (this ▸ hd))
        · exact ⟨C,hc,hcd⟩
    obtain ⟨g,hg,hgF,hgI⟩ := ih (fun C hc D hd hne =>
      hp C (Finset.mem_insert_of_mem hc) D (Finset.mem_insert_of_mem hd) hne) hSub
    refine ⟨s⁻¹*g,Subgroup.mul_mem _ (Subgroup.inv_mem _ hs) hg,?_,?_⟩
    · intro C hc k
      rw [Equiv.Perm.mul_apply]
      apply s.injective
      change s (s.symm _) = _
      rw [s.apply_symm_apply]
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [hgI _ (fun D hd => Set.disjoint_left.mp
            (hp C hA D (Finset.mem_insert_of_mem hd) (fun h => ha (h ▸ hd))) (C.mem_put k))]
        exact (hfix k).symm
      · exact hgF C hc k
    · intro x hx
      rw [Equiv.Perm.mul_apply, hgI _ (fun C hC => hx _ (Finset.mem_insert_of_mem hC))]
      change s.symm x = x
      apply s.injective
      rw [s.apply_symm_apply, hsI x hx]

private theorem mem_of_related {P Q : Tiles} (hp : Apart P) (hc : Covers P) {f : Equiv.Perm ℤ}
    (hf : Matches f P Q) (hr : Related P Q) : f ∈ classTranspositionGroup := by
  obtain ⟨g,hg,hgM⟩ := hr
  have hm := matches_comp hf (matches_inv hgM)
  obtain ⟨h,hh,hhF,_⟩ := realize_on hp hm
  have he : h = g⁻¹*f := by
    ext x
    obtain ⟨A,hA,k,rfl⟩ := hc x
    exact hhF A hA k
  rw [he] at hh
  simpa using Subgroup.mul_mem classTranspositionGroup hg hh

private theorem batch {S T : Tiles} (hp : Apart (S ∪ T)) (hd : Disjoint S T)
    (n : Tile → ℕ) (hn : ∀ A ∈ S, 0 < n A) :
    ∃ l, History (S ∪ T) l ((S.biUnion fun A => A.children (n A)) ∪ T) ∧
      ∀ a, (∀ A ∈ S, n A = a) → l = List.replicate S.card a := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.empty_union,Finset.biUnion_empty]
    exact ⟨[],History.nil T, fun _ _ => rfl⟩
  | @insert A S ha ih =>
    have hA : A ∈ insert A S ∪ T := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hAT : A ∉ T := fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) h
    have he : splitTile (insert A S ∪ T) A (n A) = S ∪ (A.children (n A) ∪ T) := by
      ext C
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, splitTile]
      by_cases hc : C = A
      · subst C; simp [ha,hAT]
      · simp only [hc,false_or]
        tauto
    have hd' : Disjoint S (A.children (n A) ∪ T) := by
      rw [Finset.disjoint_left]
      intro C hc hc'
      rcases Finset.mem_union.mp hc' with h | h
      · exact not_mem_children_of_ne hp hA (Finset.mem_union_left _ (Finset.mem_insert_of_mem hc))
          (fun h => ha (h ▸ hc)) _ h
      · exact Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hc) h
    have hp' := split_apart hp hA (n A)
    rw [he] at hp'
    obtain ⟨l,hl,hu⟩ := ih hp' hd' (fun C hc => hn C (Finset.mem_insert_of_mem hc))
    have hgoal : (S.biUnion fun C => C.children (n C)) ∪ (A.children (n A) ∪ T) =
        ((insert A S).biUnion fun C => C.children (n C)) ∪ T := by
      rw [Finset.biUnion_insert]
      ac_rfl
    rw [hgoal, ← he] at hl
    refine ⟨n A :: l, .cons hA (hn A (Finset.mem_insert_self _ _)) hl, ?_⟩
    intro a h
    rw [hu a (fun C hc => h C (Finset.mem_insert_of_mem hc)), h A (Finset.mem_insert_self _ _),
      Finset.card_insert_of_notMem ha, List.replicate_succ]

private theorem children_apart (A : Tile) (n : ℕ) : Apart (A.children n) := by
  intro B hb C hc hbc
  obtain ⟨i,rfl⟩ := Tile.mem_children.mp hb
  obtain ⟨j,rfl⟩ := Tile.mem_children.mp hc
  exact A.child_disj (fun h => hbc (congrArg _ h))

private theorem children_children (A : Tile) (n m : ℕ) :
    (A.children n).biUnion (fun B => B.children m) = A.children (n*m) := by
  ext B
  simp only [Finset.mem_biUnion, Tile.mem_children]
  have comb (i : Fin n) (j : Fin m) (p : Fin (n*m)) (h : p.val = i.val + j.val*n) :
      (A.child i).child j = A.child p := by
    apply Tile.eq_of_put
    intro k
    rw [Tile.child_put, Tile.child_put, Tile.child_put, h]
    push_cast
    ring_nf
  constructor
  · rintro ⟨_,⟨i,rfl⟩,j,rfl⟩
    have h : i.val + j.val*n < n*m := by
      calc
        _ < n + j.val*n := Nat.add_lt_add_right i.isLt _
        _ = (j.val+1)*n := by ring
        _ ≤ m*n := Nat.mul_le_mul_right _ j.isLt
        _ = _ := Nat.mul_comm _ _
    exact ⟨⟨_,h⟩,(comb i j _ rfl).symm⟩
  · rintro ⟨p,rfl⟩
    have hn : 0 < n := by
      by_contra! h
      have h0 : n = 0 := by omega
      exact Nat.not_lt_zero _ (p.isLt.trans_le (by simp [h0]))
    have hj : p.val / n < m := (Nat.div_lt_iff_lt_mul hn).2 (by simp [Nat.mul_comm])
    let i : Fin n := ⟨p.val % n, Nat.mod_lt _ hn⟩
    let j : Fin m := ⟨p.val / n,hj⟩
    exact ⟨A.child i,⟨i,rfl⟩,j,comb i j p (by simpa [i,j,Nat.mul_comm] using (Nat.mod_add_div p.val n).symm)⟩

private theorem uniform_batch (A : Tile) (n m : ℕ) (hm : 0 < m) :
    History (A.children n) (List.replicate n m) (A.children (n*m)) := by
  have h := batch (S := A.children n) (T := ∅) (by simpa using children_apart A n)
    (by simp) (fun _ => m) (fun _ _ => hm)
  obtain ⟨l,hl,hc⟩ := h
  rw [hc m (fun _ _ => rfl),Tile.card_children] at hl
  simpa [children_children] using hl

private theorem split_batch {P : Tiles} (hp : Apart P) {A : Tile} (ha : A ∈ P)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    History P (n :: List.replicate n m) (splitTile P A (n*m)) := by
  have hd : Disjoint (A.children n) (P.erase A) := by
    rw [Finset.disjoint_left]
    intro B h h'
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp h'
    exact not_mem_children_of_ne hp ha hb hne n h
  have h := batch (S := A.children n) (T := P.erase A)
    (by simpa [splitTile,Finset.union_comm] using split_apart hp ha n) hd (fun _ => m) (fun _ _ => hm)
  obtain ⟨l,hl,hc⟩ := h
  rw [hc m (fun _ _ => rfl),Tile.card_children,children_children,Finset.union_comm (A.children n),
    Finset.union_comm (A.children (n*m))] at hl
  exact .cons ha hn hl

-- These are two ways to produce the same uniform refinement into 2*n tiles.
def low (l : List ℕ) : List ℕ := l.flatMap fun n => n :: List.replicate n 2

def high (l : List ℕ) : List ℕ := l.flatMap fun n => [2,n,n]

private theorem pad {f : Equiv.Perm ℤ} {P Q : Tiles} (hp : Apart P) (hq : Apart Q)
    (hc : Covers P) (hf : Matches f P Q) {l : List ℕ} (hl : ∀ n ∈ l, 0 < n) :
    ∃ R S, History P (low l) R ∧ History Q (high l) S ∧ Matches f R S := by
  induction l generalizing P Q with
  | nil => exact ⟨P,Q,History.nil _,History.nil _,hf⟩
  | cons n l ih =>
    obtain ⟨A,ha,_⟩ := hc 0
    obtain ⟨B,hb,hab⟩ := hf.1 A ha
    have hn := hl n List.mem_cons_self
    have h₁ := split_batch hp ha n 2 hn (by decide)
    have h₂ := split_batch hq hb 2 n (by decide) hn
    rw [Nat.mul_comm 2 n] at h₂
    obtain ⟨R,S,hR,hS,hRS⟩ := ih (h₁.apart hp) (h₂.apart hq) (h₁.cover hc)
      (matches_split hf hab) (fun m hm => hl m (List.mem_cons_of_mem _ hm))
    exact ⟨R,S,h₁.append hR,h₂.append hS,hRS⟩

private theorem History.positive {P Q : Tiles} {l : List ℕ} (h : History P l Q) :
    ∀ n ∈ l, 0 < n := by
  induction h with
  | nil => simp
  | cons _ hn _ ih =>
    intro n h
    rcases List.mem_cons.mp h with rfl | h
    · exact hn
    · exact ih _ h

private theorem low_perm (l : List ℕ) : (low l).Perm (l ++ List.replicate l.sum 2) := by
  induction l with
  | nil => exact .nil
  | cons n l ih =>
    simp only [low, List.flatMap_cons, List.cons_append, List.sum_cons] at ih ⊢
    rw [List.replicate_add]
    apply List.Perm.cons
    change (List.replicate n 2 ++ low l).Perm _
    refine (ih.append_left (List.replicate n 2)).trans ?_
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := List.replicate n 2) (l₂ := l)).append_right (List.replicate l.sum 2))

private theorem high_perm (l : List ℕ) : (high l).Perm (l ++ l ++ List.replicate l.length 2) := by
  induction l with
  | nil => exact .nil
  | cons n l ih =>
    apply Multiset.coe_eq_coe.mp
    have he := Multiset.coe_eq_coe.mpr ih
    change (([2,n,n] ++ high l : List ℕ) : Multiset ℕ) = _
    simp only [List.length_cons, List.replicate_succ, List.cons_append, List.nil_append,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
    rw [he]
    simp only [← Multiset.coe_add]
    ac_rfl

private theorem pad_perm (l r : List ℕ) (h : l.sum + r.length = r.sum + l.length) :
    (l ++ low l ++ high r).Perm (r ++ high l ++ low r) := by
  apply Multiset.coe_eq_coe.mp
  simp only [← Multiset.coe_add, Multiset.coe_eq_coe.mpr (low_perm l), Multiset.coe_eq_coe.mpr (low_perm r),
    Multiset.coe_eq_coe.mpr (high_perm l), Multiset.coe_eq_coe.mpr (high_perm r)]
  have he (i j : ℕ) : ((List.replicate i 2 : List ℕ) : Multiset ℕ) +
      ((List.replicate j 2 : List ℕ) : Multiset ℕ) =
      ((List.replicate (i+j) 2 : List ℕ) : Multiset ℕ) := by
    rw [List.replicate_add, Multiset.coe_add]
  have hac (a b c d : Multiset ℕ) : a + (a + c) + (b+b+d) = (a+a) + (b+b) + (c+d) := by ac_rfl
  rw [hac, he, h]
  rw [← he]
  ac_rfl

private theorem matches_card {f : Equiv.Perm ℤ} {P Q : Tiles} (hf : Matches f P Q) : P.card = Q.card := by
  classical
  choose g hg hgF using hf.1
  apply Finset.card_bij g hg
  · intro A ha B hb h
    exact fits_tile_unique (fits_inv (hgF A ha)) (by rw [h]; exact fits_inv (hgF B hb))
  · intro B hb
    obtain ⟨A,ha,hab⟩ := hf.2 B hb
    exact ⟨A,ha,fits_tile_unique (hgF A ha) hab⟩

private theorem mem_of_histories {f : Equiv.Perm ℤ} {O P Q : Tiles} {l r : List ℕ}
    (ho : Apart O) (hc : Covers O) (hbig : 1 < O.card)
    (hl : History O l P) (hr : History O r Q) (hf : Matches f P Q) :
    f ∈ classTranspositionGroup := by
  have he : l.sum + r.length = r.sum + l.length := by
    have h₁ := hl.card ho
    have h₂ := hr.card ho
    have h₃ := matches_card hf
    omega
  obtain ⟨P',Q',hP',hQ',hf'⟩ := pad (hl.apart ho) (hr.apart ho) (hl.cover hc) hf hl.positive
  obtain ⟨Q'',P'',hQ'',hP'',hf''⟩ := pad (hQ'.apart (hr.apart ho)) (hP'.apart (hl.apart ho))
    (hQ'.cover (hr.cover hc)) (matches_inv hf') hr.positive
  have hL := (hl.append hP').append hP''
  have hR := (hr.append hQ').append hQ''
  obtain ⟨R,hR',he⟩ := History.reorder (pad_perm l r he) ho hbig hL
  exact mem_of_related (hL.apart ho) (hL.cover hc) (by simpa only [inv_inv] using matches_inv hf'')
    (he.trans (hR'.same hR ho))

def rootTile : Tile := ⟨0,1,by decide,by decide⟩

def uniform (n : ℕ) : Tiles := rootTile.children n

private theorem uniform_cover {n : ℕ} (hn : 0 < n) : Covers (uniform n) := by
  intro x
  have hx : x ∈ rootTile.area := ⟨x,by simp [rootTile]⟩
  obtain ⟨i,hi⟩ := rootTile.child_cover hn hx
  exact ⟨_,Tile.mem_children.mpr ⟨i,rfl⟩,hi⟩

private theorem uniform_apart (n : ℕ) : Apart (uniform n) := children_apart _ _

private theorem mem_uniform {A : Tile} {n : ℕ} : A ∈ uniform n ↔ A.m = n := by
  constructor
  · rintro h
    obtain ⟨i,rfl⟩ := Tile.mem_children.mp h
    simp [Tile.child,rootTile]
  · intro h
    let i : Fin n := ⟨A.r.toNat,by have := A.lt; have := A.nonneg; omega⟩
    refine Tile.mem_children.mpr ⟨i,Tile.eq_of_put fun k => ?_⟩
    rw [Tile.child_put]
    simp [rootTile,Tile.put,i,Int.toNat_of_nonneg A.nonneg,h]

private theorem uniform_eq {P : Tiles} (hc : Covers P) {n : ℕ} (hm : ∀ A ∈ P, A.m = n) :
    P = uniform n := by
  ext A
  rw [mem_uniform]
  refine ⟨hm A, fun he => ?_⟩
  obtain ⟨B,hb,hA⟩ := hc A.r
  have hB := (mem_residue B.nonneg B.lt).1 hA
  rw [hm B hb, ← he, Int.emod_eq_of_lt A.nonneg A.lt] at hB
  have heq : A = B := Tile.eq_of_put fun _ => by simp [Tile.put,hB,he,hm B hb]
  exact heq ▸ hb

private theorem apart_image {f : Equiv.Perm ℤ} {P Q : Tiles} (hf : Matches f P Q) (hp : Apart P) :
    Apart Q := by
  intro A ha B hb hne
  obtain ⟨C,hc,hCA⟩ := hf.2 A ha
  obtain ⟨D,hd,hDB⟩ := hf.2 B hb
  exact fits_disj hCA hDB (hp _ hc _ hd (by rintro rfl; exact hne (fits_tile_unique hCA hDB)))

private theorem cover_image {f : Equiv.Perm ℤ} {P Q : Tiles} (hf : Matches f P Q) (hp : Covers P) :
    Covers Q := by
  intro x
  obtain ⟨A,ha,k,hk⟩ := hp (f.symm x)
  obtain ⟨B,hb,hAB⟩ := hf.1 A ha
  change A.put k = f.symm x at hk
  refine ⟨B,hb,k,?_⟩
  change B.put k = x
  rw [← hAB k, hk, f.apply_symm_apply]

private theorem uniform_match {f : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hs : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) : ∃ n : ℕ, 0 < n ∧ ∃ Q, Matches f (uniform n) Q := by
  classical
  obtain ⟨m,hm,h⟩ := affine_normal hf hs
  let n := m.toNat
  have hn' : (n : ℤ) = m := Int.toNat_of_nonneg hm.le
  have hn : 0 < n := by omega
  have hh (i : Fin n) : ∃ B : Tile, Fits f (rootTile.child i) B := by
    have hi : (i.val : ℤ) < m := by rw [← hn']; exact_mod_cast i.isLt
    obtain ⟨a,b,hb,hba,hh⟩ := h (i.val : ℤ) (by positivity) hi
    refine ⟨⟨b,a,hb,hba⟩, fun k => ?_⟩
    rw [Tile.child_put]
    simpa [Tile.put, rootTile, hn'] using hh k
  choose B hB using hh
  refine ⟨n,hn,Finset.univ.image B, ?_, ?_⟩
  · intro A ha
    obtain ⟨i,rfl⟩ := Tile.mem_children.mp ha
    exact ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hB i⟩
  · intro C hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨_,Tile.mem_children.mpr ⟨i,rfl⟩,hB i⟩

private theorem uniform_refine {P : Tiles} (hp : Apart P) (hc : Covers P) :
    ∃ k : ℕ, 0 < k ∧ ∃ l, History P l (uniform (2*k)) := by
  let d (A : Tile) := A.m.toNat
  have hd (A : Tile) : (d A : ℤ) = A.m := Int.toNat_of_nonneg A.pos.le
  have hdpos (A : Tile) : 0 < d A := by have := A.pos; have := hd A; omega
  let k := P.prod d
  have hk : 0 < k := Finset.prod_pos fun A _ => hdpos A
  let N := 2*k
  let n (A : Tile) := N / d A
  have hn (A : Tile) (hA : A ∈ P) : n A * d A = N :=
    Nat.div_mul_cancel (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d hA) 2)
  have hnp (A : Tile) (hA : A ∈ P) : 0 < n A := by
    by_contra! h
    have h0 : n A = 0 := by omega
    have h := hn A hA
    rw [h0,zero_mul] at h
    dsimp [N] at h
    omega
  obtain ⟨l,hl,_⟩ := batch (S := P) (T := ∅) (by simpa using hp) (by simp) n hnp
  rw [Finset.union_empty, Finset.union_empty] at hl
  have hEq := uniform_eq (hl.cover hc) (n := N) (fun B hb => by
    obtain ⟨A,ha,hB⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨i,rfl⟩ := Tile.mem_children.mp hB
    change (n A : ℤ) * A.m = N
    rw [← hd A, ← Nat.cast_mul, hn A ha])
  rw [hEq] at hl
  exact ⟨k,hk,l,hl⟩

private theorem backward {f : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hs : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) : f ∈ classTranspositionGroup := by
  obtain ⟨n,hn,Q,h⟩ := uniform_match hf hs
  have hn₂ : History (uniform n) (List.replicate n 2) (uniform (n*2)) :=
    uniform_batch rootTile n 2 (by decide)
  obtain ⟨Q',hQ',h'⟩ := hn₂.transport h
  rw [Nat.mul_comm n 2] at h'
  obtain ⟨k,hk,l,hQ⟩ := uniform_refine (apart_image h' (uniform_apart _))
    (cover_image h' (uniform_cover (by omega)))
  obtain ⟨P,hP,hf'⟩ := hQ.transport (matches_inv h')
  have h₁ : History (uniform 2) (List.replicate 2 n) (uniform (2*n)) := uniform_batch _ _ _ hn
  have h₂ : History (uniform 2) (List.replicate 2 k) (uniform (2*k)) := uniform_batch _ _ _ hk
  exact mem_of_histories (uniform_apart 2) (uniform_cover (by decide))
    (by simp [uniform]) (h₁.append hP) h₂
    (by simpa only [inv_inv] using matches_inv hf')

end OMA.CTProof

open OMA.S_mo_112469

theorem OMA.rootSolution_mo_112469 : type_of% @OMA.S_mo_112469.main := by
  intro f
  exact ⟨OMA.CTProof.forward, fun h => OMA.CTProof.backward h.1 h.2⟩

-- Step proof (proverF2s for @YevhenDiachenko0): the map i + k*m ↦ b i + k*(a i) is a permutation of ℤ
-- that is residue-class-wise affine and preserves the sign, so the copied root theorem puts it in the
-- class transposition group.
namespace F2sMo112469

theorem key (c d k : ℤ) (hc : 0 ≤ c) (hcd : c < d) : (0 ≤ c + k * d ↔ 0 ≤ k) := by
  constructor
  · intro h
    by_contra hk
    have hd : 0 < d := by omega
    have h2 : 0 ≤ -(k + 1) * d := mul_nonneg (by omega) hd.le
    nlinarith
  · intro hk
    have : 0 ≤ k * d := mul_nonneg hk (by omega)
    linarith

def idx (m : ℕ) (hm : 0 < m) (x : ℤ) : Fin m :=
  ⟨(x % (m : ℤ)).toNat, by
    have h1 := Int.emod_nonneg x (show (m : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < m by omega)
    omega⟩

def F (m : ℕ) (hm : 0 < m) (a b : Fin m → ℤ) (x : ℤ) : ℤ :=
  b (idx m hm x) + (x / (m : ℤ)) * a (idx m hm x)

theorem F_apply (m : ℕ) (hm : 0 < m) (a b : Fin m → ℤ) (i : Fin m) (k : ℤ) :
    F m hm a b ((i.val : ℤ) + k * m) = b i + k * a i := by
  have hi := i.isLt
  have hmod : ((i.val : ℤ) + k * m) % (m : ℤ) = i.val := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hdv : ((i.val : ℤ) + k * m) / (m : ℤ) = k := by
    rw [Int.add_mul_ediv_right _ _ (show (m : ℤ) ≠ 0 by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have hidx : idx m hm ((i.val : ℤ) + k * m) = i := by
    apply Fin.ext
    show (((i.val : ℤ) + k * m) % (m : ℤ)).toNat = i.val
    rw [hmod]
    simp
  unfold F
  rw [hidx, hdv]

theorem decomp (m : ℕ) (hm : 0 < m) (x : ℤ) :
    ∃ (i : Fin m) (k : ℤ), x = (i.val : ℤ) + k * m := by
  have h1 := Int.emod_nonneg x (show (m : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < m by omega)
  refine ⟨⟨(x % (m : ℤ)).toNat, by omega⟩, x / (m : ℤ), ?_⟩
  have h3 := Int.emod_add_ediv_mul x (m : ℤ)
  show x = (((x % (m : ℤ)).toNat : ℕ) : ℤ) + x / (m : ℤ) * (m : ℤ)
  rw [Int.toNat_of_nonneg h1]
  linear_combination -h3

end F2sMo112469

theorem OMA.solution : OMA.R_mo_112469_R1.H2 := by
  intro m hm a b hab hdisj hcover
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hinj : Function.Injective (F2sMo112469.F m hm a b) := by
    intro x y hxy
    obtain ⟨i, k, rfl⟩ := F2sMo112469.decomp m hm x
    obtain ⟨j, l, rfl⟩ := F2sMo112469.decomp m hm y
    rw [F2sMo112469.F_apply, F2sMo112469.F_apply] at hxy
    by_cases hij : i = j
    · rw [← hij] at hxy ⊢
      have hpos : 0 < a i := lt_of_le_of_lt (hab i).1 (hab i).2
      have hkl : k = l := by
        have h' : k * a i = l * a i := by linarith
        exact mul_right_cancel₀ hpos.ne' h'
      rw [hkl]
    · exfalso
      have h1 : b i + k * a i ∈ OMA.S_mo_112469.residueClass (b i) (a i) := ⟨k, rfl⟩
      have h2 : b i + k * a i ∈ OMA.S_mo_112469.residueClass (b j) (a j) := ⟨l, hxy.symm⟩
      exact Set.disjoint_left.mp (hdisj i j hij) h1 h2
  have hsurj : Function.Surjective (F2sMo112469.F m hm a b) := by
    intro y
    obtain ⟨i, k, hk⟩ := hcover y
    exact ⟨(i.val : ℤ) + k * m, by rw [F2sMo112469.F_apply]; exact hk⟩
  let g : Equiv.Perm ℤ := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hg : ∀ x, g x = F2sMo112469.F m hm a b x := fun x => rfl
  have hrcwa : OMA.S_mo_112469.IsResidueClassWiseAffine g := by
    refine ⟨m, hmz, fun r hr0 hrm => ?_⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
    have hn : n < m := by omega
    refine ⟨a ⟨n, hn⟩, b ⟨n, hn⟩, fun k => ?_⟩
    have h := F2sMo112469.F_apply m hm a b ⟨n, hn⟩ k
    rw [hg]
    change F2sMo112469.F m hm a b ((n : ℤ) + k * m) = b ⟨n, hn⟩ + k * a ⟨n, hn⟩ at h
    rw [h]
    ring
  have hsign : ∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x := by
    intro x
    obtain ⟨i, k, rfl⟩ := F2sMo112469.decomp m hm x
    have hi := i.isLt
    rw [hg, F2sMo112469.F_apply, F2sMo112469.key (b i) (a i) k (hab i).1 (hab i).2,
      F2sMo112469.key (i.val : ℤ) (m : ℤ) k (by omega) (by omega)]
  refine ⟨g, 1, (OMA.rootSolution_mo_112469 g).mpr ⟨hrcwa, hsign⟩, fun i k => ?_⟩
  rw [hg, F2sMo112469.F_apply, Equiv.Perm.one_apply]
