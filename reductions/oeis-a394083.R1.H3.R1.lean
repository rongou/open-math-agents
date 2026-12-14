import OMAReductions.R_oeis_a394083_R1

-- Reduction oeis-a394083.R1.H3.R1 of step oeis-a394083.R1.H3.
-- Credit: @AlbertYe2.
-- An exact-cover search supplied explicit rotations. Lean verifies the link
-- and face cycles, their counts, and the Euler identity for those orders.
-- Split the remaining orders by their total number of extra face sides.

namespace OMA.CycleComplementH3

open OMA.S_oeis_a394083

/-- The allowed sum of the extra face sides at Euler's lower bound. -/
private def defectAt (n : ℕ) : ℕ :=
  if n % 12 = 0 ∨ n % 12 = 9 then 0
  else if n % 12 = 2 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11 then 1
  else if n % 12 = 3 ∨ n % 12 = 6 then 3 else 4

private theorem defect_le (n : ℕ) : defectAt n ≤ 4 := by
  unfold defectAt
  split_ifs <;> decide

private theorem bound_arithmetic {n : ℕ} (hn : 11 ≤ n) :
    12 * ((n * (n-9) + 23) / 12) = n * (n-9) + 12 + 2 * defectAt n := by
  have calcMod : ∀ j : Fin 12, (j.val*((j.val+3)%12) + 2*defectAt j.val)%12=0 := by
    decide +kernel
  have hh : (n-9)%12=(n%12+3)%12 := by omega
  have hd : defectAt (n%12)=defectAt n := by simp [defectAt]
  have hm : (n*(n-9)+2*defectAt n)%12=0 := calc
    _ = (((n%12)*((n-9)%12))%12+(2*defectAt n)%12)%12 := by
      rw [Nat.add_mod, Nat.mul_mod n (n-9)]
    _ = _ := by
      rw [hh, ← hd, ← Nat.add_mod]
      exact calcMod ⟨n%12, Nat.mod_lt _ (by decide)⟩
  have hbound := defect_le n
  omega

/-- At this face count the genus is automatically an integer and attains the
Euler lower bound. This reduces construction to the rotation and its faces. -/
theorem of_face_count {n : ℕ} (hn : 11 ≤ n) (r : Equiv.Perm (Dart n))
    (hr : IsRotation r) (hf : faces r = (n*(n-3)-defectAt n)/3) :
    ∃ (r : Equiv.Perm (Dart n)) (g : ℕ), IsRotation r ∧
      (2 : ℤ) - 2 * (g : ℤ) =
        (n : ℤ) - ((n * (n - 3) / 2 : ℕ) : ℤ) + (faces r : ℤ) ∧
      n * (n - 3) < 3 * faces r + 6 := by
  have hdiff : n*(n-9)+6*n=n*(n-3) := by
    rw [Nat.mul_comm 6 n, ← Nat.mul_add]
    congr 1
    omega
  have heven : (n*(n-3))%2=0 := by
    rw [Nat.mul_mod]
    have hm : (n-3)%2 = 1-n%2 := by omega
    rw [hm]
    rcases (show n%2=0 ∨ n%2=1 by omega) with hh | hh <;> simp [hh]
  have hlarge : 88 ≤ n*(n-3) :=
    Nat.mul_le_mul hn (show 8 ≤ n-3 by omega)
  have hbound := defect_le n
  have hcalc := bound_arithmetic hn
  have hs : n*(n-3) = 3*faces r + defectAt n := by omega
  refine ⟨r,(n*(n-9)+23)/12,hr,?_,?_⟩ <;> omega

theorem exactTarget (n : ℕ) (hn : 11 ≤ n)
    (h : ∃ r : Equiv.Perm (Dart n), IsRotation r ∧
      faces r = (n * (n - 3) - defectAt n) / 3) :
    ∃ (r : Equiv.Perm (Dart n)) (g : ℕ), IsRotation r ∧
      (2 : ℤ) - 2 * (g : ℤ) =
        (n : ℤ) - ((n * (n - 3) / 2 : ℕ) : ℤ) + (faces r : ℤ) ∧
      n * (n - 3) < 3 * faces r + 6 := by
  obtain ⟨r, hr, hf⟩ := h
  exact of_face_count hn r hr hf

end OMA.CycleComplementH3

namespace OMA.A394083.Upper
open OMA.S_oeis_a394083

/-- A dart row is indexed by its two endpoints. A packed entry gives the next
and previous neighbors, distance to the vertex root, face index, and distance
to the face root. Distances count forward steps. -/
private structure Atlas where
  entryWidth : ℕ
  rootWidth : ℕ
  entries : Array ℕ
  faceRoots : Array ℕ

private abbrev Arc := ℕ × ℕ

private def coords {n : ℕ} (d : Dart n) : Arc := (d.val.1.val,d.val.2.val)

private def legal (n : ℕ) (x : Arc) : Prop :=
  x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2 ∧ (x.1+1)%n ≠ x.2 ∧ (x.2+1)%n ≠ x.1

private instance (n : ℕ) (x : Arc) : Decidable (legal n x) := by unfold legal; infer_instance

private theorem coords_legal {n : ℕ} (d : Dart n) : legal n (coords d) :=
  ⟨d.val.1.isLt, d.val.2.isLt, fun h => d.property.1 (Fin.ext h), d.property.2⟩

private def ofLegal {n : ℕ} (x : Arc) (h : legal n x) : Dart n :=
  ⟨(⟨x.1,h.1⟩,⟨x.2,h.2.1⟩), fun eq => h.2.2.1 (Fin.mk.inj eq), h.2.2.2⟩

private theorem coords_inj {n : ℕ} {d e : Dart n} (h : coords d = coords e) : d = e :=
  Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))

private def getDart {n : ℕ} (seed : Dart n) (x : Arc) : Dart n :=
  if h : legal n x then ofLegal x h else seed

private theorem eq_get {n : ℕ} (d seed : Dart n) (x : Arc) (h : coords d = x) :
    d = getDart seed x := by
  subst x
  rw [getDart, dif_pos (coords_legal d)]
  exact coords_inj rfl

private def word (a : Atlas) (x : Arc) : ℕ :=
  (a.entries[x.1]! >>> (a.entryWidth*x.2)) % (2^a.entryWidth)

private def next (n : ℕ) (a : Atlas) (x : Arc) : Arc := (x.1, word a x % n)

private def prev (n : ℕ) (a : Atlas) (x : Arc) : Arc := (x.1, (word a x / n) % n)

private def turn (n : ℕ) (a : Atlas) (x : Arc) : Arc := next n a (x.2,x.1)

private def vertexRoot (n v : ℕ) : Arc := (v,(v+2)%n)

private def vertexDistance (n : ℕ) (a : Atlas) (x : Arc) : ℕ := (word a x / (n*n)) % (n-3)

private def faceTag (n : ℕ) (a : Atlas) (x : Arc) : ℕ := word a x / (n*n*(n-3))

private def label (n F : ℕ) (a : Atlas) (x : Arc) : ℕ := faceTag n a x % F

private def faceDistance (n F : ℕ) (a : Atlas) (x : Arc) : ℕ := faceTag n a x / F

private def faceRoot (n : ℕ) (a : Atlas) (i : ℕ) : Arc :=
  let k := (a.faceRoots[i/16]! >>> (a.rootWidth*(i%16))) % (2^a.rootWidth)
  (k/n, k%n)

/-- A rooted orbit certificate preserves its label and counts down to the
representative carrying that label. -/
private def rooted {α ι : Type} (f : α → α) (tag : α → ι) (root : ι → α)
    (distance : α → ℕ) (x : α) : Prop :=
  tag (f x) = tag x ∧ (distance x = 0 → x = root (tag x)) ∧
    (distance x ≠ 0 → distance (f x) < distance x)

private instance {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (f : α → α) (tag : α → ι) (root : ι → α) (distance : α → ℕ) (x : α) :
    Decidable (rooted f tag root distance x) := by unfold rooted; infer_instance

private theorem reaches {α ι : Type} (p : Equiv.Perm α) (tag : α → ι)
    (root : ι → α) (distance : α → ℕ) (ok : ∀ x, rooted p tag root distance x)
    (x : α) : p.SameCycle x (root (tag x)) := by
  generalize hk : distance x = k
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hz : distance x = 0
    · exact ((ok x).2.1 hz).sameCycle p
    · have hlt := (ok x).2.2 hz
      have hn := ih (distance (p x)) (by omega) (p x) rfl
      rw [(ok x).1] at hn
      exact Equiv.Perm.sameCycle_apply_left.mp hn

private theorem label_constant {α ι : Type} [Finite α] (p : Equiv.Perm α) (tag : α → ι)
    (stable : ∀ d, tag (p d) = tag d) {x y : α} (h : p.SameCycle x y) : tag x = tag y := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, stable]; exact ih

private def dartValid (n F : ℕ) (a : Atlas) (x : Arc) : Prop :=
  legal n (next n a x) ∧ legal n (prev n a x) ∧
  (prev n a (next n a x) = x ∧ next n a (prev n a x) = x) ∧
  rooted (next n a) Prod.fst (vertexRoot n) (vertexDistance n a) x ∧
  rooted (turn n a) (label n F a) (faceRoot n a) (faceDistance n F a) x

private instance (n F : ℕ) (a : Atlas) (x : Arc) : Decidable (dartValid n F a x) := by
  unfold dartValid; infer_instance

private def valid {n F : ℕ} (_hF : 0 < F) (_seed : Dart n) (a : Atlas) : Prop :=
  (∀ u v : Fin n, legal n (u.val,v.val) → dartValid n F a (u.val,v.val)) ∧
  (∀ i : Fin F, legal n (faceRoot n a i.val) ∧ label n F a (faceRoot n a i.val) = i.val)

private instance {n F : ℕ} (hF : 0 < F) (seed : Dart n) (a : Atlas) :
    Decidable (valid hF seed a) := by unfold valid; infer_instance

/-- The rooted local checks give one full rotation at each vertex and one
face orbit for each index in the table. -/
theorem of_valid {n F : ℕ} (hF : 0 < F) (seed : Dart n) (a : Atlas)
    (ok : valid hF seed a) : ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = F := by
  obtain ⟨hp,hs⟩ := ok
  have info (d : Dart n) : dartValid n F a (coords d) := hp d.val.1 d.val.2 (coords_legal d)
  let r : Equiv.Perm (Dart n) := {
    toFun := fun d => ofLegal _ (info d).1
    invFun := fun d => ofLegal _ (info d).2.1
    left_inv := fun d => coords_inj (info d).2.2.1.1
    right_inv := fun d => coords_inj (info d).2.2.1.2 }
  let vRoot (v : Fin n) := getDart seed (vertexRoot n v.val)
  let vDist (d : Dart n) := vertexDistance n a (coords d)
  have hv (d : Dart n) : rooted r (fun e => e.val.1) vRoot vDist d := by
    have h := (info d).2.2.2.1
    exact ⟨rfl, fun hz => eq_get d seed _ (h.2.1 hz), h.2.2⟩
  have hrot : IsRotation r := by
    refine ⟨fun d => (hv d).1,?_⟩
    intro d e h
    have hd := reaches r (fun x => x.val.1) vRoot vDist hv d
    have he := reaches r (fun x => x.val.1) vRoot vDist hv e
    change r.SameCycle d (vRoot d.val.1) at hd
    rw [h] at hd
    exact hd.trans he.symm
  let p := r * reversal n
  let tag (d : Dart n) : Fin F := ⟨label n F a (coords d), Nat.mod_lt _ hF⟩
  let fRoot (i : Fin F) := getDart seed (faceRoot n a i.val)
  let fDist (d : Dart n) := faceDistance n F a (coords d)
  have hf (d : Dart n) : rooted p tag fRoot fDist d := by
    have h := (info d).2.2.2.2
    exact ⟨Fin.ext h.1, fun hz => eq_get d seed _ (h.2.1 hz), h.2.2⟩
  have covers (i : Fin F) : tag (fRoot i) = i := by
    dsimp only [fRoot]
    rw [getDart, dif_pos (hs i).1]
    exact Fin.ext (hs i).2
  have key : Equiv.Perm.SameCycle.setoid p = Setoid.ker tag := by
    ext d e
    constructor
    · exact label_constant p _ (fun d => (hf d).1)
    · intro h
      change tag d = tag e at h
      have hd := reaches p tag fRoot fDist hf d
      have he := reaches p tag fRoot fDist hf e
      rw [h] at hd
      exact hd.trans he.symm
  refine ⟨r,hrot,?_⟩
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) = F
  rw [key, Nat.card_congr (Setoid.quotientKerEquivOfRightInverse tag fRoot covers), Nat.card_fin]

/-- The single-number conclusion quantified by the near-triangular hypothesis. -/
private abbrev Near (n : ℕ) : Prop := ∃ (r : Equiv.Perm (Dart n)) (g : ℕ),
  IsRotation r ∧ (2 : ℤ)-2*(g : ℤ) = (n:ℤ)-((n*(n-3)/2:ℕ):ℤ)+(faces r:ℤ) ∧
  n*(n-3) < 3*faces r+6

theorem near_of_valid {n F : ℕ} (hF : 0 < F) (seed : Dart n) (a : Atlas) (g : ℕ)
    (ok : valid hF seed a)
    (euler : (2:ℤ)-2*(g:ℤ)=(n:ℤ)-((n*(n-3)/2:ℕ):ℤ)+(F:ℤ))
    (defect : n*(n-3)<3*F+6) : Near n := by
  obtain ⟨r,hr,hf⟩ := of_valid hF seed a ok
  exact ⟨r,g,hr,by simpa only [hf] using euler,by simpa only [hf] using defect⟩

end OMA.A394083.Upper

namespace OMA.A394083.Upper

private def atlas11 : Atlas where
  entryWidth := 17
  rootWidth := 6
  entries := #[
    0x376619c009e3043001d8a099b03408014800000000,
    0xeb3c6b46349e179f0b3284e3024b10f558000000000000,
    0x144989e4048976e9f115e087023ce100000000000007b9b,
    0x17d21f618e1762f231615ca74a0000000000001422a7863,
    0x19d8cc9f9195ba9b3bf58c0000000000002ee5d4e9a8060,
    0x4c5fe39426cab8097000000000000066073a07146f68696,
    0x4893e689b04f50000000000000eb6367822e4c520ba89f2,
    0x428a1dc780000000000002711ed3ad72f3af9c12b3a6e40,
    0x515ac00000000000049671e506d77f86f72b4c132d27288,
    0x9f22be46a246327ff63dcabe591cd680e3,
    0x1446f95a44ed99b481176a617cacbcd36b20000]
  faceRoots := #[
    0x5544d24503ce2481c61440c2, 0x3fdb5ae89e681f79c6da]

private theorem atlas11_ok :
    valid (F := 29) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 11) atlas11 :=
  by decide +kernel

theorem faces11 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 11),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 29 :=
  of_valid (by decide) _ _ atlas11_ok

theorem near11 : Near 11 :=
  near_of_valid (by decide) _ _ 3 atlas11_ok (by decide) (by decide)

private def atlas13 : Atlas where
  entryWidth := 19
  rootWidth := 7
  entries := #[
    0x80b60eb84182f82b200459c080f40a6a011c10135e0012c000000000,
    0x7b510e2b61b9fc325885f570b7dc146902647847b18fa8400000000000000,
    0xad4c1566c28da84d60892851210621a1116ef07de10000000000000014e91,
    0xd6fc1a5c231c2062a4a352417832da3445965800000000000000b6b914896,
    0xeecc47a0c3ab107116aac104dd3a369d8000000000000006fe10c1089432a,
    0x275e020f8ab86507eba8f8bb47cc2000000000000003cf966bb84bab89160e,
    0x3073c21cd29264957fea79d800000000000000255a43bf9870e20bcb81568f,
    0x2e78756e8844a5525c70000000000000010c4d9fc1f50a246db94ae6392a05,
    0x2c080d53bcc7c3c0000000000000087f7d43da202c73da2c660e8b31091f5d,
    0x328f65d4440000000000000061a56a4b95633d206334b2e4678f8c602137f6,
    0x3398e000000000000003166e5938ebcd7d06f3a99853962c982c4c954931f7,
    0x14f643382f65c789afad7d002d0553b0fa6865ecb80122b2,
    0xa9d858cddb01e745376b63b9089f9f1703a63c6a8ecaf1680000]
  faceRoots := #[
    0x2c54a13244458a12203860a10182, 0x64c582e58992a446890a03c64c17,
    0x32d9992a4c07cf5d33]

private theorem atlas13_ok :
    valid (F := 42) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 13) atlas13 :=
  by decide +kernel

theorem faces13 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 13),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 42 :=
  of_valid (by decide) _ _ atlas13_ok

theorem near13 : Near 13 :=
  near_of_valid (by decide) _ _ 6 atlas13_ok (by decide) (by decide)

private def atlas14 : Atlas where
  entryWidth := 19
  rootWidth := 7
  entries := #[
    0x59580a63011f7c20580344d063d60a1cc0d3d013560181800134000000000,
    0x5c0e8a96f145882725c4b0488a21108701f71c38f20673e0baa400000000000000,
    0x81448fb7d1dcd43927070e68d4b819edc32681af118b9da000000000000001dbdb,
    0x9c6abba0e26d32da048975e920952394c4478482e9800000000000001136e1c424,
    0xb43615cbf7836f06d74a92214e86a3a8850220000000000000009dcf92c799e51b,
    0x23338984bf30220f2898bd4eb775d2d5aa000000000000005b76ea7a191b851b17c,
    0xd02b99c5a701331a5fa505218c6c00000000000000423017a520aa54130b29ed99,
    0x213cd4cc5a8eb6c69d5decb7800000000000001942330d9b6e2fee2105233a9fdc0,
    0x25363c7b188692b39cc800000000000000d0ce9f399391715d05ca649d2a239cbaa,
    0x1f76e4392c95846000000000000009a7fee5e224470aeeaf5c9f6abb0918d1a04b6,
    0x282f139e6d000000000000004419e7f1b6cf05d9c9eb148c579c09ab8111189b6ea,
    0x26b28000000000000002477f3fd68759eed4a3a23e2b02b75926ea08350af21d673,
    0x137de9db754f4fb96dbb156218cce4069d5a1caa3f9107151f179,
    0x9fde33003e2c48c976a6aaed04e95979eafa46570849e65d1e9a00000]
  faceRoots := #[
    0x2a50992223058a12203860a10182, 0x5ea54274c952234480d9a3260b96,
    0xb94a8cf9b1624180f9bb566c98b0, 0x1b30e0]

private theorem atlas14_ok :
    valid (F := 51) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 14) atlas14 :=
  by decide +kernel

theorem faces14 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 14),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 51 :=
  of_valid (by decide) _ _ atlas14_ok

theorem near14 : Near 14 :=
  near_of_valid (by decide) _ _ 7 atlas14_ok (by decide) (by decide)

private def atlas15 : Atlas where
  entryWidth := 20
  rootWidth := 8
  entries := #[
    0x7dd806ffd068800590904ae40436703d50031ad022c201b1c00ca2000940000000000,
    0xfc780edfb0e71e0d9600cc650bfec0b87e0aa2b0a6d5096ea0908907f07000000000000000,
    0x161ed1554f1502f13dd41386b4de5512ff3126b7119c210cf00fdcc0000000000000002e5b7,
    0x1ba631aca319e781958f18dba17e26175595631a16cac4e72200000000000000036a7b2b985,
    0x1ee811e2264f60c5db891d6fa1cf971c3c050af2565bc00000000000000038e1f342c02c88c,
    0x5ec3e223fa210d6209b25720d1fe6a5017d1f0750000000000000004268a3c95f32f5027f2c,
    0x243b664a5e57e4f2389bc534822b5e5eeec00000000000000043996407a73a19f2fc0d2db1d,
    0x25d5f258d76d472515b72478c58564000000000000000491c15ff913f6d93bcf82edeb29e01,
    0x69eca598b16085e6508151bd10000000000000004aec7475774519a40ddb38628340f628f1e,
    0x26a97704dd65f7b6d7150000000000000004c04b6a6ba59b5b4598a52e513b4fc319342772f,
    0x723aa6b21d9e39f0000000000000005ace46668360f6f487fc5371c419533ccea30b092b510,
    0x70e8853b750000000000000006201b6e6e84ca046710f46f3a5b8533e44b37392360be2a457,
    0x5ba1c0000000000000006f0944dc7c67ff4629c6547c3463b1779163f34d39d1b30dc128641,
    0x5c580686fe7329f6ba046fea949965636f7442763da8655a3c323d52cdd7,
    0x741a973b6963fc16c3ba719f24b9204a252695ed42c605d8db37e2e34c7700000]
  faceRoots := #[
    0x151413120d0c0b0a0908070605040302, 0x2a292826252423221d1c1b1a19181716,
    0x524a494645443b3a3938373635332c2b, 0x9577767368656358575654]

private theorem atlas15_ok :
    valid (F := 59) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 15) atlas15 :=
  by decide +kernel

theorem faces15 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 15),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 59 :=
  of_valid (by decide) _ _ atlas15_ok

theorem near15 : Near 15 :=
  near_of_valid (by decide) _ _ 9 atlas15_ok (by decide) (by decide)

private def atlas16 : Atlas where
  entryWidth := 21
  rootWidth := 8
  entries := #[
    0x29a6c126a6083a203f7401a8f00ccdc056b4023a28100a4058fa021870086d0003180000000000,
    0xa21a04c5b025090116e70864303e9d41d6a60e6db06a65032af8171520b4fd6e84f8000000000000000,
    0xe8d687016036df61ac4a0cdea86473e9740e17ee60b6ca058e002b37c1457c00000000000000003ab69,
    0x11fc8a97454df80c23a78113b4887a004197e205ca0fd2e079f6c3a9ce000000000000000095dfc3e4ad,
    0x3c98d0a7a2451d622896213ace8993d84b9d670a0e41b900926b0000000000000000147f1c92bbe3be78,
    0x1705c231cc859b402c489421979e847456d822abfc3878180000000000000002b73f14e3ac8c534404d7,
    0x18c460c1e8519a722fdf43d889a4e9385d1a08472f00000000000000005fbca2cdde9c742094dd63d192,
    0x1ac6d8d26e867f3e7be131987f0c87850a85a00000000000000011b46072b022d46292e9248e55839e54,
    0x4caab219c90f8c348ee3539c808d6b4c0000000000000001a23c8c799e610e02cad61369b88f57a3924b,
    0x1b4e1a525013aace99c5f4781a0000000000000000357691d3034fac385f0be2d8fd9399c62924a41ae6,
    0x4a6a12819d94970a86e2000000000000000009073d3f28f19df90c8fa25c06f3ad8414f3f0862ae402c3,
    0x508ba9d881d0f64800000000000000012c6867f31035c77a44cc4c9de460ad92c34b131d7487ed03c88e,
    0x4f0b49fe4400000000000000001dd408dc3ea9aa5348c98a5b53cc5530891262b94394129088afc380ea,
    0x44a9380000000000000004ba2126e56144cec6d3a1366fc998e4cefc148091b2af301422fc8ab0838935,
    0x6ee31514b827a99cf200898942347d5a05c69154465d5982a7ae13da149158c3e9b9,
    0x1472e4a59964e32ba2c49125e789fc6534fde99bf20c3f165d8a14160c94936883a8600000]
  faceRoots := #[
    0x1615140e0d0c0b0a0908070605040302, 0x2b2a28272625241f1e1d1c1b1a191817,
    0x4a49463f3c3b3a39383736352f2e2d2c, 0x7d7b7a6f6e6c695f5d5c59584e4d4c4b,
    0x9f8a7f7e]

private theorem atlas16_ok :
    valid (F := 68) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 16) atlas16 :=
  by decide +kernel

theorem faces16 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 16),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 68 :=
  of_valid (by decide) _ _ atlas16_ok

theorem near16 : Near 16 :=
  near_of_valid (by decide) _ _ 11 atlas16_ok (by decide) (by decide)

private def atlas17 : Atlas where
  entryWidth := 21
  rootWidth := 8
  entries := #[
    0x6e26031874162f20aaf304c620211f80e38a068a502ece811bd8077160215800a8480014c0000000000,
    0x1b43d0d1008668183013216e740b1328540c828f7c13ac9093a7043a78213b80f61806edc0000000000000000,
    0x2753d12dc88944a4487a422f2d10eb38857d43fe361f8e90f20b8761e8384909a19000000000000000005a05e,
    0x3095417dc98bbe185ca0e2d0d415ccf26f2a0558182a2ab14b86aa12444f1e40000000000000000cc73858bf0,
    0xa9a021c99b8ddfd46e10c364961a7c90cdfb53892b86a191975a0c5bc80000000000000001b038ccf2544d573,
    0x3d8334f9f52d950c792649dc3e613bb8ed9bc75aa0aa42b1caac80000000000000003b3f89c13c4c288656c34,
    0x4261c20fa32790cc820c2ab6322015f32f6b47e40cb6c0b000000000000000082dd43e9469ced7cb6e9e55470,
    0x4650f230d311312d7052e4414366906b4e7f157c48000000000000000185c8fd3ef33d7279c89b0cfb7057c0b,
    0x1395c9250782b60309209c4754550424b0e658000000000000000232f1d14446b90303ccf89a84a4bb2a25986d,
    0x4ae94629c2b53001424e4ba9066c2d100000000000000004969023586d5c90a84b463f1cd9be650beb464f414,
    0xbb6896af0a3363455f61a4b217000000000000000096a1849f12288d7d0ddfc7e9b63b75e9c5c50c97984e54f,
    0xc5db55856d9315c19cee6000000000000000178cacd9e7648b3f22fd0146d1e7f8733a77f1cdb2ccb75a5380c,
    0xe20746ed30394d740000000000000002c39292fcf4c768d52334b3ea917a7b885b2b3e39c9b552cbc04850871,
    0xd0a76711ea0000000000000000591492f8a29b6590d67236417523ce551500481bb952d599ad1c4c484a54c6d,
    0xe633f0000000000000000c919f6f2db262a8da390ca6b9c5f65ea40dad0f4ba80e1559b761a3c2cc11c651df6,
    0x1b732cd30da603e5b8d78dbf87a956cc486acb2783510daeb47db3bfe1a9f6d8c734452021,
    0x373c31af00ee49284cdd9b846bd95df6948095ad85305591d8a94838053c86b9b9db4b7c4200000]
  faceRoots := #[
    0x15140f0e0d0c0b0a0908070605040302, 0x2a29282721201f1e1d1c1b1a19181716,
    0x41403f3e3c3b3a383231302f2e2d2c2b, 0x6f65625f5e5c535251504f4e4b4a4342,
    0xc9b6a99795948786858376757371]

private theorem atlas17_ok :
    valid (F := 78) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 17) atlas17 :=
  by decide +kernel

theorem faces17 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 17),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 78 :=
  of_valid (by decide) _ _ atlas17_ok

theorem near17 : Near 17 :=
  near_of_valid (by decide) _ _ 13 atlas17_ok (by decide) (by decide)

private def atlas18 : Atlas where
  entryWidth := 21
  rootWidth := 8
  entries := #[
    0x119560801783a02c1afa00c9d30562c02a70411b2e07ee4034f98147e0094580350c00b458003400000000000,
    0x4580822587106d607ca803c56e1d7780df898694d03409817dab0b93185922c2941613c3d08eb20000000000000000,
    0x619403062b175238b53ac586a82bb1c69ccdbae150554f428ffc1402489c2884b0dc23ac30000000000000000739d3,
    0x7cbde3d71d1dfa63555d07520c3924f1c72b0dbd246b0dae5b831a3ee0ce41c63c0a0000000000000001175f8755c0,
    0x1eee20d5bc27392091ee36017f046a3022f9e90f2188689041a1e208158fbbac00000000000000024f89d0bf1270ff0,
    0xa06464ec3626f24933669cfb5c4b9b7255a0b5c0020c0084894a7bff5800000000000000051391a483bd194867a99e,
    0xab19c55637835ad94f911b1296e8e14297c244be99f2aea50c320000000000000000af6b4522d6a526e51433c789d9,
    0xb5b62fa86e8a28e164904b0dceda0137512bc208ccad5b80000000000000001670f8ad32551b3323a9590f98a7a0b2,
    0x2489d72ccea3009c179aea2a8ae5da4a2e11446e6b40000000000000002f9925f7444db31953d87d52c8cf74c876780,
    0xc7470ec7136dcb5caa3ecc3349091533016d80000000000000008b3ab3008916c776fd9c34e01b2422f10d0f076df1,
    0xce67f16eec32da33b68221556263be10000000000000000c94d36270aaf3d41654b0a8acc4f653b74ac5037a46dbc8,
    0xd32972556a9a26419dd525d34a00000000000000019a60ac77ad8eabbc616e2173b2eee486f4bea633e9014d46a66b,
    0x23482537c8a97f8ec77e68000000000000000342ad9e0792df4eb864813fa8c56dbf0b1f714fc14a67b28ff3d26fe1e,
    0x256ddb353fb7f8e900000000000000006934333e845c2188c53fe78ac7c39369713aaab0da50a0925b27cfcb2a6f3ed,
    0x1e58913a7a500000000000000011ae2d9887049c9e63ef5395fb9603f7389909699ab6a74853a5426bd39091626bd48,
    0x21d156000000000000000271c852160a810f4ccc205949f4c72767182e3cd9a57490caa0534e5d8a59184f9aec726c1,
    0x441c464520f02e9268c31335ec197cdf27f276182b2f04c9c9d8aad5b07a9c82446c906db26bfe1,
    0x91dfec0fbf678703399a89b2ddcb739a52be711c9060f802ec735ed73aafe5652f8d2358091106a00000]
  faceRoots := #[
    0x15100f0e0d0c0b0a0908070605040302, 0x2928232221201f1e1d1c1b1a19181716,
    0x41403f3d3c3b3534333231302d2c2b2a, 0x6665625654535251504f4e4746454342,
    0x9e9c9b8f8c8b877d7c7a77746b6a6968, 0xd7d4c5c3c0b3afad9f]

private theorem atlas18_ok :
    valid (F := 89) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 18) atlas18 :=
  by decide +kernel

theorem faces18 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 18),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 89 :=
  of_valid (by decide) _ _ atlas18_ok

theorem near18 : Near 18 :=
  near_of_valid (by decide) _ _ 15 atlas18_ok (by decide) (by decide)

private def atlas19 : Atlas where
  entryWidth := 21
  rootWidth := 8
  entries := #[
    0x2b6ce15135096d28486d820d3a0e63d06b7182d89015fd409c5c03f41819404094fa03d5b00d280003380000000000,
    0xb0e485704c293601432109a9d84b9a8248771124508453c3fc681ef3c0e27c06e2b434d52183990b4c68000000000000000,
    0x1022ac7ec823db091de770ec85871964373751b1e047695c6901c32e9118ef38c2cc45f8022d2a90000000000000000a3204,
    0x1438709f7e04edc2267ca13059893d331f3b9244ef91ee948a706441fb99cc710cdf481d32000000000000000158af49ad06,
    0x17f184bbcfd34eb22e72416afa0b3ef258c8b2b4b61541d6411d74a9b029c1514777000000000000000033508d55aee9ef83,
    0x1a5c98d07286631690b7ad311ce6cd6064b96316e398aa36bce22611ea94cc580000000000000006d03233bc1d6c7ea9d070,
    0x1c6400e185f6ed6c374a81b2fc4d7c095f7f191d1bd371aa70e4c69d4b0000000000000000e62df6d8b33147dd5f942a4e4c,
    0x1ed244f2d46782faa76b39dbebe496467576e39f19dc4834e49ac0000000000000001e17c33a3526a719b1e6794c7969c066,
    0x58509afa977257df40d9061bf98fe2875098a3f6779f0a180000000000000003f9679eef6ce5a489da232f2851653c29fae5,
    0x21d5bb1eeba855249e785c9b412a3aae842f240e6e0000000000000000b1343c02395e94c4ebd6e67ec631972d54cac9171c,
    0x22f15516a11638dd45151dc8bd73443c877650000000000000001100e8bf876cf746decd5ae274494335afb5bd6a5de8ec9d,
    0x4fe55acc09d91932cd6abe7d55eff2c400000000000000022a8ab736c18476c54ad87701ece95c16c91fb284dd70bca94459,
    0x693ea91cce5812c8d075fe47b98000000000000000460502a9a914141a833a3dd351656716ed9bb6895fb092757417290342,
    0x62524e84a1d9c557badb10000000000000000b3a05465a0e26fdf0b2fdaac40bf7419e450b2c7487004b30bfd9516f495afb,
    0x65085eaf79d8976500000000000000011c7ddbbc8150e31a2120b2df38823483e1446d1ad2e39cf6eb0e2f889575dd0989ae,
    0x5e601a5e5e6000000000000000318097a6204ac65b676faa23f530c99a850995a90128908ae86356f6603027055b83692c59,
    0x5660000000000000000005ae493439af955d9a345dc6dc0305b330daa28168abf0869e6446e13666b1bd4c2bed4e9a29719c,
    0xb5f616aa83b5020547f52cb361e13822f4c418d8458085d4cd4fddf00f5b7056b499323b356811aa0d43,
    0x1a94c1cc5b7527946db3277c529d1792c5af7b1bbdf85c1883173be7b2eb9dfaeb375694c132f5f560a5e00000]
  faceRoots := #[
    0x11100f0e0d0c0b0a0908070605040302, 0x2524232221201f1e1d1c1b1a19181716,
    0x3f3e38373635343332312f2e2d2c2b2a, 0x5958575653524b4a4948474644434241,
    0x8381807f7a71706f6b6a69675e5d5b5a, 0xbdbbb7b6a7a5a3a29796959391908e84,
    0xf5d0cfcdca]

private theorem atlas19_ok :
    valid (F := 101) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 19) atlas19 :=
  by decide +kernel

theorem faces19 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 19),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 101 :=
  of_valid (by decide) _ _ atlas19_ok

theorem near19 : Near 19 :=
  near_of_valid (by decide) _ _ 17 atlas19_ok (by decide) (by decide)

private def atlas20 : Atlas where
  entryWidth := 22
  rootWidth := 9
  entries := #[
    0x1ad05065b681893a05ac081465f04eb001168703d3a80e55102f3a80b72d0239f407e4f017a5004e500099dc000b800000000000,
    0xdccfc362ab0d2a34336240c125c2f19d0b7f182bfb20a791429404099bec2611a08f55021f2e0806ac1f3490713300000000000000000,
    0x13fd684f3a01346c84ba0b12592c47940118fc8453b010d144413435d55dc402000fb5a43c7010eda783883800000000000000000bed79,
    0x19aba864bc51887c460bd16413546037d1782417607017085c5adaa1661ac5745f1559f0545f6145bc800000000000000003b077cc2dc8,
    0x1e99a4784b81ddda4750ce1ce5fdaca041c83ec6f7f11ba1b19321b1b04586aec81a7a6c66fa5000000000000000017796e3bbcf8c46d2,
    0x2245c486bde716e9085d7b20df49941b720c5dc812541fecf579ef01f7be07b5436b7f940000000000000000464e650826f3c6668cbc5a,
    0x71bfd09515b6c21f17ae8a24ae509209123f9b9967462398148bd3376e0bc89e3a0000000000000000130acd44f56d00b553a7d50d015c,
    0xaafba1973c327c2209ce8426b81499abc25dc44962d1726269dddb16c542c00000000000000004eec1934b065f502cf42ad397008d4187,
    0x7f7309de89e7beebd99de6296594a313e72b9b1b43e7287fdc9f77d000000000000000014aa3b4f8f757e5424585650617c38d960ccd98,
    0x2b4d5d804802ad0a4aa1c52a52c9cc2cd29abcde113566844c0000000000000000d957194d9204ec01d2244447ec68f85fc3a90fcbad4a,
    0x84d8f0b4d4b2c926e0087d608248b19a26d5464ae69a000000000000000019bec7560e61cecfc4ff9c122f3d47c03903d793608a0bfec3,
    0x676526027b8857509b6f9c787d25841677c84a800000000000000005884f5d02dd54fa6d4a5764da9252ed0f43edd1072c4381d9cd5f56,
    0x88ed65b8ede2e052e09e8f2d93f1e320a000000000000000016b8cb7cfb615f89e67eed14ea8961316525fe246b2c0fa24236fcfcbc011,
    0x799025d1bcd6858fa1b34482bf00000000000000000080be356c3e65a03b1873637d5f8dba0134e170d2e20f445248fb38e3bfbe4d26e8,
    0x6ed7e21732a624464b85f300000000000000002244ac8386f16dd04598c1e0506a55e8ada325c74dfb52985244c2e4f29a33698a8ca4dd,
    0xc6511a0eb218a390c000000000000000079c21e185f1871821be1a881b84df74005464598a6f95032c1283f94762150afd635e93cc857e,
    0x8b39f61d4180000000000000000210bff62d425d52837a6489f933a580799bfdc95412b945d4850b019331f369b0c0fdc4437eb0cc0e75,
    0x8aa36400000000000000007582622061489a8a56f11f7035c212cc9696b695b841638329ea8c24d4e0da839a42e6ccf66b339f360cf4bf,
    0x1eb9f97edcae27b606a725e0906a640019d816a58dcc15d17c5558754892870c59d2486045e9f8ff555376de4c59af,
    0x97c6e1fd802712fe573a92883de1719de7c2135693187669a55a24e7b522d447436b0ed12b2fb43640502aa738dfc400000]
  faceRoots := #[
    0x88401e0e06830160a048200e06028100602, 0x128904622108803e1e0e870361a0c8602e12,
    0x1d0e470371b0d46833190c05e2e168b04e26, 0x2b9589e4e269309449239188a4421908823b,
    0x399c4e06f369b0c66230980be5d2e16cb258, 0x4ea71369a4ca611487432150682401dcec74,
    0x94405feda6cb59a8c762b1186c157ab956aa]

private theorem atlas20_ok :
    valid (F := 112) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 20) atlas20 :=
  by decide +kernel

theorem faces20 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 20),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 112 :=
  of_valid (by decide) _ _ atlas20_ok

theorem near20 : Near 20 :=
  near_of_valid (by decide) _ _ 20 atlas20_ok (by decide) (by decide)

private def atlas22 : Atlas where
  entryWidth := 22
  rootWidth := 9
  entries := #[
    0x294e409d7f0248ea08da142099a0764cc1cc6f063690177cc058770136820476ac0e4aa02e2ec098db02176005d930113840012700000000000,
    0x14d8ec5162f1420904e7a912d4e44881011843444cba1055c43f9a60f673c3bc090e5244379200d6fdc3344e0c02582e7c20aaed00000000000000000,
    0x1e99dc779091d80dc7327e1c2e24702911b46e46b56c19e6b066c32ea3b58646331866486037417619c59fe6166a005559c0000000000000000148aa5,
    0x270b1098d332611189654f24b5e09144e239d348c8e5a72cd48a21d21d52085f829caf9c83fa22010b87e8791ee5f8000000000000000061a0e54ccfb,
    0x2e5fb4b668d2d39d8b31752c267cad2602ad178aa8b129fd58a4c6d28d2467594c280b8e9ef1b2767f2c578a00000000000000001a649a5f60b15f680,
    0x34bdb2ec1d8342134cd1899dbfdec8c7932bd90c9f1131a6bcc5073a82dc8c18ac302d98bdf302e9c3c0000000000000000733c41979845e226d4a539,
    0x39dba0e5686a8e3527aa9cbbbcf0e44633895a0df4deb2a344dc5ed36ca6cd9871357558d327700000000000000001e15ba70017d8e1e95c083d56ff4,
    0x3e23770d8f33d75cea49dacaf444f30589f5098f0e303c0a18ec8be3ab146cddcdbc088c00000000000000008299bde5640743de5a5b1461ecf152d99,
    0xd137f67eae4bcc5a10a49c421529057cb40979100a303ff850fcf78cb3ff4f94ab00000000000000002a7cefb3b38de049f722b4da224159b8c95d46c,
    0xb470b11860ccbc80514effaa928912f744416410e54ed1c77f0fec542d15c000000000000000089ea461ef4d7eecede341a6e5fea810b95db84d3ba20,
    0x47f4ff33067d239151db1947033ef5374dab40aab5954699d2d2f0800000000000000002376118bd89219f7da0fff1de2807103a19447a60ccd13e97d,
    0x4a773d284f8df0487120cad6895b4b7e14951e923bc89c0a200000000000000000ab66463b85f8b5f1ef88627d7125e7a40a187d9aaca55a0c5d54fab,
    0xbe9a634d4284ba6175dedadb5a9e876bd4b0f56d52f700000000000000003144b6ccfdfa42fc98aa05a209e2abe6add7e1471c11d9b082602d85618a4,
    0xacb30389c8b4d63bd32de2b5e33f37c0d4bcbbc000000000000000097c7736ef3cd7a8c3177caa25ba60dc2c8115f9ead5874179d922615919dd38d75,
    0xce59d7922e4dc7235362c1d3c9a37d9b500000000000000003626aca2e3f2fc89b931c22db7378b30a3196118210feb472c7519919f0f05ce4015a6ed,
    0xe540ceb674ee72cbb8034be7d3740000000000000000ce968eff9d5dcdc5751fd0c6d14a32847b764b28ebfe812da5eea05730e69aeb1963057944df4,
    0xe09cf776645a4382752ef200000000000000003633ef9b3bfeb98729831c2576cf91827701bdec7700a120787fb1a2defe36fa641909aa62aa4150027,
    0xde3062e0e25e2c5600000000000000000c0bafe9300a99fcf26725ec83c1eba5c193bb66359a588ca3e177a37cf7c9f20f16db1dda00325c1f2140230,
    0xe8cd23a60b6000000000000000038ebeecf353f8476ac8d3977a0e7b92a825919692034295218892cd61c36cc13405dbac3af44bdb14cb5b1d3542448,
    0xc8f1880000000000000000e7b4fba425eb9ba533f8cac1c3ba64a5bd9853e54b4091174e38ccbb001e6113157df9d2966ed6ebb35b38d15aba9d57d38,
    0x2e8af2e216f2c135ec99f766f6a3e5dfc29aaee96c47651d87d5c4963cb58c2625a162b17e89add5dc96d1a25aa13c5f86f945968,
    0xbabb538fcf9ca64339a733b156370bc839a67d7585e39781eb6780892f56a40064d05c320c38c80237ded347707ac99a5195e503400000]
  faceRoots := #[
    0x88401e0e06830160a048200e06028100602, 0x128904622108803e1e0e870361a0c8502612,
    0x1d0e470361a8d06632188c0562a148a04e26, 0x289409c4d26128924823904803f1f0f4783b,
    0x351a4d06733194c8633097cae562a950a652, 0x46a310681401f4f87b3d1e0ee763a9b4d86b,
    0x5d2bd5aaa5429d4ca54ca612893492411e8e, 0x773b5d2da6c359aad468b0982c05faf97abc,
    0x51a633096c6e2f078340600f1]

private theorem atlas22_ok :
    valid (F := 139) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 22) atlas22 :=
  by decide +kernel

theorem faces22 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 22),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 139 :=
  of_valid (by decide) _ _ atlas22_ok

theorem near22 : Near 22 :=
  near_of_valid (by decide) _ _ 25 atlas22_ok (by decide) (by decide)

private def atlas23 : Atlas where
  entryWidth := 23
  rootWidth := 9
  entries := #[
    0x18c1803060c05c0480abc3c1409702517504384c0810500f3b201c32003215e0561e4093b001009601ec4202f6e80502200648200692e00058000000000000,
    0x19a0e8314c6060e320bc22c16b2382cd4f8560d00a986c14a2fc26dc504ba5209575611da9821dfa841dac08081a0f1b201d6d0837b9906779200000000000000000,
    0x254a0048dbb89013511beca22ad1843652083e8962dd7a20e5643ff4987e1ca0f61be1e461c3adc48720290dfbea1b6e843576a8676a300000000000000000198cdd,
    0x2f61e45e3b20b822e16d2a22ce3f8584620aeecc1577d42a95a9a61140a6f88147b46c647485114909dfc1138f222641d04af01800000000000000000eec6819b010,
    0x38cd806f2f68dd72c1b4e6635acac6a42f37ee4f1a6748c71e4c67a098ccea519730cd38d08649088c4c601885a22fd1040000000000000000086056cf64859b07d2,
    0x402b41c151f8fd5de1f68d63e13287b6d00f4cca6a0cb23c47dc77c4cb1e8a91d99d8eb935474cbf8e780e1c6d5c0000000000000000048efc47f3124f234e1b7bcd,
    0x463e1deb9f5bb12446a52f8c83fa08a7aeb2c27722654e43dcadc229410ec152159ce422de88398e9026150000000000000000026ddbd45688e876140f0b811b26ec,
    0xf69e849914ebf9feb2602c04b302c956ac127bf624c660486298901913b22c36acae24771e08cd05000000000000000001c2efca549a047cdf2c8f554f00141a5be7,
    0x519430a22de3571ce28187a500e25c4efc93d44527243f06693dee772936bbe7fbbe04cdfa800000000000000000ed411d412e7a6404d64e1fe843dc0f44779bdb00,
    0x55129194e2fc1c18e2a3a88537e14a6632948a91800e5f0c8bfddb694b5a9957154bc000000000000000007bf490a633cd465cb2573134717c0827e3cf751a1ae4a1,
    0xd77520b213544a57d2c2f2e57644e1959f15bcc383d9e6e3e3d4ac0551550d9000000000000000002c9a975547fd2dd34d3fc1d266379444ab2826d64e1a3c18ef6c,
    0x5baed4b50cdb2f12884309ae45f7cb438c1650e3776afcd7d85200be6800000000000000001f0eaeace742574d8aa8360d38a1f25e93a4946c680531ce50149b62f2,
    0x1136cc0bc29a974b0777b1605cf9da35d6236217d2e0e9ef89f0800000000000000000e4b26a120cdac5412664986a8dd0142cc225f3c245052e867968e7a891952cb,
    0x600458be49846e625665e48d96d6df2fc84055bd2f2746000000000000000005f22870d6b35cb9672c794957985ca7e2693bdec25097545aed87e8304e068d1ba11d,
    0x1020489e030dc37dea7327c109abe99af52980fbb000000000000000002fd9395e4660bbc8316b27aad213654a1faa3ad9d43b4fa5819a6d15c280f8cceaf4b19109e,
    0x10f003a42b1b187b5692038ef07b9cc1c8e8000000000000000021471144f40b7d1e0aba3a6d9d1692cbfd86d5c06a4e0153ae4e2684aa45e510850438e2ff298d89d,
    0x11c46761f9d7499499312421179fa8000000000000000011f3f46293d230112f5ee46d027879e1ce639b2e7572c74db4c7d3cd7fb3bdac480c187ced44ebed79a151d,
    0xf1e72a4d5b647f4f287ef9c0000000000000000073b46518d9a583d563ea9e9859842b81f056ec7140cfa254f0accfcdbdb7c2ca5a6ef488c7e7f7bccf8bdd1ac78d,
    0xe8374db8fcc463a90000000000000000004425448e79e522823d8583d410b9b683131153bc569bbabedb81792128a723e94573ba6a7df46c900819640ed07b197818,
    0x1284b463adfd0000000000000000023406a3cd6dc8af8cb045fd582a763044f188c67efbe1e96fd1d3748f756c0bea5aee5a17afba227a465d14833454e3f7e1a8766,
    0x127213c00000000000000001054fa5e77cec8c9eb7e439ec38e7da2d603a6ce45e6bbeb8dd816d07c2bf26b55d074a46395382dab763d4449daa8840c4e61ab9a36a9,
    0x91cdaafd3cc249fe648247d620db91e5f7a24968afba048b74ccbaf905bc584349ef2567a52e9ed3de8a6324ae5c4686ae7d7a1cf2fbc99d557,
    0x3ab5368d26ed25ac91becc8b142f5625cbf172b8e425e5c2e6f27aa59eb962ba0b5572c222d5612c0fe13d53e12c24e42147a8908580e0e8803800000]
  faceRoots := #[
    0x88401e0e06830160a048200e06028100602, 0x128904622108803e1e0e870361a0a8502612,
    0x1c8e06e361a8d06632168b0562a148a04e26, 0x281389a4c25928884321104803f1f0f0763a,
    0x3419cca6431988b65a2c960ae562a950a651, 0x4220d02803f1f0f67a391c4e06f371b4d669,
    0x572ad54a04da6530964aa51269244a1d0c85, 0x6fb399acb653218ec4612d968b3592c560af,
    0x9348e271287435f6f97c3d9e6f272b89c2e0, 0x183b6daaa541a04ea5328]

private theorem atlas23_ok :
    valid (F := 153) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 23) atlas23 :=
  by decide +kernel

theorem faces23 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 23),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 153 :=
  of_valid (by decide) _ _ atlas23_ok

theorem near23 : Near 23 :=
  near_of_valid (by decide) _ _ 28 atlas23_ok (by decide) (by decide)

private def atlas25 : Atlas where
  entryWidth := 24
  rootWidth := 9
  entries := #[
    0x484ae0453ca0406ca03ef2503b09f037e08033ca803022a02edbd02b3bc02794802295701f8a701c86a01a55701749d0115f100d99600ae98009211003b4d0000a5000000000000,
    0x9179a08d37c08bcdc089717083c870826a307f6f307be1b0768f407409107057d06de390686fd066d46061dc505f43705b5f4058bdc055b26052f0a04fec3049ff5000000000000000000,
    0xd5e9c0d1c770cf44e0cc5cc0c7d8d0c31ba0c238d0bde110b92de0b68690b297c0b0d870ab7920ab13c0a54af0a33330a07c309d8b04c6d78098945093c7f00000000000000000028fc36,
    0x111fc55123a610cf4310ac82107d2110596a101f8b0fe33e0fb6ec0f597b0f3f1f0efd8b0eba460e8ee10e48f40e2b860e0cc14ca0bf0db5600d6e820000000000000000002e1e0c27157f,
    0x1481d514472f141bb013cb844ce51e5134b213a51a135897132c4912fc6412b96d127f8d55c8bb1274b71222a411e62f11cb7711911011363200000000000000000030dee32cec5e29a9e6,
    0x1772ac55e38817358216e93c16dcce1676b616703216325215f51515b5eb1596b45182db4d04df155e2f59d8dd15221f14d8bb14919b0000000000000000003417c8319b4f2ee9092a3552,
    0x1a3e641a253319ea3f199f911989745d9ae01955a019123418f5ff51c9a518be93187ab1184bcc5a0e821802b017d4f7178208000000000000000000387b284d4451308bbc2d4baa2640b0,
    0x5dce261c94211c57cc4d92681c3e196109d91bf9ae1bbf9b1b936a1b56e552043d1b2b0b1b0ac45627f01aba741a71bb0000000000000000003cf77f3a5d4e350c4632ecc32c4380268efb,
    0x63f76c6144741e747e1e43cc5239f51e2934563ddf1ddd5c1db4cf4dcaa01d8fdfaa71451d3a361d00031cc0290000000000000000003f0dcb5a5a443aa1b8367da13302dc2c795528e14b,
    0x61690464173066d6645e56d75a83be2018791fcd291fab551f586f1f2f144dfdd6569d0c1ef4221ea41e0000000000000000005248a34004f53c14133901bc36dc38321f4d2f438a28a90a,
    0x21717b4e116e5abe532149fe20f55a20d23e694c6064542e672e465e8f042098a3206a1f201bbb00000000000000000052a5654244b656b3163d2faf396fc533bac3315e1c2ce4e7295e21,
    0x22d0f76b2b0552cc6b6971082278a32263a62231ce4e582c21e45e21bb1061a13e5ad93300000000000000000046415844bd72425ad35ea4eb3c4c4956e3df33d5ae2fe08f2d77bc293963,
    0x238f9923632f233e6122ec5d6c947b573e336b4366699a824e9c9a648776673a8d00000000000000000052fd4b5d0253447b6a5b11563f68493ccdd23a50ea3586aa2f99862f214626f823,
    0x574a722429726ccc9c5b582c64c20b67926523fd9e5f01b68455c323ad390000000000000000004846bf470bfa4eb4ef44259241d1c84044853c005b53441534c09330475f2b69c92a01f1,
    0x6d135a25027f24c58624951d69dc6f245cc761dbd95ba3c864eb8e00000000000000000049450f48b4d057ae945f30114f03214112e4534dd83b79c139a58e375c5531ee5d2ba97727ca75,
    0x700d6b6e053625b2676b98dd5f65dd256bea67d6c02525350000000000000000006200795bcd4b53971d47814a460df844408f42163c3e6c2e57babe3862a6371a334f22cf2b8735277ea7,
    0x53b9466a19795e0e706e42306ba9eb5c168525c65300000000000000000058150c67ecc64993414f6c1d5f8cde623b0d65486940e93d3ee6793d51fc3a02b9365686328aec2e650c286974,
    0x719b845c3b296560d0541d592603296bd84e000000000000000000682c425fd1366a54098351ce627a734f931e58214e43866142d7ae3e27b53d91aa38ce57356e373297352e5d9d2824fe,
    0x723a545fe9ab704f4558743e629ca70000000000000000005c699d6c39fc4b23aa6e6e3465bd8b48e39f686e1d45368443136541a0d23fc7af3b99cb4fc403543d1a302ed92eb3302a6ffb,
    0x6eb76671c28f4ff4ce70ac2a0000000000000000005483e0589dc16a6c864aeb7a6d3a6e62eac36c6ae147b00145d33d5c9586415eb03ffd763adaa637951b35c8af30f9db2b31962aa0fa,
    0x5ccb396d57b5725a2e00000000000000000065e97958c27354a39d4bf3156ee5c750518c49b321689c8646543145876d43ab26632a463eb0b43c93283943ab3450163338aa2bf2d826c9a4,
    0x6f3dc270e1e700000000000000000065fd0a54ecd4a97f69602b936da0fa4a7fc54a7b336aa23d480989635b1e455681433345591a41407300507b11381bbc354708324dc32deaa9275ed4,
    0x68b27300000000000000000071fac77134dc50a9774c34d0639a8d5d36ad6f897e4a27bb606ff26afa0a4693b06632b9595c3740a2623f300355229837f5573485dc339cd32ca7c229dd42,
    0x709b025965fa50fa0a716d076900946fae124bbaaa4ad565668aab553fe447f10747246744fe3b43d26c609e583e0f293aff5439d1973603592fa8462ae0e727de21,
    0x59bb6a66b1b26fe8a56dc59b6f031b63d7a14bf7904b7fe25d6c594a053a491b82486b8646c23c5597bd60d67442a6b63dcabc3b5c4237b9da369ff13140c72d88df000000]
  faceRoots := #[
    0x88401e0e06830160a048200e06028100602, 0x128904622108803e1e0e8702e160a8502612,
    0x1d0e46e36188c05e2e168b0562a148a04e26, 0x25124904723114884321104803f1f0f4783b,
    0x3017cbc5d2e16cb4592c15cac552a14ca250, 0x3d1e4ec753a1cce471379b8da6c359a8c661,
    0x4aa4d24914823d1c8d4622d108642a10f87b, 0x5cae15cad562ad54a853a9948a3512813e9e,
    0x6db65b0d66a34da4c662b0d82c05faf978bb, 0x8943e1d0d8441e0cf479bc9e2f076bb1bcdd,
    0xba5cee35cabd528943a15065727934964722, 0x37ba2c6e2b1175]

private theorem atlas25_ok :
    valid (F := 182) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 25) atlas25 :=
  by decide +kernel

theorem faces25 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 25),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 182 :=
  of_valid (by decide) _ _ atlas25_ok

theorem near25 : Near 25 :=
  near_of_valid (by decide) _ _ 35 atlas25_ok (by decide) (by decide)

private def atlas26 : Atlas where
  entryWidth := 24
  rootWidth := 10
  entries := #[
    0x55b9d0513ab04e99d04889d04537804200003fe7a03b8e7038c9d031a5402ed4402a4e50290ba02496601f73801e23d01790d014d0a01212200ec000094ad005ee3000196000000000000,
    0xacd330aa4460a62250a0a3209dfb4098727094401090f7608fd3208bc7f086d540823150800d807b0500792cb073a0206effe06bafe066f3706541b0628cd05d62f0576d7000000000000000000,
    0xfd9de0f7d870f5a520f15e00ebe640eb35b0e4fc20e324f0dc5dc0da7c80d82a30d36628dbcdc0cf6220ca8ef0c85b50c249b0bf5d90bd6640b6abb0b36310aeb9600000000000000000032a725,
    0x142e4d5ec0de14248013c891137dea135a7c6418d1132f4a12c99312a3071255bf12331f11dfdb1195db117aaa1142a210e6ef10ccce107d5810481a0fe7bf000000000000000000355f2d308106,
    0x1865cb1814b117f42417a357644aee175604170f5e16ca2e69662b16b246165c0916313215f07115a0b8157eb61523ee14f9ca14d0565f1aa91469130000000000000000003dc3853a1557346b61,
    0x6e6c3f699da51c2ff21bfadf1b8f9c1b6efd1b42d51ae56e1ac6711a5cf81a41b01a16f019b9b0198db3194a3518ed675f325618dba61870b60000000000000000006477e33b5dce36b1b933163d,
    0x1f3b2b1edbaa1ed5a81e8e7269ecc91e2fe71e0d757308b11dccac1d7e9e1d34d21d032464af485f898b6e96811ccb5e1cac361c3deb000000000000000000472970427a433d1a3b390cd7342400,
    0x22625622088221b44721828621400164f93c2125f520d78e2092106ef8396a1f05206841200ea51fd7491fc8c776f9921f535100000000000000000049335647a0665fcb8c3d4c7b38a0662fe233,
    0x2476107aaaf677211c2423a373305560030923ec236f3f7d23b5642380f22333d422fc296a78bc651e2b22d9de2268ef0000000000000000004dd89648a49745e3f14086323bfc67393f1c320082,
    0x26982e2665b17df56e2611dc25c76625a38e255dc07afa2525348b60181b6f6f13655d9b736d1324fd12248abf0000000000000000004eff1d4dae366a8ddc469a854222d53df863384e6a2ff232,
    0x6af24a80f0a7284e74280ae227a890278e6427318b26efde26ba4d776b0c65c1f56077237b31a9738a0d0000000000000000006fa13e5140054cb55d47be524601284161bc3e99bf37090333a50e,
    0x29ce1329bfee29742573d41529351177bf9d28f56c812d6b60c3b582f8fb28add66fd0b22856900000000000000000007e00026b1f2a516a634c7dc565f6c24557ca3f6dde3d967e38313b34a841,
    0x2b3f232b27cd83629d7e3cb07005852aed7674209660e0d02ab30c2a4f212a2d3b6b3c3500000000000000000066263a559d1377f6fb5077184d3702497aba4474474370633e2d56360086304186,
    0x783bb574654366507d706f307e7eb22c3f552c13532bde312b86de86e2025e6c7f00000000000000000058df7c55fb5c54a1a2610da650f60b4c01254a3939443f6241b6643b165f35746b33c22e,
    0x2d2db72d10186b9361668a932cb1c37eb62c616cbc2c9924816f6c7b5e8e00000000000000000059cf0474af2b70a14a550387532fff7850d64d5c244b04e347639b40b8703c242736284831475b,
    0x66df172da44888986a2d5cb06199b06bea71818f14870c4474b9bf00000000000000000070ce2e78b5317bab22577ad755c9fd534fff4ff2944e22934ab2d8463e03402eef3b0e5e367ce52f51f3,
    0x81cbd8671e812e357f6bff9078f1ed710af72df12b88a8460000000000000000005bcf6a5b73375a690c57a41b7c0cc953d57a74fe7950547d4c60a648528546bfac3fb54a61ce7e39966630f2b0,
    0x7c1cb38392172e4b0b621317822d838a0cda78ff140000000000000000007f001a8914848550885a1e9667509a569763714faa52447d50c11b6c39bd4b39d945948c42d4233a2d8e39c89f31745c,
    0x2ee9107f4cb8716a0e8a24a18582b92e82470000000000000000008ae8205c95e35c2f20794e58598ce457d3d67562cd67a7c451e2696c90e04be402624d3543d01e3fd7bb3f08c938efad31ae7d,
    0x8a7bbc8c3f926289e779aab7873bc000000000000000000085c9f17f71ba758fa4825a6483d97b7c76686cab45571113555d7552717467ba4a4e748a49ff0444f0934338a73ea9a334bb3532283b,
    0x83f3d22f35c88d0b2385cf4c00000000000000000068098989568d8abdbd79ca607cb5cb5ad47e5a6105589aaf62b43a75b9f5538cf64fa06971ce604874ed6cf52941e5f63c934a35c11430a8ae,
    0x8b150a7a26d98778820000000000000000008611435dfff472032a5d790f5cf7c08435e7631b277fcb6d58091d5628676d348e52edba4f68e6683e4449c4d443f7e540eabd3aaf2935029a327ccb,
    0x867d87721d9e0000000000000000005e6c1e847a7b8bc60b8002de76164a82875a7a41335ae4636d8663592c1e56d1a17ce55f68707d4f26cd63480d4a58f844c0f24105463ce7ec37586832e698,
    0x8cb1440000000000000000008c941b87cfa8726cc25dcfe37a6e2f68c25f86b7a05c86508044e35965375860726dd05b542a1b7d0f914eb24b7630b847e8ad6374ee4247eb3c7b723730ba33506a,
    0x8d6d038c1a8389666e6df00c8b740f68ec935d16ef7d66c576951a88296284aa1263de9580844a5447ae51c54650223e4b975f4ada84453fe442ebf83a77a537d4c12f7339,
    0x8ba3a18860dc8d527282c1697d9b8d6e3f495d9b6489a86484decf5bf7655b33b772a6ea80cba457434a54b98b529bd476d7174cfcc948ebe969538d3f2e623bba4e378562000000]
  faceRoots := #[
    0x441003c0e0340c02c0a0240801c060140400c02, 0x942408c220842007c1e0741805c160541404c12,
    0xe4380cc320c4300bc2e0b42c0ac2a0a42809c26, 0x12849120471184511043108400fc3e0f43c0ec3a,
    0x17c5e1745c16c5a1645815c561545414c4d1304b, 0x1e0771d8751d0731c8711c06e19c651906318860,
    0x248912408f2388d2308a224812007f1f87c1ec7a, 0x2c0af2b4ac2acaa298a529099260972589525093,
    0x338cd330cb324c831cc430cc2304bf2d4b42ccb2, 0x3fcfe3f4fb3d8f53a4e638ce1380df378db368cf,
    0x4d9354cd314b52b46d1a4651845d164550340900, 0x67185611815f9665956458d515414c5254851d37,
    0x2207b5e8745b76cd9e]

private theorem atlas26_ok :
    valid (F := 199) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 26) atlas26 :=
  by decide +kernel

theorem faces26 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 26),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 199 :=
  of_valid (by decide) _ _ atlas26_ok

theorem near26 : Near 26 :=
  near_of_valid (by decide) _ _ 38 atlas26_ok (by decide) (by decide)

private def atlas27 : Atlas where
  entryWidth := 24
  rootWidth := 10
  entries := #[
    0x639ab06214a05a4680574e10521be050a9004b356047cef04196803f1fc03a450035461030bcc02e692028e260250cb01f23601bd730158e4011f12010e4a00bad3004c7e0000d5000000000000,
    0xcce070c62960c34e90bd8910b8afc0b668d0b28f90acecd0a7b360a32d20a042009ddc8095f0b09180608d9bc08b0ed08653c0837c607e66807b314074bb6071de606ea010669b9000000000000000000,
    0x128a4512565e120c7b11d566119a4d1128cf11076410ad7a10656110081f0fd55a0fa9620f43f70f25de0ef0e90ea8b40e3ef60df2620da79372ee0f0d5fcb0d4f0c0cd2570000000000000000003f6d0c,
    0x17ebbb17afe2174bb173130617143416be6e168da8166a96161b4915b0b2158bbf1553d614eecd79566b14baf9147f61141e1013fc0b13bdce13438213097d12b2900000000000000000004619e03ac226,
    0x1cabed1c51501c42721bec9d1bae961b44d71b06b01aba621aad937fbbe77365aa79a9021a480f1a232319c874196a3d1931d619011818d1d31883ec18099b0000000000000000004838514113963b9db5,
    0x20c17a206eae73bded8592fb2049b979f3031ff25d8f37601fb2721f7e8a1f1cad1eba371e7ea21e60631df3677ff2021da69d1d67ae1d57981cd63f0000000000000000004faa294b1aff415dc13e5e2a,
    0x246d7d8b11e0243ed67a263823d2e673fc9d23974c23484e2324ce22bc6522839722442022262121b353217b662151c685ee2b2110c180253a0000000000000000005237f850d2cb496f3443f92b3f25ce,
    0x284e1327e25f8b22f327a9a4274575862fa8270f6426ed032676b4266e912612fc25c91e7bfd7225811625354724e2998fda7e24951800000000000000000058dfc27a53e0744f2d4a287b446b3639968a,
    0x2badc12b6fbe2b00572ae8e18fee6e2ab2a12a366c867f612a0dd829d31429891d295af7808056290df228d6e27476f728527c0000000000000000008b78587a955d53f52f4eb7ac46d9694200533caf7c,
    0x2dbfe974dd872d8f292d3f3a8bb9ef80e6da7af3512d08c79770be2cb9c72c55388698fa93e1622c3fd7902fe92bca160000000000000000006188375ac33e58239c5548a54f5a4a48dadc4593da3eb0db,
    0x8bf0053032299b5b432fd1872f8a822f4c382f23697b2f148125862ee1942eae2590826e86fcb12e6ddd2ded7a000000000000000000623d036037675c914256529c74fce74c8890495e0d45cfc13cf10f,
    0x32351b32023b97ceba31b54b81670631a67a8c64bf7549c9872495312a479eb75030e27f30d1a530550b000000000000000000940c277b736560d46a5d9abf580caf54e1e950f7f346ae9f4367ab3b1a84,
    0x9439aa9815fa33c4028c86f0a0da2c336f6275aa893316ec32f4cc7bda0187632d328aee90b2d80000000000000000009b860365be5f6402af6092b65ba4ad56c79281977f5136b24ae1e94300fa3de37d,
    0xa33e9b9eea93a12cc3342e4875f76b911c3f81caad9bbc118cdc50340dc494a5e7982cbe0000000000000000006aedfd680ec26655b1643909b5486b5d674e591051559e2a4fdd704b9e3c3fd4323da797,
    0x3630a394d64d35b0c335752e87d233352e4ba374b634e18134a2928d31c334557b0000000000000000007c3d99914f8a6858d2822b82762d82614f175a624157647f5638254da2ef472f084296db3eef8b,
    0x7c6e088259223717d198ace436cb5c9c035136ae27a56f9c366d3da3a7ee0000000000000000006d73e99528ee6b9c30766c2b91a20e87ffd85f06245d1d0a572e2c54f3074d47a64b5f80401b913e1c82,
    0x9c6ca4884f8491e679a26fd337651a98cc27954559a7599f7688a80000000000000000006f91f6a14ef19f4b667cdfee829d71655fe663935f6104eb5b160f59db4054646e4e20744a9218444bcf39f1ef,
    0x9924749c974d88a7d2a4030a7d244237cb039f734b958137000000000000000000a6b464a1906e76ec5a6d27bd6a5c1d6872cf669a706514a592363982d39259a1ea53999f505815463c8c426cb53faeac,
    0x83372f381554a591d6a93dde996e77a76acd37ce8a0000000000000000009cca8f701fba6f1a28926965771fa56b4c1595ed5a88e6738d511c5e2d4b7d60145a19f65366484dea2e47b24d4510983d358a,
    0x38c32d388fd9a7bd52a5f58d9645b88d7ead0000000000000000007131247d935a77861d6dd1d89fb4c86c0a1c6b8aee99a1b966dc03624b46837b8c5c5b1f88fa5f55b5cd4cec684bf96a41ca283c017a,
    0x9299e2aabbc438e5b083d6b09cfafb000000000000000000a968a3a1e5e18df08a96761a6f033b8977a999d7d36a31386995cf6616bd6466b77dd1fe5c02b677a57e52f432509f5648966b417ffa3c20de,
    0xa24c62a617b17e1659a7edbc000000000000000000aa7a24717e7b89a54a84127670785e6e0276a44d109d4acd8e26ac6973767814756292b65f7dfb5df33357abc1543c804cca2d477c0d406e3f3ab0e7,
    0x3965a0a9be0baa10c200000000000000000089e3e571f05b7e5aa992ef39dbbae78e84b1784a9196c012842ef39a195467580e674e1863b5ac5fea6f5cd5bf569cc35276af4e5f4b47dd1143a39d3c81d4,
    0xa718177e8b13000000000000000000a2b015a845fb723a86a49cd6a018769a6eca6fbea26e9f639dc2686c9bb06ab1bc6909578ec07664e9c75f2e31786cbb8478f6533b774c21e34a4ac7409ec439b322,
    0xabab3a00000000000000000072cbc5a9fc9f9dcaf3a0571fa8989aa66fe970ea0d84e2656e69108edfc26c408296ead0679f527efa2d61bca45e4f9b8a1cdc589b4551c0374f213278e18a44cc283a6c6d,
    0x9e4826ab30a5ab0b82a30e12a4ca6d71645a79313f933393702e189ab8d084f9216cd4dd8a5e637f49ea6576d8634c105eaae05b713ac89b1e518cd24ed9eb48ec054560733b4554,
    0xac0c40ab7222a092f6975430725f4e8546129372389e7895a8e852a500738f8d7d6d7ff38acd6569bf4068df169afa5f62f3a85fb9e95b02065943c652b2967f999e49c1ef4303e0000000]
  faceRoots := #[
    0x441003c0e0340c02c0a0240801c060140400c02, 0x942408c220842007c1e0641805c160541404c12,
    0xd4340cc320c4300bc2e0b42c0ac2a0a42809c26, 0x12849120471184511043108411003f0f83c0ec3a,
    0x1805f1745c16c5a1645815c561404f1384d1304b, 0x1dc761d4741cc721ac6a1a467198651906318861,
    0x2449023c8e2188521083208812007f1f87a1e478, 0x2c0af2b8ad2aca12809d26c99260972589525093,
    0x338cd330ca324c8318bc2e8b82d8b52d0b32c8b1, 0x3b4ec3a8e93a0e7394e4388d7358d434cd1340cf,
    0x47d1e46d1a4350b4290641103400fe3c8f13c0ef, 0x55d5654d43509404f93a4e1374d9274952448d22,
    0x719ad6ada969d946499163d8d6318a5d97057159, 0x26c8d21b869ff7e9e0]

private theorem atlas27_ok :
    valid (F := 215) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 27) atlas27 :=
  by decide +kernel

theorem faces27 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 27),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 215 :=
  of_valid (by decide) _ _ atlas27_ok

theorem near27 : Near 27 :=
  near_of_valid (by decide) _ _ 42 atlas27_ok (by decide) (by decide)

private def atlas29 : Atlas where
  entryWidth := 25
  rootWidth := 10
  entries := #[
    0x441f9020fc100fc35e07649b03a3c401b2fa40cbbe206517902eb47015e2540a82a204dacd02370d8111560076274036b9001a74a00bf6fc04f8840234a800fa57005c9f402764400b77c0033a5800060c000000000000,
    0x110a5c087a3784186382075f20fcab307ccaa03cf4341d85b60eab50070893837eac41aef2a0d4800066e7e83191b81881760bcf6e05c61f82d4f6015a4740a71a205152a827ddb412d4f2092e9d0458020000000000000000000,
    0x18f7310c4a6a060c4ec2f7ffa1772da0ba53f05b54f1607ad41671410b2bf9856f2942abe181537f90a762285247c54e36d41445ed09dc0d84eac0c264fee12d9a4093a5b848d110239b1e115b880000000000000000000566192,
    0xafc1ac10172d87fbce43ef05a1f5a340f6b0487990783c5fa01dfb7d0eb11e074f4d83996ec1c8b5b0e243c86fb0ec36d4bca774150d8bd906b92043510a01a26910cde26065c49832109a0000000000000000000c4135e5b123c,
    0x26edf21354158985f244bc080a7812b12c02909568744980b224b10712147308fc1717087a6239dda5801b508ccb1045eb78226f4f112b3208722044306702150171075288817fd80000000000000000001a62d60bb3c2259c96d,
    0x2cefc216565e29fd0e058695e2bd5c415c5e20ad574455e457570e405ff8368aa9c7854944a29e76f14b1c80a4658451f0a62896e6140a9489f90ad71a24e2766bc138593800000000000000000039470c99858fcc305b25b3d1c,
    0x32148b1900730c5d060626900c74e4a1877f92a15ae060ec6c30329c17e9a12c3079180f502b8e19517cbfb8bd1e805d78ea2e79c9172f180b78c185b41a62d0c6a000000000000000000077eadc37601b1adfde8c8c0ac57f2f6,
    0xc7d1af1bc49c0dc89006d7a88369b981b28778d72c306b0c6a35364a1a7f280d1a8986872283402b367058d0cdf5c9811c5c332c5a545caa0cb3e7c64c8b8000000000000000000172bcbcb1248538eaf09abef34bcd3dc5aac47,
    0x3b774563f7a62e6cf35523108b13199608c138ed20487592623a94781d2f450e796a8734216395b841c70ef8e2d941a7f1d038139b6729aa8dee6400000000000000000002064e14f9dd7a7635273985881a94350c44820585f7f,
    0x3f1b5e713a4d8fb0e9db2b3263ea4a71f195bae824bc7c19fa3dae53549b173511ef07a2a18c17ab81e7e50b212cc87956843c3f051ddd90000000000000000000058d3f520a363500090078e81e38e10899536b4be863458d2ae,
    0x42257d20f3c3905d42c82747e40ce07205935b52a95c8056a0b20da85d2dafb070bad91aa7aceccdf1fe9c936645747f09a0de8c1a00000000000000000008bd1694541d8a1271c0fe2892761ab83804a62a6bec8c2a97c59a1ce,
    0x457c8422a2059132a99645d1e448bdc2214ebb2419f487fcc2a9ee2121bcabaeadd6dc5909e433a3c2163cf33c896c84d07c000000000000000000122c7f6d52a6e44f7ca308a324f6233879f945378c8c1a3f770c03f3c553306,
    0xcf4331242b0591f98448f5bb6defbd85d8174b8b97b1b45e16474e616abe5191bf5588ced5e462ab0552d3a916f83c0000000000000000003254811650e968b4075438f8a2106244fa67d07999d738aabd9a123e0c19bca53f3e4,
    0xd5a7412536a49297f49d2cf764a03b7596e5d39917ed5524ace386f124d93433f0d1892ac3e48e9d22434f90000000000000000000613059a4e2fa120ed90c9aab54402b62025920fb683476f0ac36a7e61b0de70c4f32c5380d2,
    0x4c9f495dbe36b0abdcd9427d64c2568558c81bb28ef09799cacfe0e059a7d112e702896c1904abf060000000000000000000da4cac4b9869b7d5209ac3b0e8d9a9b431df52119140f6f63275032c3850561a30a98c7da7e58b504,
    0xc2ea9e77bb3fba698649d1d724e59f46b2fa59370bedcd305c4d9230268dd7b7f52c8997f820000000000000000001c797debbb77e59cda1a5627952424d6d07e9243e517aad5dfcf585427940fe39994f1affec8b9138456f251,
    0xdab9055a0a5b13f0f3ddfb8d2ecf28727d7f5ba7acb49ebca8f1b241700b2a93b02b80000000000000000002eff23d9500a2d098e04bee07b0d1a5521db18abb6c0442a3d2168e0cf6655c77710a36f0489965820c60df45bff17,
    0xed794178f9f938fe7498710aef02e767030f3bcf0d18a2250250a71f280b2500000000000000000006d8a88aaf9319a252d8b46d855e25ae24fe1e51e7c868ea861445843214b48cfcdf9475419d36662a9939194c6bf765b822a,
    0xf259c776ef87bd6997579906051cabd28be3e345ac20a246eae08c9e0000000000000000000ca9de350c2dd30fed6db6e88a9acf364c646d2d2a23958b5ea8c26f8453301203e360f8b5727a3b10371ffb99d8a40ba83e65a4ce3,
    0xea71cd56568d3c1e83dee6e72d6cef6657e8ab10d9c1e7cee4000000000000000000148f8a6dba58f50966d383d6cd3ad5189b1e8a4c318025547712561048c902f44cb6a2084f3169c760bcfcd0363d0a19bb068bfa7bc55f1d1,
    0xf7411e293c94b857b7dae55e8bd3e887a40e99485c300000000000000000003b84e71b7ceaee455dc510e8227909853b451cc4b6924bdf25ab43e7d1fdfb28d4eff456c9db2e023cf9181278c71f5ab047c0ea20cbd4a5856a9f2,
    0xe1ce896e268ab2eacc5ec6da8f298407bf46000000000000000000007be588a94b839a3879ca326e5505975baa6521ce2350d75258724d6ca4d5a8589d636b5c6764348cea13ba9100c150ad516c39c4091ada13cba1348574144,
    0xf90a1b68f0b2372f350a669b052c1cd0000000000000000000cc00b17a66ad2b624c1c447faa35875503395a7f43456bdba09975854b5323a4b8d951f89f2bdc87862b25ba04c334fba3a2759a7f387ffd99addc4c7151c54cd10,
    0xbdfd0262e39c3e1b091c9c62c0000000000000000001ece40ceb025f6e7563292c391cf0956b6641f50771335e77813c24aa9b53334c79df34a0959986a7c8d16f256f0f8a0b8c40ff9258777afe36dae819e5d00bf522e577c86,
    0xe7dd5f7ce611b4a23840000000000000000003cc890df1aa8ca60a6b78525fbd4b2c56d37e0eb61a172c069a7d9d9139286299a0736eb08b2548f6e6bde148b994b5f2e23a0cc9498bbc8873d48057185d9a7df50bbbfc8541eaa,
    0xfa00ad73f1fa0000000000000000000698cb62dbc5a57d5cdaf546ea7744f4b76f41147953aa2a680664a3f27fa0f138978c9bd0374af89f35f8be1236606c67548430058a0df8115d7c207684103832ad9a5262cbdc0fc55aca1,
    0xe58de60000000000000000000e849c4775a4fbdab475b0c600f1219775e8aa293d8455db726a246ed6367032dded293a2284cd04334b358bb77d3cd20fb388e0719449d5aafc29b8fe5d3c784a3237b40b19938c8c985fa54743f,
    0x1dddf72f9661478b9d9a993c518e18dade615c744902bafd5d9b1a578af7c845fb67a27b0a69381a949a349366a2f12520af1a6a2888ee889447e1badf35e4fd2e9e74897439296e1a01c7cc17ab05917c5,
    0x2e0a5b5e6c7e58917da763fb329a92a9a739a6a5a0c9731774b36d64147e45ed917b274755da7bf7c17f84ae99ec1c4b8cd6250c1e924ea728e354a43ab8b209709cf7c21c744e3c37baa49aacdc8b82d72000000]
  faceRoots := #[
    0x441003c0e0340c02c0a0240801c060140400c02, 0x942408c220842006c1a0641805c160541404c12,
    0xd4340cc320c4300bc2e0b42c0ac2a0a42809c26, 0x12849120461144410c42104400fc3e0e4380dc36,
    0x1805f1785d170561545414c52144501384d1304b, 0x1c4701bc6e1b46c1ac6a1a46819c661946418861,
    0x228892208721884208812007f1f87d1f07b1e872, 0x28ca2284a027c9e2749c26c992609023c8e2348b,
    0x304bd2f0bb2e8b92e0b72d8ad2b0aa2a4a829ca6, 0x37cde374dc36cd935cd5350ca324c831cc530cc2,
    0x3f0fb3e8f93e0f73d8f43c8e6394e438ce2384e0, 0x4c52f4851f4751c469194591444911441043f8fd,
    0x5695955d565515253d4e5313e4f53c4ed3a4e537, 0x651936458c62989621775d9755c16e5b56c5a95b,
    0x7a9e7795e2731cb725c7719c46c9ae6ada869da6, 0xa5e9697e5a88a2187e0280600]

private theorem atlas29_ok :
    valid (F := 250) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 29) atlas29 :=
  by decide +kernel

theorem faces29 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 29),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 250 :=
  of_valid (by decide) _ _ atlas29_ok

theorem near29 : Near 29 :=
  near_of_valid (by decide) _ _ 50 atlas29_ok (by decide) (by decide)

private def atlas30 : Atlas where
  entryWidth := 25
  rootWidth := 10
  entries := #[
    0x9c64a04b650024164411c5d4082d54040a5181e43780e73e606e286032e1381926680b394e056d2e028b0b01313a0083a8404044b01cfae80cc6500568420290120103ae806bd540265da00fef20038948000ba4000000000000,
    0x27604c1388f209991904a9af024ac7a1216e308e21e04535e42211821085ef07ff1683f99301e94ac0ee42f074fcb83974681bd7660d74e906ab0d832bbe818c2b40be46d05d6f382dbcd015f7480a829c0501ef8000000000000000000,
    0x3a7b0c1ccb090e25d506f8dbc377760c7bed70d944d06c312034f60419f9960cebe80654a34326774189e820c2abf8602f5c2ec87c171ec70b6a61059b7ec2bd72615b4040aa6fe8546ac428ebb214083100000000000000000006c8e86,
    0x4b0ea225586f126b6e8922698488d1823c95211a2dc88bc42445362022765f10e3cf0863004426ba420c5711049fd880fd683f2bd21f6c900f848a87a0b003c6308d1b74b0f00438765e898fb5e40000000000000000000e1eaac6a116b,
    0x5b1cdc2ce6f91653c70b1ef44580c9a2b827e15a5428ab4e3454b8badb8ca41509858a686545278c02902f264358f0a225f85024c427fd6c13c52f09ce87da464c626b64a13399a8974ea00000000000000000001f29788ed461a69258f,
    0x69f89a3467321a191137002a0678ef2333e48198bfeb490fb0658362321f551905e50c55aec624f8830d8c71841de8c020945f6e822f2d701779b38b9d4b1917ed42e548b16cec9800000000000000000041e84e1e70ac0e8370c64477b,
    0x767b303ac8c91d21708e7bc21ca3026399ae11cb2f3b71fc9c71cc94c91ae81c332e34ad1d0709b2237d4c41bcde00dc6829dab94636db2d1b307f0d725c86b2ba235070f00000000000000000008ff25d419ca6a03c0b0eb527c6af2b6,
    0x817cb84055ee2011830fddd25db8c023f2e7f1f6e800f9cc319355ece5299f1f1a23bd55d207bb0363d66551e6e658f2b905a618b03c3ee61dea72373b0a476abe600000000000000000012b65388b29374204871f99330ec02766d5e2b,
    0x8bf3124566a4772ce0914b8a489cb2c448f4e9b99e011019ec876032432abf7ad9593271cc085ce664299982104bf106f1e882e500412caf6eaad43f20a0800000000000000000026c0aa1314f4a8f739f4271979e967acdbc1ea6847da,
    0x9685dcfd19c5255dbcb28a65494c0fe49d98e24c9cc9255e6891dc7102fa91244924920f8208f49484739736a04b811c6c2c8d32084621a8a4a18b800000000000000000051dabf272dd79baf1709155bf4232459ececfcdce96664f40c,
    0x9ed1f2f62dc027843293b63b09d03a84e30a626c471135bfadcc54a64cfc207eac81932e6a1a8834acaa491260d2d92f998096b12eee6b410000000000000000000dddb2e50b9d826383cd2663f88ec72e4372909e41228e585026aa1b8,
    0xa63842e693c22963aa14984b5ecb6eb03720a6581c6bf6dfeca49d5651a7a828ad04396250ca20ac650c6b06f2958140e4109f74ca00000000000000000015d5d68a839b677884826af11929b7e68cd31f6a656b1e5f0dce98faa68c68d,
    0x1ded0c903a6c12b3177353e2121131230dde9f2ad81b155aafcaa41b054ba112a1bd49500068a733eadecdc57f0629b2cc52c0000000000000000003db67d95683a0a9b28f5113d639acd952e6bc48af0dd4475492011ca8e635186b8d9c,
    0x1ce0f80efb2432c3b231601794afa8de577fce86ff2095c2fc211fcf6d54cd02b476d45db74597c92af73c7889613000000000000000000005af7022cc78f5bdd3e6a7de2551a428a78a4792f30ec89be884382759f727f4deb32c6c4109,
    0x1bec2d65a35716ad25f167d76226a4dcf003288490d443a7218b334105949ab8bf465c1040e9ef21ae58a10c0000000000000000000b9d5167f5a89aca453558bdd8cbf62752364426ee65dcf44ee8d67144311bc9fd7bccee3cce677f30,
    0xba1fe0df99b52e456b4123b75ac7eca5c290f2dec0696d38f1efd1830995b289d36c16cccbcb4f8aa000000000000000000176225cb80ea8662c412bcbba55806a2fed83c74027826982512d91a68e76284401189e99298e098d6648a67,
    0x2096405180bf07c2e5697c8e50bdd55c5e68f8901503978a86dc061d05d774c8504d09744f540000000000000000003fcb27d75b15b0ef0d478310a359de89d0c79ca8e9cb513a91a79b049270cf2cccc8f4460239ebefa4e7b82866d9b4,
    0xc0a49b22360a2ffb10c3d06c5ff08f25f8a018c31ea4299429e188ed1b383f6685e98000000000000000000605b612f4e30d769304d700d27c41b6c1586dd5b8534e8aa285103ce273a33d275a66e077354424501fa6680e15dd867d73d,
    0x24522e913f0a8706cce9828d719ae3a0e8f3f06b9e423e44e0e374341248f480000000000000000000c2519687d5a1bc5524d784782b8a60159cbaeac6ce615a1e0ea925b8503ea0a7736552348388e59f840f2151fbf114de1f4e660319,
    0xc394226175d07ff532183411632043ce1583d74aeb53c5b50b03409e00000000000000000020b2ce4d7a9868de2674408ae5774a3ab987555a159cabf6d71599130a657257caeafa66601d23dbfe904dec66f833a0260b0ef4f2c697a01,
    0x24a0dbb0aee288c9d29c51bcecc4b5c2f9ca5030fbf5c81ebac0000000000000000004709d1187236cc0edb95fa9643a672f1c37522b750a05b1fbfb3975995a729aa617d64f8e8ca75d5d1b01f1490efae40b7d21e04684e37be66572aa,
    0x1f41a5d1de6997512e8c2d185a393d8c63233e315240800000000000000000088186d3c80372424038c20b16601f73af718163386ccb7c84d6c41c1ac8c8b60084aea552b870f26033a56552834be8d2b2c412c099f1455ceb12ea65ab04,
    0xc6d91ad8bbb6678851c74676e4ab683149ceb000000000000000000122fae0626c4244311adc495791e52e379352e2f401a616d989061fa85b4bb63a96a5955a21ca6969351927c26814212a91ea8df3c9449dc81e28814dd684c6d930b,
    0x1a702352a57ed8aa81ac8d751252c3680000000000000000001b24a9510eb2b8e9af5b8b4136016ca70657dc7d4b262f22fb1d580f6cf5a7f5a58893cb5d7d54738ca58b19520dc627b64bd2ff6428fdd2442c61b9ff5a38e7245a672e3a,
    0x255a60b26ec1891d8d1bac538800000000000000000041a4e724c0803012a5162cb5a455871e22da84c308858f7184af7ebc19fd53efad58385e5d3ac3abb953fbc2f2f6f34fc1ae36602a92c00188c46444291571f68ca8edcbe8640819,
    0x253cebd11fd5d860abe800000000000000000079b58031d0eaa2b8880c5ce5b629d9bc989c323e8ac8c1af8275d7c1b8bf829f6a12eb8b09e5aa27dabdc7555d47eca4a6576cee0126ffff52589a68a211140a46db406148e4dbf269c776,
    0x2502706d0621d0000000000000000001267b6f71cfe3ca21e9a42a9b919f4a08fd2304061745d7ba7f0c89905fd3a2c58e1360e5caab947e15b7d132c2917956addca754e6506e29bcf43c930c954da3e7443b3b69e1ed04e2a8b8665b1e,
    0x22cef220000000000000000002248e4cda81497db658469f6ca47ccc3277fbd7a19ab47faa71884b44ec3fab5fe70ec7699a603c964e3d0fe5ad3cd2c50bee0f1386a898c2688570a71447d28ba868a8aa34326e91f48410e3ecc86b785f,
    0x3ef203a51c61721e88d83e2c1b45ed658d032ef46f1c72260ac33859986b23f02471b5f416036c61f97482c4ecbab95a3391ac0b2455c4a28a6eed64ffbbfa657069243f0c8be3c24159c51f08034ea4dd46ca73e,
    0x93da3c46b1e6255f3a1295a9f813a62bb43cad8e2aaac61be26dbf39311841e48c30ac145c35f6660c203d122dfa370d7c108951502cb96fde9f77efc70da507fcd391bced2cfd6c8bb26141b38e1ee14c8df3c82000000]
  faceRoots := #[
    0x441003c0e0340c02c0a0240801c060140400c02, 0x942408c220841c06c1a0641805c160541404c12,
    0xd4340cc320c4300bc2e0b42c0ac2a0a42809c26, 0x1244811c461144410c42104400ec3a0e4380dc36,
    0x18059160571585514c521445013c4e1344c12c4a, 0x1c4701bc6e1b46c1ac6a1a46819c661946418c61,
    0x224882188521083208801fc7e1dc761d4741cc72, 0x288a12809e2749525093248912408f2388d22c8a,
    0x2f0b32c8b12bcae2b4ab2a8a92a0a7298a5290a3, 0x344d033cce330cb324c7314c430cc2300bf2f8bd,
    0x3f0ef3b8ed3b0ea3a4e8394e3388e1380de374db, 0x4711b4690d4310a425084190541101400ff3f8fd,
    0x5013e4ed3a4e52b4a52749925491234852047d1e, 0x5956457d5e5755b5695855d4951d465154450d42,
    0x6d1a16819f6799c665835fd7e5f57c5ed7a5e567, 0x7e5f87d9f47c9df775da765d8751d3701be6e5b8,
    0x2b1a3a8d9c66f95e569523686e19859fa]

private theorem atlas30_ok :
    valid (F := 269) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 30) atlas30 :=
  by decide +kernel

theorem faces30 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 30),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 269 :=
  of_valid (by decide) _ _ atlas30_ok

theorem near30 : Near 30 :=
  near_of_valid (by decide) _ _ 54 atlas30_ok (by decide) (by decide)

private def atlas32 : Atlas where
  entryWidth := 26
  rootWidth := 10
  entries := #[
    0xcfa890324b600bea2802e2a900b4603029e9bc0a4bb4026b3c40969dd02355ec08771e01f16640745e201bcbf006c15a017bcc805cc76015b128049cb30114354040db000dcf1802d785009c25c02112b005d430011b670035d3800024d0000000000000,
    0x6852d41981f80654d2818d551060343817f97d05d939416c7d6059192015db120562f9815088d05351ac1406d704f5e3013598704ae4f81227630476a24118e30044c9e810b3bc04016bc0f76fb03d08640ebaa40394cfc0dccd4034974c0000000000000000000,
    0x99383025cb6e0952bac252487091c57823d26408eba5422f90508a5774225ccf0876cb4216df9082a4e917641008253981ffa5f07e8b501efbd707aaa801e23ea0764ea01d359b07262cc1c31780704e441b963606b3c241a4b5c0000000000000000000090d5b2,
    0xc623ec3137140c38458305e0f0bedfc5179c150bd492c2ef5be0baa2b02e27a90b55d142d1fc60b208842c29590ae7dcc2b653c0abae352454200a9c7e02a1ee80a5ac9c2900d20a2cb4028499d09e55fc27368a09a1adc000000000000000000028029b8910dda,
    0xf0791c3b8aad0ebdc443a99a2461203d3184570e96424399d7d0e4cd2c3912930e18678382cd60decb3837253f0d9ae84364dc80d6dda8356a700d2ef703451550cefbe0336dec0cc5cc832aa190c88f8124b83400000000000000000000b0679a281b8988e18fb,
    0x115f50444f10b11317c844629610e281c43570d49530b132245a10b668c428f914f761cc4221dc105caa84123a9102eb3c3fed7b0ff38f43f6cf40fb2d5c3e33200f6bf403d5a7f0f4290918901e0f11db800000000000000000002e80bd4a869382962fe4903188,
    0x139dec84e320f136467c4d790b133ac644c59f612ffdcc4b91db12c94b84a874a496f0b13e4064128acb44977e24c951204939be122ff68486af811f89c0473ebd11c7e00466ec3465505c45ca3c00000000000000000000c372812d21550ad96512652254900d69,
    0x525020c56f6561587aa532d45354e32d055d98e1564b0454d9511527800543bd914da9f453136a14a1e545271be146ac09266c3714565b050db4514294c84ff9fa4fb31bc4f6e9813b6eb4000000000000000000032ae76d19b01f2f4efacabd23c28c2cc09566e4,
    0x177d7e45db2c5174798d1a24061720a045c02ea16ebf905b7e4249a40e85afd7e16a754859cdbb1660774593eb8574b33949888d162267c582a3315e38513f306f4ce615857035500000000000000000000d8e3913431f00c5b3302f10eb0aedb0b28e8ddc8d3cbc,
    0x192ad411a641a598d3b864559519085cc6353df528e250631a8f189e8993f786b1883e4461c3381859d895438a4182badc601fe317fac045f63ac49d009c5ee9dc1790b6c000000000000000000037016f4d676e04d04148c2c2592da9858ac9a65279b7b48d7cde,
    0x1a8bb1469f5d749f00d4697ae11a2d8896e65181a287b868074719ebf715d84df19caea166a4f2551a2c0669e8319806ec659a6052b026465733e46b404534204400000000000000000000e606ba3822c514014763441fccc01d8f2ded918afd76c2917e7491fe0d,
    0x1bfa6d15520b14d261355e10ce1bc7ca46ec641501e1ec6e762452c62557571281b7db806da3f04a040bc6cf9da1b2af606c42851ae399c6b2f921a9fefc00000000000000000003bd5dd8e63ec2373478d1b781c32f6878c573172cc73e4a7b11d28d4d4c9476a6,
    0x4d4814c74e39b1d0ca1873fdde1ce0f5872f627554f2a47292d050431c8722378579b310717e5d1c3af80709af44a2b0e8704b0159ca3a175d53c000000000000000000014b5c823beecb8e431e33860d3cd93bb546ed064c3e6aa2cec45ca8ad5f27bc844935665,
    0x1e31aad4c149960745ec7882c41df4ec955fcb11de3f5c76c2631da8c947641fc4d6f17d28e82857b1360758b671d4ed296ea90650511d800000000000000000003ed0ff4f1d22059de384e56290376f924d4961333a1be8c66f9e2e90c3d1c601526e34d08f7942,
    0x1f058d93624525d994d182396c4a630d567d4ea5f0c5407b86a657da3087b2be01ea8de079ffa5532422079a3cb5bdb47c78ff2400000000000000000000ff43893e1f970f52f593a99674e53e71558b2e8d70b173356a1cc1ee134739004ae3afe26411ec94fac3,
    0x1fcdc216004c11f9dd9541dc7253292747e66a6474702977153f1f709d136944d1f608e87cd6e260b15dc7c4b8055a42d400000000000000000004063b0d6fc9075a203ccf3df244a840e0e9afec36e662cd81b5e3400ec4bed55b2d776f0acda962954f2492ee59,
    0x5dce48882de66209f96881aea32058b14811fa06418759872995201aa1c800b3b1fdbc718329775f4057936d85d000000000000000000014d5499581a3212a483855ce2d11ddc13508e1fce355a43800b84d9dbcd33d3dacbe290e2eeae24b1a7f226aa3b096db4a,
    0x211dcb9837173536b2652af02050c31a98c69ac2101efd68bceb478e02557b0b45dfa4bc839ec420bdf0c00000000000000000004238a950767e85f5e568fe93413e6dc78f4a76d3b8bbd4e395c64dd7160d1710232cf7d92c2a9d2e1a9eca6d4c7274867097ab97,
    0x583931190b9c7560e2c19381fa63266e085e38b2151a8c84df6861fb6052b74265c004657d894c000000000000000000010de7a247a7071840d7e5a513ecfd4a973e94d394318745392214e6bb153890f35397edf32264f4c7bbe92eaeca8ab8e00288bbd88bd04f,
    0x62116759a263021f2fa16a04f85e114dc8742c2585630086ff8d2192dbd4ea49a561829c000000000000000000050e71f90e1fca424ebad70a90440abc191f281f3dc5784f11a054dfc16ce8bfae37d8af0d389b93230554c0d5d64ae70c4af9349271c58c96572c,
    0x61245e9446060644b730889b455a883a0882bfc5e384891fa40965017c19a8a240000000000000000000188898a6de30d90c12eb4e2015d5900bd5c39404ffb7b23dea87cf216473bacc64e8136d36bd56d4f488333eee38c4a6c62cbc378af3b2f27516c498a3d8,
    0x4b320b4894ae45f8f51d791d306461701449c6f4e3e149968a0e61325f800000000000000000005aae39511172865157a50d4398426cd4506e31b411cf894fb88647f005d71911d3b0d8f0e4aa4a3879eccd31981334198cc75bcc2c912e8aa41b9269c37c96ef6b,
    0x648a7296b50e8514b1815960ad625264161a0d365d381d2ce02c000000000000000000014fe89144b1d11c4b44143c6a150d1f79634068920701f40eee3cfe331b5c85424f5d3e63a8858ce943cb3848cf8d2015a33018f0c302742d0c4f4aae1f227e19609813ae,
    0x229cdf17ea155228cc888987ea67609fd50588863596f400000000000000000004525f2d97aa0f653a7ed2d682c5e744816bb8f4421da4d39f84656702e4fc02433e58a90f4e79e5891344e7ab41483e040d401c951581b4bf5d7a2d53614b127ae26c444892b627,
    0x22b5e3d2e0823484c0119de67f67119197ee5450000000000000000000189998164ad7417a092063836f172991b615259d0b36ac42a6fa562b0d551811ccfbca16542f2456be0fa3ad47d13a6c52374a8a8d8836e33c4d08c68fab2f2ff34a6b8a82865b7893d69d,
    0x5cbd4458e85bc66d08dc8b53cc58b332c00000000000000000004564eb56c70f0672f9093ad449486501946a875440aff50b76ce5fda50104a60a4084bf97b77853ec1d8cf0b1cf3b55a1151709f4b980d8d5727b3274604bea5282d4e5c8ad7ab4267129c9181f3,
    0x67dfa257ac12e65f88059cce54000000000000000000015a78aa5cd64119e5666654e78d14679f4ec715985b57c628663522141d58d93558117c740328956d1cf14bae0c8f39b083c24ff8e2d1573725730d60acf32996e0c4e2e22e3fa80a60c932922eac8c1c70,
    0x51b71dd8a758263b06bc0000000000000000000618e59963c0d2457afcd988a0c48b603973e5074474ba5105f0d5fff50d5aecb6429be91064aa1403c974fd8ede5eba4e53b94513b299ad2f7c3437b3a14d74f3832083c0c175e02dcf8fcb167ca27837208ce095,
    0x682dbe1a23f2c000000000000000000019fa69281b64f9167ff3602357d8f61a566318255b3cba4499c1d115b4f48d000547387541f490d8b198b54712590077ce3dba7192fe8373b5eae56488c03791988d2a5683378b513c084d2d8f7c0a76ce427d88a88ea511,
    0x67a7998000000000000000000065717b53058306841bc55220804f1c165236c035b643a98b898e5d0247d99720543e3c910c8b5256f22ed05da8940d9dad6508d43d8f688f2c2a13ac671d47a47336b14d4da67ec332793cc20e382e58b20a93177270c568959f16,
    0x18bb9994f3a1320c4d4945b3e354878616802aa974b90754a425d244003667d8456de4ee43b59ad6568d34c3809905364240b6c90fed37c3e0a894f2eefa3bb4d015c44b637e8b48d46df0325e5a0c039b52e36a60aa91db28a7c3c8ebd34,
    0x596c34da217176866b8d7bcd3466f38a19651fc4549e6d81914e63eb68513934b44cdeb153248664cd7653d4c495d5046106c2d161a85d4fc8a623e34a355ce0b63aee868e7732f5230190d52a5d4c590a8bda0f22ed9d9ca999902837a94000000]
  faceRoots := #[
    0x441003c0e0340c02c0a0240801c060140400c02, 0x942408c1e0741c06c1a0641805c160541404c12,
    0xd4340cc320c4300bc2e0b42c0ac2a0a42809c26, 0x1244811c46114440fc3e0f43c0ec3a0e4380dc36,
    0x168591605715855150531445013c4e1344c12c4a, 0x1c06f1b46c1ac6a1a46819c661945f1785d1705b,
    0x220871fc7e1f47c1ec791e0771d8751d0731c871, 0x260972589525093248912408f2388d2308b22889,
    0x2c8b12c0af2b8ad2b0ab2a8a929c9f2789d27099, 0x338cd330cb328c82fcbe2f4bc2ecba2dcb62d0b3,
    0x3a8e937cde374dc36cda364d835cd634cd2340cf, 0x3f8fd3e8f93e0f73d8f53d0f33c8f13bcee3b4ec,
    0x47d1e4751b46919461164551444d1243d0e4350a, 0x5393f4f13b4e9384dd354d1334c5304bd2e4b12b,
    0x5c5705bd6e5b55f5795c56d59561575555254550, 0x6719b669986599464d926417f5ed7a5e1755d172,
    0x759d5751d2741bf6f1bb6e5b86ddb66c9b16799d, 0x8761c86e1a85e16855ff7f5fa7ddf57d1f277dd8,
    0xbf2bea729a9f67a9e27796a599623f8e6348ce1e, 0xcf31fbfefd]

private theorem atlas32_ok :
    valid (F := 308) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 32) atlas32 :=
  by decide +kernel

theorem faces32 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 32),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 308 :=
  of_valid (by decide) _ _ atlas32_ok

theorem near32 : Near 32 :=
  near_of_valid (by decide) _ _ 63 atlas32_ok (by decide) (by decide)

private def atlas34 : Atlas where
  entryWidth := 26
  rootWidth := 10
  entries := #[
    0x10aacd040ca880f93f403bdd2c0e9d1603702800d44740344e580c5d220300dcc0b083b029b77c0a27b00254c300936c3021cb1c0810ae01d516c06ac52018d36c05f528015c7dc0482fe010bc7c03591f00ca30802928500739b00162fe003fd2c00029d0000000000000,
    0x86c8842142f80828b7c1fc2b307d33fc1eb66907916b01e06fb0752c301cdfe2070e3dc1bcebe06c19f81a6a15067099019925b06308c418402206003281742f6059cf7c1624fc055a4fc154b8605267ec14375804e253c12d08d048aa2811c065043d5180000000000000000000,
    0xc68a9c310c580c22fb42ff13f0bc8c9c2ea13a0b8f6202deab90b534d82cc9de0af37902b7eaa0ac3a882a52df0a6a528292d4e8ff405028bd890a0f6d4279ada09c0430265b95098530c255261093916824942d08efd7423735508be61021e96400000000000000000000cb7657,
    0x101800c3f94370fcd8303ed8750f7eb983dc43e0f456483c5a0f0ef59043b6c490ea26143a7e960e7a15438e84b0e2adfd80d1010e0fa8437840c0dba030364f126438b1035dc5d0d4b98034cf720d0cdb43383170cd36c8325dea0c716e0000000000000000000034ed694c317d0,
    0x136fef44d909f133311c4c5b3612ea4044b2a6512ae79849fb781258d8c493ed21228c9848239e11e00e58141d111a6658466d836879024457d9a113f23444e268110640591bb9910df1fc433310109beb841a4ca1050d0040874600000000000000000000ed78dd36c7fb8cf936c,
    0x16a67ac5a2558165c20858da5d6494238587ea115e215da266e415cd30c5687466c722d8560de315556c454f95015251505425a614dc16c52b8ea14a157052021b6063a8c5155031427f38502e1b13f3a6c4f0a3c138d27000000000000000000003e8541cec57a237bf764cd23b5,
    0x19798c0654184193e5c064614318ee5ed824c4118da26c62838c68cb6c8625ca01871e2c60f65664b602460644f17fa74c5fade017b5f2c5e92b31778c445cfffc6c91cd85c7a6a17178205bca1316c4691c063ca00000000000000000001044ef83e3bcd4f06727379b4bcc40772,
    0x1c39be4706c2b1bfcbcc6f898e7042b9c6e858a1b80d846d829c1b487ec6c51b31af3ab86b7353739ddc5a399fe1abb271935afd6ccb5c06a9be81a7853069702b1a2c070680f1a19d832466fcec1990aa000000000000000000004475a0509e39560c4bc4e6f9663825270c816df,
    0x1ee0fa87aef1073bd7507a57551e6608479038860d7ec878b7321df54b1a3fd5b1dd45f476d0811d989f076015e1d4798c74d29c1d07739c1c4051cda1c8730e9b1c9ad6c7236aa6cf0a1c7132c3000000000000000000011f677c4639bad00c24c6503e64ecd632354faecca9455,
    0x20fa7e483a252650bca9daac4b20bcb0c82aab4207d44481955a203dde4803afb1fe9be47f2ffd1fa6d087e2dfc1f620c47d0f9f1f1e7b1a4a4811ef36edcf549870a06c5b43c667987c9000000000000000000004bbdf8d83be964489f910b5a953eff448e777f4385a4a4cfe044,
    0x22e22a08b45666d345bc8aac5b2283851a5427a226438584658d224a4addb33c8220e049c2e99221f86cde72e0a7405b888726ad21bcf7c8679477c4a85485a194214b07c84576f0000000000000000000194c43d4a172c1214fea44dd9550d66f63de946cef33d63767520c6ad72,
    0x24be9e9b546db70dc41da5c0ea24979a1956fd824713349105c7742f759e74494614f97490948323fc5d88fcd1f23c0f0c8e6a72238501ddbbfc523522488cb02d22ff8d00000000000000000000504538d3b63414990bc921dc00454d7350bbe213cee650e808a4367a098ccff7d,
    0x7c7b09499783a26312d898690f7444ee097e6e525bef19dcca2b6162cbe04a811259f3b8961b60256efb094ed0f698d97c9471e82501ae1b5939924e0df995bc9000000000000000000001e83d024f778ed3ac5314b735491d6d4a469e4cd0a59033d019a8ebc6f9345cc78c8eb75,
    0x7a24b38a0172c27cbcf1969e6461935709ea0b1814e2049e45772769c649d333827274d1f254152717331c3c6c326d4f6c9b14da26af48e0becad266a8cc000000000000000000053d2ee1480bf950259393757ec69be245257f3b45f94090239823ca72d4e94087344f370c20423,
    0x299218ca630c5294b0fa0c74276d9d54a0565b97cc7d10a4e66465c0700a4517429013b8a31f4e28a06cca246d4287644ca10f347a4b160a03b9d00000000000000000001dd095d53f4d81868c9069e6c1539c7e5746b4edc4725c43e4f2508eade3ff6bf4ea6f593580504cb054a,
    0x714f638a9ee3b2a4d238a8bb0e29fae3a133a3c29e0cb19777156da661df3ab4c7ef10620d121377643bca70a4b8682559e9c5cb61be384000000000000000000056aafa5583e8469fb1794bd85a748e4f53191984c1bbe924c60744fd37506f9973f0a9a4ee097936d8f68ceba87,
    0x2b9a5e4ad87df880a1b5ea4d562b4fbe4acaa426607918ac3d152ae5dc8aaf4ed74af099a8c9a92a8f04206113d715aae9ddeb3e0000000000000000000161572157c7eb556998952fd531b75726510e65136321261f8f091bd1f045aa26d01ad633d72968e50cac3699adcce8d33,
    0x2c4282d8847082c0c6ae13afa67d112d5defa1c7f079a4afe468819c050af6a298377580ae9bad6dfb08d98e9725ff75480000000000000000000869464964df17570329559402e54b8895d30d7b4fbc82d3949554a4faad2029e2464aad10940c83cc5b5ce1daab37e4bd8c74722,
    0x81c6eadfd049b7d27c861aa2ee2ce8b3e0e1c802cd54ce20fcac2cb348d9967d8718472a1429872c7e808b12f05000000000000000000016bfae274fe0e5645bf26a3a51988bc7a5419001484b7b50823d9df4fff4a7977d1e4f4446856ad07421140056d8ee7a8134deb68c09f12,
    0x7515c80b5dfda2d4f3fcb4a3316a5f8ca1b803e83ad848b42a957abe379b8619c7d54ec9fd99a1624a334000000000000000000077e608221962871b19b563dd56567ca2956f8e4666d2a54b23954fb25013827e94ae73a523852344037c505c60f3fc2c78e64db537f491cbff55f,
    0x2e24abdf5a4f58530c4e311c832e00be226c5f78881ca4b771de2db06a98a25b52d8a15de01b1900000000000000000001724b705bd64559a7fcc5a43829aa497b83e8369fdcfe9754891d4647ab50d82f138795c49c5ce9b8c06845949fd04383a3e9f3d0e3d048363cff8c17c84,
    0x6aa34d62a005e2ec04e5b990248c7d4da227c7c75694f4ba32732e59ec615538d2e358a400000000000000000007f94af9c756fd8701e65f6116c59eeb020fe93281f4165579bac54464694a18cb5003b0d8a5be44c009ad1de2bb43a7f059b10543e01040f0ab0d34bccb0c95c6a,
    0x7832cdcbc9c852f0659a2e5be48585701f6c16b6ad9770bb89da88c6a25c77fa300000000000000000001d5e46c7ac981e10a6ca7fb33216d1c4466ea7558b1995576c4695488a5535d5c14a53984f5006d32784e4c2dd752057316e8161902aa8c3f59ac4e8c1e7384ef3ccdef0c,
    0x6710db9c86a622f4fe3e3611a37fd5104bd29757b031421c8a9b8e2ca2c00000000000000000005e9b7adba7f7c88ed032086e585bef2ee166b815a1d13565fc6b7dd7e39abcdc85373fc9e19f7e4ee5c9d3547074bb846d235c3444aabbd0652603c757d98b8ef0375d26cc5168c,
    0x875452d9ca23563156aa2ab50f2f9db4dec277c6ec640cbdc259000000000000000000017bedaa7ffc8ea2f54365d26e2e2449095c44179d682905a71cf1c8fae657a043555542c787326d445aee50b1b5d339dfc49d48a91b53576b1af5107fb4e3e1d4d4e44ed1365ca80ca3e6b,
    0x8e61b29ecb37982322c1d6eed88adeeee3700f82fb6b780000000000000000000674a6ce1db9245e444be32a5647deb0fd73488a7258ae96cab595a109e5633f1980307f158b3f2632655546afc16ef7e8dacc6274aa6c99241ebe441d7b10ddc7b3dc2d6ce304ec35cf66cc59527,
    0x8cfaa69e2814a8ec3f5e3a44768ddeb5e3d9ed5000000000000000000021deade8bdcf7d7c3f2f84513a1f89ba95d468ee2bad66892215d6df59c6f19c3d60caf557178e9ed7a14805b64d9dbea250a781d3a5880727ccf11c944c63537c9ad88473f89214e2aefa35f4ad0c4a589,
    0x6f438da3ed20e846104e0966b47b71ba800000000000000000008cb38317ec46978b803d8df08289e324d78b39c85c143e019abf5c0cb2d6d60656b8ab956241fc75eb211ca7abb53b7d15451d544f0e7c13335fc4aebc7d9dfdf145652dd0c381c3ee0c64eb879b3604828c3a3f2,
    0x8f22d51d818ed87a5978bf66ed0000000000000000000202192e8b218b17dc2a37b96fddbd9eaa85eb09976f8055d6ab25ae9bbf7e4c2598e811959c5d2162a9fc56d95755362b3539704545a95672b8a7937188d4b110fd1eff7a67aca690ca0173fb4118e5671a355f85cc29034,
    0x8dee84a12463b8cce98c00000000000000000008fa92edbdd0628a0505a030d095f6b2ee2cf708826ce197744fd78de64971acdd67d0c096b6a5063bec15f9744f5800631560d6d72effa1aef1954ff73e93413b44b9418925c32944486250172853d90058e991f4348e7ccc652f5,
    0x8fd5599af6ff000000000000000000001be4a5b7317779f9f2d179082a6349ab68a2b68a0aabe15e7f11d76674467f84797176795bb45916ad09786128ed663bbd56c19255400fd532059949ac307bc6611d89be84a913751aeb6745c42298fafa73e5db78e5af8a35ab3d4d0e1c8,
    0x89408b800000000000000000008f523c1cc7d7d8c047a6353d4c8637cca3bc4648ea453d7b4f087bea85629502a6fc8c51737ef27648d861f074c793e5e1602cb557a4d4155226d546043949125164015653496c1681903db07eef43b58250348be3d3591cf1b0fc351cda4cc4aad,
    0x190cc0a87f49f6358e838b6aed63c50665fce64629c5878971171a106a46c419a2032c9282bac91d9a643863fb116a7a797c17ad9bf86697954f45fa63b1548d7c5cd24974f2d001358f684b4bca522b07d4606d990851383d4e6f0f0082d372ff38c824a8,
    0x6c4aa1a2627cc7976d017f5e278e1969e2e40b37369e3630dd1f5f27575f0d40c5e5c0a177f0f55d14b15c00dd484b36fa04298482dee31652818574ee3dda880a7ed3a054732c7686fef93219474a2dc9121078d452705904ff473f37c90eab34d36f533c000000]
  faceRoots := #[
    0x441003c0e0340c02c0a0240801c060140400c02, 0x942007c1e0741c06c1a0641805c160541404c12,
    0xd4340cc320c4300bc2e0b42c0ac2a0a42809c26, 0x1244810c42104400fc3e0f43c0ec3a0e4380dc36,
    0x16859160571585414c521445013c4e1344c12c4a, 0x1bc6e1b46c1ac6519063188611805f1785d1705b,
    0x204801fc7e1f47c1ec7a1e4771d8751d0721c470, 0x260972589524c922449023c8e21c862148420c82,
    0x2c4a92a0a7298a5290a3288a12809f2789d26c9a, 0x30cc2300bf2f8bd2f0bb2e8b92e0b62d4b42ccb2,
    0x37cde374dc36cda360d7358d532cca324c8318c5, 0x3ecfa3e4f83dced3b0eb3a8e939ce6390e3388e0,
    0x4690f4390d4310a4250841d0641504404fe3f4fc, 0x4b92d4b12a4a52749925491234892147d1e4751c,
    0x53d4e5354c52d4a5254851d465154450d414c530, 0x5d5745c9715bd6d5ad6959965591625856054d52,
    0x6a9a969d9764d916418c62d8a6258861d8561183, 0x749d173dcd731cb725b86ddb66d1b36bdae6b5ac,
    0x7f1fb7d9f47cdf27c5f07bdee7b1da765d6751d3, 0x962419023d8f23a8e6388d61e8761c86e19849fd,
    0xb0ac1afea6a96a4a82819fe7d9e67898e619725a, 0x3d6db74dd2b2dcab0cc2f06ba6e4b8ee1b26c5]

private theorem atlas34_ok :
    valid (F := 351) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 34) atlas34 :=
  by decide +kernel

theorem faces34 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 34),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 351 :=
  of_valid (by decide) _ _ atlas34_ok

theorem near34 : Near 34 :=
  near_of_valid (by decide) _ _ 72 atlas34_ok (by decide) (by decide)

private def atlas39 : Atlas where
  entryWidth := 27
  rootWidth := 11
  entries := #[
    0xeafa581c9fd50383c6606c73340cfd7a01919de031e27405e9f780b9320016413702b38f8052c57409b649012b12802467ae043716407f87a80f9d2e01d3f260362ef006937480bd000016613a02b5be004b87600920100106c4201be8c80328578056b60009f3480105e7c0170040022cda002907200013b80000000000000,
    0xef15201d47fa83a2dc507220460e2c0c41bf896836a94b06c3a480d4bda019ef69833b97f064cd7a0c85300185f4a830494b05eb3000b7f96c16ed5682cf9c705724160ab37341532e082948bc051d69209ef4d41349ba025d3f4049bbfc090f44811ccdb822a150043b8c0084b3cc0ff61d01f500e03c2ef200000000000000000000,
    0x15f76c02bc9690568aaa0aabb6a15202402a075930c63cd0a67bf21484e5428a8758508f7209f542213c50ac273f6404d4bdd0998edc12e6b5825791b849d6280924de612049e023d860046865608b31a611268242228178438b2908526821079cd020790f04047a707db0300fa92401eb04503c2d060000000000000000000019043c0,
    0x1cb0bd039178a070f6260e18c381bec6c837533206db1f10da4c6c1b05d0835963086acf7a0d2deda1a361e4342d2206727b30cd0a4ecac4a1832cd29064aed60c71d9c18b797430e73f861655d0c18bfc1803ba82f60fb85e31ab0bb085016fc21586a2d005b462b0b5f09416766cc2c4908800000000000000000000d779339947dc2,
    0x230f4d8455d5a08a13ac11268462228b6843de65b49506310d9c062187ad84286e1b0eaa23109977620edfe0415a950821fd610253e6200fbe03fdd3987e80880fac1601f500183de86987b62720f498e01e58ce03c6b81878129d0ee3dde1d852d83ad5638744319656b3b21cd4a34000000000000000000007134f44d444b998cafff,
    0x288fa4c50a77e0a11c42664afa6c3e8e944ff1fb89f734713c376a274b1e84e5ea789bfeca1358074268a0f44cb0a20985c7812fbbc6d2793904b881f8959a0712a7d6acb14dbc4a405d893d0191260fc0245de0848680c0901e4a11f3416d950810473f1a08d5721118c176000000000000000000003ed058475bdd78d66dad991d7ed,
    0x2e403a9c00e2d0b800f716ea6302db1aa05aac678b4a786167c0be2cb710c5947a08b1e6a516177022c053345792878adddef15b6b822b3bab855e93b0aac44515388b82a37d2996d30436606131513dea29eb4e0537681b10149e14c77a0292e48051fe730a2f1c90000000000000000000034aa9073d578687518d60dada4699b7b5a,
    0xcb9d7f466d7a00cd099019900a832d68c865237d8c99b8f1912d82d2e721c63f9a90c758e218d9fb03158489b385b50c462ff1873a1630b9bdc614f70b99157e1838426301391c60009e8beacc217c1f70c4438785e8fef8bc908e177f1da2eb01b05cbfb58000000000000000000010c639aa043d993e18c727701ec4d2e5f018f145d,
    0xe68f9dc7085d20e0879d1bea9203797afdd7ba898ddcfda1bac960371e4fdb3ff858db2e791b5171436529ada64e0a0d8b5a51b0bd0a35bd2e06b316d8d5180d622e63a353155dc06a430d404901a602f83477d6c68b3188d0781f19fc22c339889c000000000000000000008c9fd9d11fca932ef8b33ef289474bfa8cde70e21a10871,
    0xe06627079e90d32f8d311e5c8803c86f14788fa98f076bd7605aa03bd5b947730118ed53a51d95a003b19399cd9024bc6a4bd1d6faec3aa44ac74d7b58e8ad001cfd73639b17947310d00e521bf1c909fc38da295a69b488e2e0331c335860000000000000000000048450488f8592910567db127e863d08bca7445c5cd6c9e19875286,
    0x40cd8608126fe9021dfe20114224019c347faa3d0fe61fc70577503f5190c7e45e50fc40d21f61dd03e7dc49e37ee1b1318fd69ca7883e67b187c31bdbdb40e37633b503e01c49b458a93308cbb1edaf843d906c07a7eb78f3fd67000000000000000000002634f804885b508be8fc9131ff31ffebda3be62167276028db77df99daa59,
    0xf6f9cf088de13110fe46220b90643b874c87570a90d7656627e98643217e885b3053eea20221690024292cfc848f7d908373c7064142ec9b6a5a774271074044663302841c8b6c82fbd639b9cff209f3aeda546e881ee45000000000000000000001e41c61a59ecf5499deaa8dfe9c912ac0aa0e88033dc11467552d1ce096df997d604,
    0x4819efc90137e11f62bc801fbd247851e48ed92f11c5e68237c578f21a10c8d952a119e3af2331af2e7213148c08ff384677d22efcc6da944b88b62fa9156e417ddf6684544ed88a0a41913813b7b94a8e4483d1c00000000000000000000d3f8759353f72a63de3a62995628fbe0fe5c4e76a0197e93d90c587772ddcd8a5701899f31,
    0x100573e496222a12bc6dc254debcf24f865b5ab49129de872519560c58a4860827a61281b5924f8368e13a8a093705839d962024b211e4939ccc9200de92390282455bf8f7663cda844129218a8576546320000000000000000000052bb90ea00e7353bae8e25c754149bea508f1790999bfa6a071f0a3e5201871c2298d92e2a9a33d39,
    0x4e317989c284e13760d16d747acd466595ef61071361b2f26aade2e796881d9e613935200e267e3f44cb2182bb02fd931e8a72628fc500a00589840eec1ed6cf25fc7164ba8b4897035312cce110000000000000000000029f5f4051c93b4e181d9199ef2f265256149bae548c74bbd140afe210990d3c5f4f4c5c8b28e0e42b18b2184,
    0x51741c0a24ec29441916285d8fc5090f7ca093d4c034a2228073bb046cf6da90530b6caf427bdfac04ff3d2c9f850f13e123627acca04f1c4e89de361b86841c275f3204e6d58dda276c80000000000000000000156972abf0951851f74f4f29fc25374da1256536373e248c8b1ec958bde94a0ce7a5669746c73995f8ded0051991cd8,
    0x53bd8718c37b394df6bc873923ce7fa0f4a67b27b356c6583f062252f079ca5ac62b5339517e42eb2f2cc4aca5535f949f93c290cb330b61fb1b6bc97948431b28e4956517738800000000000000000000aec9d4d57de5b38777cb7c094209fa04ed36cdc4266adbb4a82dc08e846390ac95ea09acff3bf9760741aac8d520c21a07fb5,
    0xf303475a9feb69570ffb710d698559d8e0aa9e3a1541c7566dc592fc91b78a9e4ff952b3fd2a3958ac65a438a8a81a9505c60741056b0830fb8a7963cc3a1071823c6b0000000000000000000005825154ad9a89d55a32e2a4a5065268530a043ed5b7249b25f09274a4e18e8bbacf110f11d9fabe053c48ff6729fa6cd3c4e119d4b24,
    0xdbdb13de6689395de3ff88c73c901155fa095f9915cf07287613c0570c9e1f0aac015b8fa8711dc0c568b7118d1091159cd748a519aa562c6761085989576a2f000000000000000000003f3523d6a98ef2ae4411d5761413371e265218c50ed7446534ea0da57d5bd494046e8d2b871122641205495e3e848c6762a578d30c951975321,
    0x5952cfcb201fc355ccd02c7d58458b3a29fa0e1c3b61e4b2c30e4d0f1728229a87216146d16e0b406581aa7217557d95fb9692bc6dc0e853299e6afe4000000000000000000002237ef02d303d45976a00af6f0159c1ab4a9e713f5184c569fd74f1347835a600edd71370248abca75115631a10f2506364d4074f52e4d5af6418bcdf9,
    0x11515989d0f987169e32876e0bd6ce5a992320f65969b41f82759d5089a7058dc8c1168837085f48f6f86d1edc58b4a96818462cdbfd85967bac00000000000000000000b853bf56d7cc2b565b807ea7e9aad20945566a7ea98e9995236838a156f353ae458254dcc54a5f2e8dc372e9094cd2200c1df3ddc92e7583de8db4e3e1a1f64a,
    0x11206c24b78deb3a38cfc7eb607e5b9d3518e21e6430097a6e3ffa516ef798b6e128b39ed1379cb26e5b33f84b5f0d44233fb92d54328000000000000000000005d2f6a8e30407a1e6cb3c05196e594a096ee015ddf12d7a29b6bdb52f6432a0c8365ab7afba60623f48eb87e8d4dbb90f1e5c21274b33cf56c6721cd64df52db19f5087,
    0x11954f6639620b17485677c766eefdb7cf8b9b05cbcf825a2e49f52e32339d9d40d1171ba8a2e13c63122d618b80adfb579062000000000000000000002ee47a480ad93cc7747ba188a71ad2394d590d17eae7222153ca6929a2ac952e82269efb2f53c8a9a3b91cc8497bbee8b115550d7b1ea0ded693c7ffd670ccef0d23c839a436de,
    0x11cc750e18d7ad449d2b92ede8cc5d6e3d23bc02846b1b687c9425315498fe1ecbc5bb9ab512ea863108e62edfb9345000000000000000000001d210cbaeea1605d0979cf4160d56c29b3acc7c0358aae4cafbdcddc68dca3727c9763c0e8aa213b2d3cae62b591e804a1c4a4cee1c2d0d516a1fcece23eb12267206848dd9dd099a63f3,
    0x5e4596cbc173ac5c5e398d7d6851299d0dd23d4c43ea2e47a2f68e5de6ab632e847b8e26f28ab8d9cdcc8b88000000000000000000011d1607179d55b33cb6086b3c52aeea3481f274432d4a47b63e9c55053876958b484a9cbee552ad6dca1d3c9d3950022671ecb480ec488e5ac690b66f79fdf8753e9071c7484338de356c98d742a,
    0x5f4b28e2ed28ab2000568ad8c845f2da95c75db847c30c02f7b4945eb6bc1d2ef914780ef72f3573000000000000000000000896c196bded1c5dd9faec328b2a848c594fc064396cffcead3f7e882bda5caef5011541adaaa698b36e961f6cf676c138d00926243ea4828c44d69656d0a6d1da0467773c254b0717f45cdc923b19400f1,
    0x6047ba23379d2c16581a2fff69eef0e3819f39d997f6de08f204f91301d04bf252146c20b2000000000000000000003f81a17641417af48573d7a43b0b74e07c7cb415b0fed0e56e8275b901fd85850f84af395e603688ca9d71726b66a7ea241cb1d31f1ca5b4c0948a7e348e2547d0b07c81ff1bb13da1df0764f828dcfd4c192f560,
    0x180ced81de60c5375f1ce90302ae60994b64339a3b90f5bf74e33ec60656f9fc69228000000000000000000019f7839afe413a8bcde311004d29f39164b5c87d15d19db905e1c4203c7a62cf6f678681abf095717554dc042a5103e7a612d6a1304d53592b925975e94916a2ec857bd9143d92a0349f83d3e43e7603b08dfbddf19e9225,
    0x6119449f3ea86c0894c7645630509ad3ae2f75e8183abed7f40e8d1b3dad400000000000000000000cfd85223ee5522ffb1b38e9e534be53c8978de764679a0e5cbf1cb0d29f95d3faf6440eefb58d19c6f4e00f55958022a310c077bd51aa1a7399341618a65ddbb6ed8f688ce5addae649820859fc3cd33ac7326e6cd9b1121887bde,
    0xfec623da077aa3913d209148f5315db25e13bf79377c137309116c000000000000000000006bc1fdeef9b5762fefac47a07f85f7adb6be4949604a08341815a4751af42b7f1899919d1d2cd16a858f7866add30b5ea39e8aa65d30514d00ea272db139a35325ae6aa49ff4de8b5a3f50fad12a0f46573c37258730da24da78349958f3f,
    0x10649bd604ff91c68347290f1504e48ab1246cfb1483868000000000000000000000309db2e6109aeec1969e1f46756bbf316b6826d49160f1dd7ab7bfbfbb30b5cf2630d7a1b796ad39f2cebd0f58bfb20ad900cdbc576c29beece516f36ac90fec9362d423aa2a5348502a88ee38c50c28172062b523f274be7149c60e00b2e98fe473,
    0x10d58059bcda2bc9138a98501b1121f4715ea72558000000000000000000023f6e00c4ceede649a836d7f7da620d3a5341e2e88dcf19cbdc269d799fa32f048545d5a898ea9de156e0291bc07e0f726eefaad33f09587326a998a5751b51a0fa64a7d3a0266a5e689b49521e48a9d685107d2c1fc998f3d8125076a4440d804fb18df713,
    0x122dab7dfe79f23c0f4dc8d1fd151d546b40000000000000000000123ec191eb00ee428ef5f8162ca310afa3581c605afdc9535f965b8bd8974193078446073fe5c8e06cde8361a0cba21c36656d5964c74ae1a66155323ebea4ae67565f6e9f5a4b13c3d4b343359649258488bfc59d135b9ba0ae8013e2cd8870c0fd4d7d850186d5ab,
    0x11874a04c3172f429b3548347cac000000000000000000006c0949af09954226d680c7ff32d61022d2c1c4c398042f537acb887adc768e51650d788e1940b45e78b24866b768bc56c94c9b2685e2687ff52afa8f35fe97a12a10b6651922cceb02e3d36eb85a58abb149e25368a76c390f3035a09301d3c98874772a110dc00999965967,
    0xd84b07e4498213d76667000000000000000000003fe05378c5981523af24241378740cce038de03171e9b3b5811937c1b5b706f830b11391de1a23b3d2ef4e245d6ba3cb910ab6156b492d19ea4587e4eafac5339e14769aa08285729b7ea9f92da1382c9fb27972b48614888d6e7290ce361a0c35373f0ec6272c947cd94ef39893419,
    0xf0f26ce277105000000000000000000001862ecac82c23e86ec9e7230a3fdcadbe63ebfc8368a98b6c1152d98078aec0d8c2a5f5dc4affd0042380c5ab286d075cb862ab8aa085ec4da6ad074ff57f1178accbde20e5714aa228ca529b95c9eb6c9937f415a5d7ade6c3f8208c46a89be3e9ea02328f3cb404677968ccd5f64219c6f22,
    0x1200ba88000000000000000000011a89e31b1600e3ad75ee8ed3cf2d1a64398593d830ab1f385676ef18c05d62cf7164379a7181cf39d07317d2283800bd98f018871cb8b8952e16b153d3ec7f52587325ce5a7df19474ef2a369ff51fe024a09e975e2678f37d65034a37ca08ed4a450ea466a0b76f33df754873cee34d4f12599993db,
    0x924dc68df96296225ec045134168e166531ed3ade1602bbc38e12f909b22703a8da18157cabeda27580037d4ca9b02e0edfbb2ec957d72ef6bab80add16b9af33d9edf2592c4eceb97701560557363843e68e13e8a0de8a53b4f75261a34748cd0e88dbd3350e42419f9edb43e6613e735f63cdd1b09991e3ea,
    0x490bbbf6c89c531c5959a4664b14897d968fa9d34dfda79607e340485e48e75de48ec13d6661661db45b4cd388b4a50beaa0a9cc1cb6aed65a28a35606b7c36916d919e2ce7550582f866d220115579fdf3c52e46525ea049eda7a93a589fa55ee2548b18d28f5778509f33c9fb822f3d2c6b476b4a6cd3cdd58000000]
  faceRoots := #[
    0x220400780e01a0300580a0120200380600a01001802, 0x420800f81e03a0700d81a0320600b81602a05009812,
    0x6a0d0198320620c01782e05a0b01582a04a09011822, 0x8a110218420821001f83e07a0f01d83a0720e01b836,
    0xb21602b8560aa1502985209a1302584a09212023846, 0xd21a0338660ca190318620c21802f85e0ba1702d85a,
    0x1001fc3e87c0f61e83a0730e41c43806f0da1b03586a, 0x1222404788e11a2304508911021c4308510820c41081,
    0x15029c530a51482884d89a1322604b89612a25049892, 0x1722dc5b0b51682cc590b11602bc570ad1582ac550a9,
    0x1a4344680cf19c330658ca184304600bf17c2f45d8ba, 0x1c838c710e11c037c6f0dd1b836c6d0d81ae3586a0d3,
    0x2024007f8fe1fa3f07c8f81ee3d47a0f31e43a4740e7, 0x2364688810e21a4308590a2124208390620a41081902,
    0x25c4b49612b2524a09392624848c911212404788e91c, 0x298528a414728c514a21432844d89a9342664c898930,
    0x2d65a8ae95c2b6568ac1572ac550a99522a053ca714d, 0x2fe5f4be17b2f45e4bb1752e85ccb91712e05bcb716d,
    0x34868cd11a1340670cd99832a650c9992308608c0980, 0x39071ce31c53826fcdf1bc3746b0d59aa3526a0d39a6,
    0x3da7acf49e83cc794f21e23a4744e81cf39c734e59ca, 0x4248450820f41c82cfd1f93f07d8fa9f43e67c4f81ef,
    0x4788e91ca3746a8d119a3244087d0f21b43485d0b214, 0x4d098d312614c097d2f25c4b692123a464849051f23d,
    0x528a454728d512a2143a84506a0937a6e4da9b135a6a, 0x5b4b616b2d45a4aed5cab856ead159ab2560abd56296,
    0x650c9191b22616c2984307608c057fafd5f8b896f2dc, 0x746e71bf37b6f2dd9bab736b0d55a834d698d299832c,
    0x8c90fe1dc1c83305a09bf57e2fb9f6bea79cf35e33a4, 0x14b24546a]

private theorem atlas39_ok :
    valid (F := 467) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 39) atlas39 :=
  by decide +kernel

theorem faces39 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 39),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 467 :=
  of_valid (by decide) _ _ atlas39_ok

theorem near39 : Near 39 :=
  near_of_valid (by decide) _ _ 99 atlas39_ok (by decide) (by decide)

private def atlas42 : Atlas where
  entryWidth := 28
  rootWidth := 11
  entries := #[
    0x280e930279e0b026c5240252d830247be702358950222c6b0209aee01fbe4c01f188b01da0f801ce74b01bca4701a8e2501a0f28018bf680176e3b01627880150b000145f670133fb601260460119c9401062af00fb30600e908200cb16300bd58a00b594a00a24bd0096c1c007d30500681b8006004100518e40038a3200310ef00135d700003a600000000000000,
    0x517cfa0509a9504ef86704e0abf04ce38d04c48c204a97bf04a02de048a55c047dbc5047353e046423b0450a30043b0bc042ad5c041bad10407c5903fd6ea03e37a903cff2f03cbb5703b167d03a584703961fd03805ac0375be60367f98034ab80033db8303350130316eef0314a2a02f960c02f36b002db78102c3bae02b16c102aba30028f17e000000000000000000000,
    0x786f7a0771610076187f07566b6073d5570733f190720253070c77106ffa5c06f3b9f06d574506c596d06c104706aeda6069a0eb068c8b00677d54066c0160650c4a478464e064c06406337fb061c7e0060f64f06054b905ebc0005e636205c6b2405bc0e605af8f1059bd020584c5e057563b056d51f05560430548fa20533b0d051e3a90000000000000000000002449882,
    0x9d285c47a1adc09b80d509ae3ab0995a0e098b0f5097af42096d6ed096044e09485760934cac09225b8091a261090d16f08f061c08e21fb08cf1b708c679508b76f4089b966088ebba0881148086b92d085e9fe08541510842795082bb3f0816f4f08033b307fda3c07efee607d187f07c437707ae5c707a771c0795a4a4a1295100000000000000000000026a54c52530816,
    0xbf20670be2efc0bd9b9747ae2ae0bca7500bbb46f0ba91b10b9b7950b839280b6d0e30b6972e0b4a6eb0b3c41c0b2a8d80b1af6d0b0d3d40b02cc20af431d0ad561a0ac646e0ab76700aa90840a9f2210a8aec60a751774a2fdf90a680ea4ca65fb0a5d6380a471ef0a2c3780a239450a182f70a0023509ee63b09d78030000000000000000000002a02c3028885cc24a5bfc,
    0xe0f42b0dff38d0dea4630de86100dd61b60dc0e864a3b7ff0da83ce0da117c0d928d20d826a70d72b110d58d1e0d4a64b0d3cb030d2b2660d131ce0cff8130cee0dc0ce6ef847c2d7f0cd94f40cbffe10cac1dc0ca8a1b0c937c60c808df0c70b4c0c5928a0c4b97b0c3cce10c2665c0c189b80c05c8f4cb26f60000000000000000000002ba99172a0ed6d265898924fda6d,
    0x1000a3a0fef32a0fd5fca0fcd3650fb8dc10fac7f20f8dd010f7ddeb0f7010a0f62fb30f4b17f0f3b1100f32b870f1c55d0f108ca0f05e984cc5d020eec9f00ed4aa20ecaa510ec00694f1288c0eaa0080e9555d0e8d0830e78da247d63a14a4b6fd0e6af760e56b8c516695d0e42b720e373b30e1b5c40000000000000000000002e1aea52c1ae8c29efce127970be2565123,
    0x11d534c11b80dd47e5b9811b1f394cde5bc119dbb91193e804f28ef2117b2ba1172bbb115ebc2115172c11320061126f6d1114345110467c10f0f1c10e584410d280e10c757010ace3010a3a5d4a5a12d1099080516d7b11085f63106b0d31059747104d8311041ef51024a251018ddf100251000000000000000000000031a54962e75de72c421fa28fb77b27e8ecd25fb0a5,
    0x4cf07281382934136d11d13625594f402fe134e11513443711329220132452613098ab12fd4c847ed7ac12e67d012d978f12cc0cf518605e539296012be75155a754312af3831299470128f36512744001260bcd1258c0612440c2122ef32121ecda12194a5120988a11ed19211d8d5500000000000000000000032c08bb30255072e3a6604a7680b2ac289726d6d832646066,
    0x150871a14f608d79759504a7f8c214ed2f214cf74c14c217214adaa914a7939148a93a14874024d03661146cee048082e71460d174f4cadc145331214396a7142a171141e951140541413fb6af519966f13e259313daedf13c182e13bf41b13a45e11390e0c539cecd5785cdd000000000000000000000344af2f32eea9531c30682ec36e12c337802aa3134277729a261d82e,
    0x168ace1167f97a55c274751a57741668df3165b511163ee6c5960675163574216264eb161b16e16005e515f4de115dc2f015d4aaf57a1ccf15c071715adee615a657b4f5392915922da15750d24d13c2d156a2c2155d4ee1550ec8154140d152680253aa462150fb1b0000000000000000000004a8ce5834dc9c032dbb3b316b8a12f452582d79af84817aeb281bc5824bb48a,
    0x51b0aa157ab44c4d1a37a17ff9f917efd235975f19482a32517dc47a17c91ab17bdc4117af05a1798d91177ea601772cd31763dd7174b29917460be173073e17250a94aa798e171201e16fdb5416f382016d623416cc36216bf46053bcc9b16acb52169210300000000000000000000037756d535e70f433c85f631f0a9e4f68ab92d9b5fd2cc51ed2b2f90f2879b6025b91b5,
    0x57bb3654f828361923d5a191a19d5982007190cf1c18f84ed18ebb904d2ee4718da23e18c04f918bb6c853d09a518a917a1891b74482c5a91884aad1877e2f185d8141856ffa184123f5c98490182bb1d51c17401814cba55dd2954ab416818037a8000000000000000000000395d7463886ac3364728d3517a7b3328d382fdcec32f939582c8af2c2a58f5f278a1dd24cffb6,
    0x1a56b821a3f19f4f92e051a31cdc1a2c1e557d579b1a1095c4d40fb31a08b9119fae6219dc55b19c9dfe19bcf1719ae828484bcc15e1728b4ac40485b1c6da199e82d198971819765fe5993a89197233b195c84855ec3a91945ab319320b00000000000000000000003b62c4039a18c1389a7f853ded023542bda51db4c12feb23c2eb15422d64ff529d3cb2274608725c9e93,
    0x1b6105f1b591621b441781b2f0751b1a9c253ea70a5b280f51b0db684ad38461b044d84f9f5ed1af68061ae45ac1ac66631ab8a8a1ab0e7457e48c11aa2e0248546754d4c9b45e31db51a900fe1a7724c5cb2fdd5f891d11a605380000000000000000000003c0b0f959ab57d39cc34e37ed3d936d56533477577339b0533103b182edc6cc2c9703d28e3562268be0125d2889,
    0x1c7174460bf33751e83834fb39ae1c5c7c51c48f751c44b731c2a6c31c1e88d59bad851c0a2844ae83184d6976e53fd63e1bf9eb91bf13491bd31fb1bd0d365cb9e221bc06a21ba87731b90ba057eb02b1b896b41b6ce2c0000000000000000000003db6d183cdf1b95b35d6739d31bd38a31e5362c01834b03a933bbc562ff8efa486534f2d428602a2eb9526f4966240cc34,
    0x1d3cc775cd2db05804d9e1d3051a1d1517861e47e01d105681cf7cff4fb934e1ce480f59cd5d11cd1a7c4afc0241cbd68655f928054165fb5e3ec721caddf44d6e32360d1b675b485c11ca476c1c8f2d71c79b730000000000000000000003e55a683da7bb03c4236c3b9b369487c7683850d01374b7bf3593c9d32164a730a930a2f6eeeb2c6da6b2a878032671271262d056,
    0x1e000081df1c111ddebcd1dd61811dc710a4d7eff459d89141db24d61d9cc911d8fd62488ef91542b0b75cdee9f4fcc9715e498b35fa4ad21d85eb21d6784b1d5a36d5b54d91560e4261d4d3b862f05ff0000000000000000000003f724b73ee8a264b095a03bd29063aed1f739e75c9381a11451f972b34fac56322b66f31445282db1c562d184ba2b405f228a91cd255444d,
    0x1ec9ded1ebc27e1eb1b421ea319d5204a324b11f6a1e87e925434f365622edb5b6ffb81e77fcd630da7d5e628606401dc51e7114a1e5acd760d750a5cefb591e4d7811e356bf1e23ac51e0cc8d00000000000000000000040c715e59ef63e3ea10fc4d8da3d4892d943b16eb138eb3cc5817cda373b1ad350f7454fe7b8730c7ca22e0035d2d76a822afafcf28d35aa2600364,
    0x1f6949f54499ec60ebfcc1f4db275e6a46a1f45ec8620159952217ea5fadb6d56273d24dad12b1f35ab048aa1c159fd2a01f1ceec4b25c791f115ff1efaf501eed2ac1eda5ad640de96000000000000000000000413f90d40d329b3f3660d3ed761f3dc20693c1ee2b3bb5f5539576684ff81423716788343036f32a945831d89362dd9d982d009572954aa3269af5025803a1,
    0x5b7f7cc1ff366a64214a21fda1c2581d6641fc8edf5d053fb64ca1fa522cb2a54531771fbdb451fa98646214b9163186c51f9ba381f87624659bde75e7fce25ec8bb31f6d9fe000000000000000000000422e9b7414c21a40b420f40101043f1d35d3d892125a1244e3b3439038df2934b3a74b35db6a64ffb19f4db016748b699c2ed05d12b4ea5f2b1d75c27abba32538b09,
    0x207f633206f96a205c20a563e7cc48c91f05017168204a7525b9047b632711f204763465a2c115e98c97202a36d20189e15a1c9a961056455fb9c67200a6ad1ff3dde0000000000000000000005d13e344246609417355e4056f1b402f8df583c6793d9837a4b41c5f3a72b663a1c5f3378bd6a3725223524460e324ae2c30f956a4dceaa72ca9f9c2ab59902828b3e23fb1a7,
    0x20f81c965bb4e8666727e611477566f997d20ec10f20d61fc20cc11b48d7c1820ae6155848e5450224925248424209ed56209954b5ba63f85a291945646abf00000000000000000000043ae08d42e9169423d4b663437d3546ba373f930b95fcfbbe3d0ffca3c735ce3b72b453a0741537a1cf836dd97735730674b522363184f842eebf212b977a2298d1d826d825c23c687d,
    0x216f56b64e2ad2547d4c05e9fae5215a33d214eb4756599fe61231c565ceaf95257c29213d709212402e2121c1b585563b21042c866717c167775ab00000000000000000000043f950d4b673cd5fe2422427258b4164b0e503ad4c3ff02b65bb77763e1ad2c5d213d33b0008a38fb2de38398643688af434c6a2c31df8eb4ddd50f2f0c44448f2e3c29b757928916ae249a887,
    0x5a4281967935735bc15f75d312d421da86d64e98f521c65a25860958643cdc321af2704b7da165ffa5f621a7d09218d0fe667ed56217644100000000000000000000063491644447cae48f7a03566c2475488ec45eae5366223cd14de5ece3eb69b452712a9504c7ec3abab11392cbe237582113707d2335584de328960f31b31502f25ae72cdf6722a680a328c96ff2568f56,
    0x549a2792251053224be7822364f85d4792b6363c9a4dfbe40222525c5bd6e844b84f5e221540c22084e066915b921f5bfc21db18300000000000000000000044d7eff446717043b9e9a8281be464feaaf41d0a5d490bde75ffff875880066505e2593d16e393bfb8be3a7854439fc0bb5286465366d12134279833305eb22fcc1e92f7e0492cbea70290c45f26fa32625e20bd,
    0x4b9ca426227ad322c0f974e11da122aa9ba22a4176228e3e568fedb654a93ab65d52522272b1c670dd576370474226160a0000000000000000000004591a38588ac99448401950627475295c7242b17b75ed058e419a91840fbaeb40032233eba8243d39ce53be4ad23a5646839b5cc937d9d7b568668433de57b49246a03050d812dc7bf82b83a772af8d4a2765ed324780f6,
    0x62471c16960335638037e688fbc056919b55d4f52a22e91ee6813b055eecc3b22e011e671ce6b22c935f600d51c0000000000000000000005071f72492de435a534e666a296454c07a665eefd342bfb5a42603ec5be8fed40a8e723fcfd8952aa0593de63ba4e1393d3a9455f58966b638cff33365fb6d4ba9fd8323937d316435b2f0a8782ce34ad2ad8f1e285e90b24818ca,
    0x612f2b8602b77467a3b5b2308e32624fb9f6443516697ae5f4bc4b1258a95c869198d969e70095a580b2000000000000000000000465829f682b6234e33728451d5a552b75e54414e995ef8d354939160428b57641a6a29403ed2c3f58dc954cc1cf5d6169d3cad8cc508a13e569fd19383c20236320b8349437f3332bd830415342faf2862c102152b1a7082846dd62438b99,
    0x5f0708d4bd5ead5a6a209233ae8c692071e232a7f854de31f494b2c867aa2c54e405d623095b600000000000000000000052c60205d7a62b689859150970075bef0734479a60441b6976143d7442cd7ee626084f58c1e9040f30993fb0c723e4b44e3dd6b6a3c559d33a9dd293921f6856afc1736ec3f7358748933751a730103432e8f4a72d8ecf229a4d1e273a66024e2150,
    0x6729d1866b88bb6987d1c54e7ac664541c96a5543d68aadeb5f1a6a423407ef4959d0f00000000000000000000046bba9850ae41e467e85656c46e76277c6852d2127603bd4b61565bd4346f69430830458d4dc5417d4574e48fb53f4eef55d8c79c3e0ae013c3770e3ad2d2c4be6b703860528369756035356023346909305cea02fb912d2c66bfb2937cbe272995c24270f8,
    0x699295d6a0290a235ce685a7c3756045bc968b75bb673eebe56d6f106a8cd8900000000000000000000046dc60d5c09bac63932a2463076845f2fb152e64e1452899265fc5574bf10d4435c13150c20f441e70e054fbe866160b1a5d9b1e73f0c65d5f260ba58dc2ff496eeb93a3edd74e648ac36023663483d683359188318ee2b2f57ac02be34ff29ea9f727ba62124c29e1,
    0x237e80652f8d456a5ade06934b075515c01605764b50c9d01235d66300000000000000000000058ebaea683d0864c032426462c27627d602461cc414551cf267c628e5f4051b4e732ef6518eeb4315fb64213e455daf5bc5c0e0956171eba5a8d716497fb7756e52943bb1a343a531df37a4d5435f1d4c354c3c0326b332309bd252ea087e2d4c01f2a7fbcf27cc7ba259d191,
    0x23a3ff2639ecbf4c1313d2392d12238506e5f47a4b6abf3d800000000000000000000047168c35c1df9146d2d9756fbfab551d125466bfa75db1f09458b95a65294d05aa58dc43ef6094396c00618ae66420f1f850e3a81407dc0f3f67f424995ad55903cdd3bf27a83b21b26530094d3808d284e82afe34eeb4532606d430e662b2e650fa2c04ec9297188c2712c1b251bd12,
    0x50f1dee4e91c266aec7bd69a741469ce96d5c2e552000000000000000000000473c09d531386a570270b5ab2e7860713b94c2a54c684f20449a30964545b8f63b3767445b74c652c50364746956290524427f45141063cd5f56b624024be93ef0d433d624e83cd1be43b526345530e1a37c52b235a1ae134abe87330efac3073be22e5669d2b6b1732980a0228047ff258e047,
    0x685975f6a7825f6a06e0d6077b2123b15ea0000000000000000000006948126590a4295719b2c470845d61945f767d9f9b4ea6de063baca545bbbe65ac872144ee56a5dc9a256614e30437b8c44325f306492fd541b9988533062250f777c3e399973df4e495c452a04c2f7e6393ed8e3766584361c0f249b062c329fc953117efb2f90faa2d040a72a3dce92676539245c0e9,
    0x572f3c168d65c46865f206744f4d000000000000000000000608bef947702455110dfa6aad92966caa3146fd20f6a1cd6446938764eb056c533289359203a34504522553dcf15ddd01363cb27c5ada1a249c12c9412d76e4083d3a3f945923e269e55c581b13c986ce3b8f92239957b7387570135b8151340f09e33b16f5302ca524c3e92b2c53ca629c0d50274f1502632a1c,
    0x5de67be6b095836b34db7000000000000000000000534279f63e04136a2f5c85f71d6f555659a654a762573a6e068e796c61a9e8069556c54605e1a4561c044c5d94e44b4bee4431cf04331cfb64a1a134ebc64462ab076409d41f5c65e4c3e95db15121ac53c8955e3ab4a7e397d59749d4fcf35c6bb3345d7c632d15a731521d32e4229b2b794e5291408028be3a52507223,
    0x6b16b1857429bd0000000000000000000006ab32ba61bcdb662afc3d6759a1966d720269b42c66a89d0164aa3fc4eda1d26620153655c1d845e22434571b6644cb6cd593630b5adf43a4387a9d5f7e55e51327814c6df2449e5c99609e73f3f211903d53a973cbbc413ae2c65396f8c838c06e936b964f556870c3274b3a3131c9b2de2e542beef342a4f79826c59c723e96e4,
    0x60a47c50000000000000000000004c73fa549fa75247776d08d8799e6ad5a3b472143362c40216a3c47167eb32a656dc6f469a70f4648a6445c15ee55793bb66352e544a9ed743e6c1d4ee7e4442a0add5afd6a341ce4864067bff3fb66325759deb3d2e27d535345d55bb9845140ad03803a3b36b5ed83444090320578a30bc2622e2088e2bcac082961296284e327241fbae,
    0x5c771d067f5f875768f0f657215d6644af2474957969d631e5e02e8a61c9591594542b5364ec446ac8ff4642934459f5124c89f034509f716773e5643cfe4962dc8da42f304141fd0824119a6d5b0fee23fdeeef3e736203cfb4d83c5d6034ef91db39134fb55832544a1224833f0df7338658c3082d372f2e4f02bb29f42ad355f281023223d297e,
    0x658195e62e607d687f5b66b29a4066ed16c6afc68f475791c5e0fd4a68f786b537d0ac51540e96658ed95c89a2464b64c945dd5df680197a61e1e61449c92363f09ea4369e15559b4314ca13224f00e03594c2845779bc93e7cdf43d78c1f3ce4b7d3b487823a2d2e637bbae7367849a33f7c543364bab30de30d2df64b02d2e451292621127d361a0000000]
  faceRoots := #[
    0x220400780e01a0300580a0120200380600a01001802, 0x420800f81e03a0700d81a0320600b81602a05009812,
    0x6a0d0198320620c01782e05a0a01382604a09011822, 0x8a110218420821001f83e07a0f01d83a0720e01b836,
    0xb2160298520a21402784e09a1302584a09212023846, 0xd21a0338660ca190318620c21802f85e0ba1702d85a,
    0xf41e43c0770ec1d43a0730e41c43806f0dc1b43606b, 0x12023c4708d11822c4508911021c430851081f43e07b,
    0x14027c4f09d13826c4d09913025c4b09512824c49091, 0x1722dc5a8b41662c8588b015e2b8538a514828c510a1,
    0x192320638c618a310618c21823005f8be17a2f05d8ba, 0x1c4384700df1bc3746e0db1b4344680cf19a330658ca,
    0x1e63c8788f01de3b8768ec1d63a8748e81cc394720e3, 0x21e4388690c212420831052083ec7d0f91f03dc7b0f4,
    0x2424808f91e23a4708d91a2324608b91622844c89111, 0x2784ec9d13826c4d49a1332644c49812f24a49091922,
    0x29e538a614a29251ca314528850ca11412804fc9f13d, 0x2d85acb41662ca590b19622c2580af95e2ba570ad95a,
    0x31862cc518931061cbc1772ec5d0b99722e25c0b796d, 0x34467ccf19d33866ccd19932e654c9992322640c798e,
    0x384704e01bf37a6f0dd9b93706d8da9b43666c8d81a3, 0x3c6788f09e03be778ee1db39a730e49c838e714e21c3,
    0x412818fa1f33e07bcf71ed3d87acf51e93d079cf31e5, 0x43e8790e21b4348610ba1642884d08a1041e83906a0b,
    0x49091d22a434849052023f47c8e51c23746a8d119231, 0x4e69c938a6e4d89a934a684ce999322604be97125a4a,
    0x534a654c29752aa454828f51ca3145a8a510a1d3aa74, 0x5c2b7964ac658ab0d612c057caf15c2b4566ac94fa9b,
    0x61ec3985b0a612c2179af25e2bc177aec5d6ba971ae2, 0x6bcd1da2342678ce59bb3666acd18eb1c636c698bb13,
    0x736e69ccb95724e3dc738a712dc1b736c6ced99b1b62, 0x819029f7beb7d4f95f23e37c2f15e03bf77cef1dc3b7,
    0x8d119e31c608851062043c8730e21b43582b04e0840d, 0xb27642c7d69ac54f686ce89cd3865f49191d23235c69,
    0x5e3]

private theorem atlas42_ok :
    valid (F := 545) (by decide) (⟨(0,2),by decide⟩ : OMA.S_oeis_a394083.Dart 42) atlas42 :=
  by decide +kernel

theorem faces42 : ∃ r : Equiv.Perm (OMA.S_oeis_a394083.Dart 42),
    OMA.S_oeis_a394083.IsRotation r ∧ OMA.S_oeis_a394083.faces r = 545 :=
  of_valid (by decide) _ _ atlas42_ok

theorem near42 : Near 42 :=
  near_of_valid (by decide) _ _ 117 atlas42_ok (by decide) (by decide)

end OMA.A394083.Upper

namespace OMA.R_oeis_a394083_R1_H3_R1

open OMA.S_oeis_a394083 OMA.CycleComplementH3 OMA.A394083.Upper

/-- Remaining orders with 1 extra face sides. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ∉ ([11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 32, 34, 39, 42] : List ℕ) →
    (n % 12 = 2 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11) →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 1) / 3

/-- Remaining orders with 3 extra face sides. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ∉ ([11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 32, 34, 39, 42] : List ℕ) →
    (n % 12 = 3 ∨ n % 12 = 6) →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3

/-- Remaining orders with 4 extra face sides. -/
def H3 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ∉ ([11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 32, 34, 39, 42] : List ℕ) →
    (n % 12 = 1 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 8) →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 4) / 3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a394083_R1.H3 := by
  intro h1 h2 h3 n hn h0 h9
  by_cases hfinite : n ∈ ([11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 32, 34, 39, 42] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfinite
    rcases hfinite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exactTarget 11 (by decide) faces11
    · exact exactTarget 13 (by decide) faces13
    · exact exactTarget 14 (by decide) faces14
    · exact exactTarget 15 (by decide) faces15
    · exact exactTarget 16 (by decide) faces16
    · exact exactTarget 17 (by decide) faces17
    · exact exactTarget 18 (by decide) faces18
    · exact exactTarget 19 (by decide) faces19
    · exact exactTarget 20 (by decide) faces20
    · exact exactTarget 22 (by decide) faces22
    · exact exactTarget 23 (by decide) faces23
    · exact exactTarget 25 (by decide) faces25
    · exact exactTarget 26 (by decide) faces26
    · exact exactTarget 27 (by decide) faces27
    · exact exactTarget 29 (by decide) faces29
    · exact exactTarget 30 (by decide) faces30
    · exact exactTarget 32 (by decide) faces32
    · exact exactTarget 34 (by decide) faces34
    · exact exactTarget 39 (by decide) faces39
    · exact exactTarget 42 (by decide) faces42
  have htri : ¬ (n % 12 = 0 ∨ n % 12 = 9) := by omega
  by_cases hquad : n % 12 = 2 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11
  · apply exactTarget n hn
    simpa only [defectAt, if_neg htri, if_pos hquad] using (h1 n hn hfinite hquad)
  by_cases hthree : n % 12 = 3 ∨ n % 12 = 6
  · apply exactTarget n hn
    simpa only [defectAt, if_neg htri, if_neg hquad, if_pos hthree] using (h2 n hn hfinite hthree)
  have hfour : n % 12 = 1 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 8 := by omega
  apply exactTarget n hn
  simpa only [defectAt, if_neg htri, if_neg hquad, if_neg hthree] using (h3 n hn hfinite hfour)

end OMA.R_oeis_a394083_R1_H3_R1

