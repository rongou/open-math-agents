import OMAStatements.S_mo_114483
import Mathlib

-- Crux: for every ds : List Nat, cs : List Int, and t : Int, if
-- cs.length = ds.length, then
-- iterDiff ds (fun u => (cs.map (fun c => u + c)).prod) t =
--   (natFact cs.length : Int) * (listProd ds : Int).

open OMA.S_mo_114483

private def affineProd (cs : List Int) (t : Int) : Int :=
  (cs.map (fun c => t + c)).prod

private def omitFactors (d : Int) : List Int → List (List Int)
  | [] => []
  | c :: cs => cs :: (omitFactors d cs).map (List.cons (c - d))

private theorem omitFactors_length (d : Int) (cs : List Int) :
    (omitFactors d cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [omitFactors, ih]

private theorem length_of_mem_omitFactors (d : Int) (cs zs : List Int)
    (h : zs ∈ omitFactors d cs) : zs.length + 1 = cs.length := by
  induction cs generalizing zs with
  | nil => simp [omitFactors] at h
  | cons c cs ih =>
    rw [omitFactors, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨ys, hy, rfl⟩
    · rfl
    · simpa using congrArg Nat.succ (ih ys hy)

private theorem affineProd_sub (d : Int) (cs : List Int) (t : Int) :
    affineProd cs t - affineProd cs (t - d) =
      d * ((omitFactors d cs).map (fun zs => affineProd zs t)).sum := by
  induction cs with
  | nil => simp [affineProd, omitFactors]
  | cons c cs ih =>
    have hs : ((omitFactors d cs).map (fun zs => affineProd ((c - d) :: zs) t)).sum =
        (t - d + c) * ((omitFactors d cs).map (fun zs => affineProd zs t)).sum := by
      simp only [affineProd, List.map_cons, List.prod_cons,
        ← List.sum_map_mul_left, show t + (c - d) = t - d + c by ring]
    calc
      affineProd (c :: cs) t - affineProd (c :: cs) (t - d) =
          d * affineProd cs t +
            (t - d + c) * (affineProd cs t - affineProd cs (t - d)) := by
        simp only [affineProd, List.map_cons, List.prod_cons]
        ring
      _ = _ := by
        rw [ih]
        simp only [omitFactors, List.map_cons, List.map_map, Function.comp_def, List.sum_cons, hs]
        ring

private theorem iterDiff_add_fun (ds : List Nat) (f g : Int → Int) (t : Int) :
    iterDiff ds (fun u => f u + g u) t = iterDiff ds f t + iterDiff ds g t := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih =>
    simp only [iterDiff, ih]
    ring

private theorem iterDiff_sub_fun (ds : List Nat) (f g : Int → Int) (t : Int) :
    iterDiff ds (fun u => f u - g u) t = iterDiff ds f t - iterDiff ds g t := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih =>
    simp only [iterDiff, ih]
    ring

private theorem iterDiff_mul_fun (ds : List Nat) (c : Int) (f : Int → Int) (t : Int) :
    iterDiff ds (fun u => c * f u) t = c * iterDiff ds f t := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => simp only [iterDiff, ih, mul_sub]

private theorem iterDiff_shift (ds : List Nat) (f : Int → Int) (a t : Int) :
    iterDiff ds (fun u => f (u - a)) t = iterDiff ds f (t - a) := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih =>
    simp only [iterDiff, ih]
    rw [show t - (d : Int) - a = t - a - (d : Int) by ring]

private theorem iterDiff_sum (ds : List Nat) (css : List (List Int)) (t : Int) :
    iterDiff ds (fun u => (css.map (fun zs => affineProd zs u)).sum) t =
      (css.map (fun zs => iterDiff ds (affineProd zs) t)).sum := by
  induction css with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    simpa using iterDiff_mul_fun ds 0 (fun _ => 0) t
  | cons cs css ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [iterDiff_add_fun, ih]

private theorem sum_map_const_of_mem (css : List (List Int)) (f : List Int → Int)
    (a : Int) (h : ∀ zs ∈ css, f zs = a) :
    (css.map f).sum = (css.length : Int) * a := by
  induction css with
  | nil => simp
  | cons cs css ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [h cs (by simp), ih (fun zs hz => h zs (List.mem_cons_of_mem cs hz))]
    ring

private theorem iterDiff_affineProd (ds : List Nat) (cs : List Int)
    (h : cs.length = ds.length) (t : Int) :
    iterDiff ds (affineProd cs) t = (natFact cs.length : Int) * (listProd ds : Int) := by
  induction ds generalizing cs t with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp at h
  | cons d ds ih =>
    have hfun : (fun u => affineProd cs u - affineProd cs (u - (d : Int))) =
        (fun u => (d : Int) * ((omitFactors (d : Int) cs).map
          (fun zs => affineProd zs u)).sum) := by
      funext u
      exact affineProd_sub d cs u
    have hmem (zs : List Int) (hz : zs ∈ omitFactors (d : Int) cs) :
        iterDiff ds (affineProd zs) t = (natFact ds.length : Int) * (listProd ds : Int) := by
      have hlen := length_of_mem_omitFactors (d : Int) cs zs hz
      have hzlen : zs.length = ds.length := by simpa [h] using hlen
      rw [ih zs hzlen, hzlen]
    calc
      iterDiff (d :: ds) (affineProd cs) t =
          iterDiff ds (fun u => affineProd cs u - affineProd cs (u - (d : Int))) t := by
        rw [iterDiff_sub_fun, iterDiff_shift, iterDiff]
      _ = (d : Int) * ((omitFactors (d : Int) cs).map
            (fun zs => iterDiff ds (affineProd zs) t)).sum := by
        rw [hfun, iterDiff_mul_fun, iterDiff_sum]
      _ = _ := by
        rw [sum_map_const_of_mem _ _ _ hmem, omitFactors_length, h]
        simp only [List.length_cons, natFact, listProd, Nat.cast_mul]
        ring

private theorem projBinom_succ_front (n : Nat) (t : Int) :
    projBinom (n + 1) t = (t + 1) * projBinom n (t + 1) := by
  simp only [projBinom, fallingProd, Nat.cast_succ]
  rw [show t + ((n : Int) + 1) - (n : Int) = t + 1 by ring,
    show t + ((n : Int) + 1) = t + 1 + (n : Int) by ring]

private theorem projBinom_succ_back (n : Nat) (t : Int) :
    projBinom (n + 1) t = (t + (n : Int) + 1) * projBinom n t := by
  induction n generalizing t with
  | zero => simp [projBinom_succ_front, projBinom, fallingProd]
  | succ n ih =>
    rw [projBinom_succ_front (n + 1) t, ih (t + 1), projBinom_succ_front n t, Nat.cast_succ]
    ring

private theorem projBinom_reflect (n : Nat) (t : Int) :
    projBinom n (-(n : Int) - 1 - t) = (-1 : Int) ^ n * projBinom n t := by
  induction n generalizing t with
  | zero => simp [projBinom, fallingProd]
  | succ n ih =>
    rw [projBinom_succ_back n t, projBinom_succ_front n, Nat.cast_succ,
      show -((n : Int) + 1) - 1 - t + 1 = -(n : Int) - 1 - t by ring, ih, pow_succ]
    ring

private def offsets : Nat → List Int
  | 0 => []
  | n + 1 => ((n : Int) + 1) :: offsets n

private theorem offsets_length (n : Nat) : (offsets n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [offsets, ih]

private theorem projBinom_eq_affine (n : Nat) : projBinom n = affineProd (offsets n) := by
  funext t
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [projBinom_succ_back, ih]
    simp only [offsets, affineProd, List.map_cons, List.prod_cons]
    rw [add_assoc]

private theorem iterDiff_reflect (ds : List Nat) (f : Int → Int) (a b : Int)
    (h : ∀ t, f (a - t) = b * f t) (t : Int) :
    iterDiff ds f (a + (listSum ds : Int) - t) =
      (-1 : Int) ^ ds.length * b * iterDiff ds f t := by
  induction ds generalizing t with
  | nil => simpa [listSum, iterDiff] using h t
  | cons d ds ih =>
    simp only [iterDiff, listSum, Nat.cast_add, List.length_cons, pow_succ]
    rw [show a + ((d : Int) + (listSum ds : Int)) - t - (d : Int) =
        a + (listSum ds : Int) - t by ring,
      show a + ((d : Int) + (listSum ds : Int)) - t =
        a + (listSum ds : Int) - (t - (d : Int)) by ring, ih, ih]
    ring

private theorem iterDiff_projBinom_linear (N : Nat) (ds : List Nat)
    (hN : N = ds.length + 1) (t : Int) :
    2 * iterDiff ds (projBinom N) t =
      (natFact N : Int) *
        (2 * (listProd ds : Int) * t -
          (listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1)) := by
  let C : Int := (natFact N : Int) * (listProd ds : Int)
  have hstep (x : Int) (d : Nat) :
      iterDiff ds (projBinom N) x - iterDiff ds (projBinom N) (x - (d : Int)) =
        (d : Int) * C := by
    change iterDiff (d :: ds) (projBinom N) x = _
    rw [projBinom_eq_affine, iterDiff_affineProd, offsets_length]
    · simp only [C, listProd, Nat.cast_mul]
      ring
    · simpa [offsets_length] using hN
  have hordered (x y : Int) (hxy : y ≤ x) :
      iterDiff ds (projBinom N) x - iterDiff ds (projBinom N) y = (x - y) * C := by
    have hc : ((x - y).toNat : Int) = x - y := Int.toNat_of_nonneg (by omega)
    simpa only [hc, show x - (x - y) = y by ring] using hstep x (x - y).toNat
  have hdiff (x y : Int) :
      iterDiff ds (projBinom N) x - iterDiff ds (projBinom N) y = (x - y) * C := by
    rcases le_total y x with hxy | hyx
    · exact hordered x y hxy
    · linear_combination -(hordered y x hyx)
  have hsign : (-1 : Int) ^ ds.length * (-1 : Int) ^ N = -1 := by
    rw [hN, pow_succ, ← mul_assoc, ← mul_pow]
    simp
  have href := iterDiff_reflect ds (projBinom N) (-(N : Int) - 1)
    ((-1 : Int) ^ N) (projBinom_reflect N) t
  rw [hsign, neg_one_mul] at href
  calc
    2 * iterDiff ds (projBinom N) t =
        iterDiff ds (projBinom N) t -
          iterDiff ds (projBinom N) (-(N : Int) - 1 + (listSum ds : Int) - t) := by
      rw [href]
      ring
    _ = _ := by
      rw [hdiff]
      dsimp [C]
      ring

private theorem two_dvd_sq_sub (x : Int) : (2 : Int) ∣ x ^ 2 - x := by
  have hx : x ≡ x % 2 [ZMOD 2] := by simp [Int.ModEq]
  have hc := (hx.pow 2).sub hx
  change (x ^ 2 - x) % 2 = ((x % 2) ^ 2 - x % 2) % 2 at hc
  rw [Int.dvd_iff_emod_eq_zero, hc]
  have h0 := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  interval_cases x % 2 <;> decide

private theorem six_dvd_cube_sub (x : Int) : (6 : Int) ∣ x ^ 3 - x := by
  have hx : x ≡ x % 6 [ZMOD 6] := by simp [Int.ModEq]
  have hc := (hx.pow 3).sub hx
  change (x ^ 3 - x) % 6 = ((x % 6) ^ 3 - x % 6) % 6 at hc
  rw [Int.dvd_iff_emod_eq_zero, hc]
  have h0 := Int.emod_nonneg x (by decide : (6 : Int) ≠ 0)
  have h6 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 6)
  interval_cases x % 6 <;> decide

private theorem hb_div_exact (d1 d2 d3 a1 a2 : Nat) (h : a1 + a2 = d1 + d2 + d3) :
    2 * hbDeg d1 d2 d3 a1 a2 =
      (a1 : Int) ^ 2 + (a2 : Int) ^ 2 - (d1 : Int) ^ 2 - (d2 : Int) ^ 2 - (d3 : Int) ^ 2 ∧
    6 * (hbGenus d1 d2 d3 a1 a2 - 1) =
      (a1 : Int) ^ 3 + (a2 : Int) ^ 3 - (d1 : Int) ^ 3 - (d2 : Int) ^ 3 - (d3 : Int) ^ 3 -
        6 * ((a1 : Int) ^ 2 + (a2 : Int) ^ 2 - (d1 : Int) ^ 2 - (d2 : Int) ^ 2 - (d3 : Int) ^ 2) := by
  have hz : (a1 : Int) + (a2 : Int) = (d1 : Int) + (d2 : Int) + (d3 : Int) := by
    exact_mod_cast h
  let S : Int :=
    (a1 : Int) ^ 2 + (a2 : Int) ^ 2 - (d1 : Int) ^ 2 - (d2 : Int) ^ 2 - (d3 : Int) ^ 2
  let T : Int :=
    (a1 : Int) ^ 3 + (a2 : Int) ^ 3 - (d1 : Int) ^ 3 - (d2 : Int) ^ 3 - (d3 : Int) ^ 3
  have hs : (2 : Int) ∣ S := by
    dsimp [S]
    convert dvd_sub (dvd_sub (dvd_sub (dvd_add (two_dvd_sq_sub a1) (two_dvd_sq_sub a2))
      (two_dvd_sq_sub d1)) (two_dvd_sq_sub d2)) (two_dvd_sq_sub d3) using 1 <;>
      first | rfl | linear_combination hz
  have ht : (6 : Int) ∣ T := by
    dsimp [T]
    convert dvd_sub (dvd_sub (dvd_sub (dvd_add (six_dvd_cube_sub a1) (six_dvd_cube_sub a2))
      (six_dvd_cube_sub d1)) (six_dvd_cube_sub d2)) (six_dvd_cube_sub d3) using 1 <;>
      first | rfl | linear_combination hz
  change 2 * (S / 2) = S ∧ 6 * (1 + (T - 6 * S) / 6 - 1) = T - 6 * S
  constructor
  · simpa only [mul_comm] using Int.ediv_mul_cancel hs
  · linear_combination Int.ediv_mul_cancel (dvd_sub ht (dvd_mul_right 6 S))

private theorem homog_mul {R : Type} [CommRing R] {d e : Nat}
    {F G : (Fin 4 → R) → R} (hF : IsHomogDeg d F) (hG : IsHomogDeg e G) :
    IsHomogDeg (d + e) (fun p => F p * G p) := by
  intro c p
  change F (fun i => c * p i) * G (fun i => c * p i) = c ^ (d + e) * (F p * G p)
  rw [hF c p, hG c p, pow_add]
  ring

private theorem homog_sub {R : Type} [CommRing R] {d : Nat}
    {F G : (Fin 4 → R) → R} (hF : IsHomogDeg d F) (hG : IsHomogDeg d G) :
    IsHomogDeg d (fun p => F p - G p) := by
  intro c p
  change F (fun i => c * p i) - G (fun i => c * p i) = c ^ d * (F p - G p)
  rw [hF c p, hG c p, mul_sub]

private theorem homog_neg {R : Type} [CommRing R] {d : Nat}
    {F : (Fin 4 → R) → R} (hF : IsHomogDeg d F) :
    IsHomogDeg d (fun p => -F p) := by
  intro c p
  change -F (fun i => c * p i) = c ^ d * -F p
  rw [hF c p, mul_neg]

theorem OMA.solution : type_of% @OMA.S_mo_114483.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N ds hN hlen
    have hlen' : N = ds.length + 1 := by omega
    refine ⟨iterDiff_projBinom_linear N ds hlen', ?_⟩
    linear_combination -(iterDiff_projBinom_linear N ds hlen' 0)
  · intro d1 d2 d3 a1 a2 h t
    have hz : (a1 : Int) + (a2 : Int) = (d1 : Int) + (d2 : Int) + (d3 : Int) := by
      exact_mod_cast h
    obtain ⟨hD, hG⟩ := hb_div_exact d1 d2 d3 a1 a2 h
    norm_num [hbHilb6, projBinom, fallingProd]
    linear_combination -(3 * t ^ 2 + 12 * t + 11) * hz - 3 * t * hD + hG
  · intro R _ hR
    let p : Fin 4 → R := fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d1 d2 d3 a1 a2 M h
      rcases h with ⟨hd11, hd21, hd31, hd12, hd22, hd32, hsum,
        h00, h10, h20, h01, h11, h21⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hu := homog_mul h10 h21
        have hv := homog_mul h20 h11
        rw [show (a1 - d2) + (a2 - d3) = d1 by omega] at hu
        rw [show (a1 - d3) + (a2 - d2) = d1 by omega] at hv
        exact homog_sub hu hv
      · have hu := homog_mul h00 h21
        have hv := homog_mul h20 h01
        rw [show (a1 - d1) + (a2 - d3) = d2 by omega] at hu
        rw [show (a1 - d3) + (a2 - d1) = d2 by omega] at hv
        exact homog_neg (homog_sub hu hv)
      · have hu := homog_mul h00 h11
        have hv := homog_mul h10 h01
        rw [show (a1 - d1) + (a2 - d2) = d3 by omega] at hu
        rw [show (a1 - d2) + (a2 - d1) = d3 by omega] at hv
        exact homog_sub hu hv
      · intro q
        unfold hbMinor1 hbMinor2 hbMinor3
        ring
      · intro q
        unfold hbMinor1 hbMinor2 hbMinor3
        ring
    · refine ⟨?_, ⟨p, ?_⟩, by decide, by decide⟩
      · norm_num [IsHBMatrix, IsHomogDeg, twistedCubicMat]
      · simpa [hbMinor1, twistedCubicMat, p] using hR
    · refine ⟨?_, ⟨p, ?_⟩, by decide, by decide⟩
      · norm_num [IsHBMatrix, IsHomogDeg, quarticMat66, mul_pow]
      · simpa [hbMinor1, quarticMat66, p] using hR
    · refine ⟨?_, ⟨p, ?_⟩, by decide, by decide⟩
      · norm_num [IsHBMatrix, IsHomogDeg, quarticMat57, mul_pow]
      · simpa [hbMinor1, quarticMat57, p] using hR
  · constructor
    · rintro ⟨f, hf⟩
      have h66 := hf 4 4 4 6 6 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      have h57 := hf 4 4 4 5 7 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      exact (by decide : hbGenus 4 4 4 6 6 ≠ hbGenus 4 4 4 5 7) (h66.symm.trans h57)
    · intro d hd
      obtain ⟨hD1, hG1⟩ := hb_div_exact d d d (d + 1) (2 * d - 1) (by omega)
      obtain ⟨hD2, hG2⟩ := hb_div_exact d d d (d + 2) (2 * d - 2) (by omega)
      have h1 : 1 ≤ 2 * d := by omega
      have h2 : 2 ≤ 2 * d := by omega
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hD1 hG1 hD2 hG2
      constructor
      · apply mul_left_cancel₀ (by decide : (2 : Int) ≠ 0)
        linear_combination hD1 - hD2
      · apply mul_left_cancel₀ (by decide : (3 : Int) ≠ 0)
        linear_combination hG1 - hG2
