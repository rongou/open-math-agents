import OMAReductions.R_oeis_a401905_R1
import Mathlib
open OMA.S_oeis_a401905
namespace OMA.S_oeis_a401905
private inductive TreeValue : ℚ → Prop
  | zero : TreeValue 0
  | fuse {a b : ℚ} : TreeValue a → TreeValue b → |a - b| < 1 →
      TreeValue ((a + b + 1) / 2)

private theorem tree_iff (x : ℚ) : TreeValue x ↔ Fusible x := by
  constructor
  · intro h S h₀ h₁
    induction h with
    | zero => exact h₀
    | fuse _ _ hab ha hb => exact h₁ _ ha _ hb hab
  · intro h
    exact h {x | TreeValue x} TreeValue.zero (fun _ ha _ hb hab => TreeValue.fuse ha hb hab)

private theorem TreeValue.add_half {x : ℚ} (h : TreeValue x) : TreeValue (x + 1 / 2) := by
  convert TreeValue.fuse h h (by simp) using 1 <;> ring

private theorem tree_nat (k : ℕ) : TreeValue (k : ℚ) := by
  induction k with
  | zero => exact .zero
  | succ k ih =>
    convert ih.add_half.add_half using 1 <;> push_cast <;> ring

private theorem fuse_eq {a b c : ℚ} (ha : TreeValue a) (hb : TreeValue b)
    (hd : |a - b| < 1) (he : (a + b + 1) / 2 = c) : TreeValue c :=
  he ▸ TreeValue.fuse ha hb hd

private theorem v0_0 : TreeValue (0 : ℚ) := tree_nat 0
private theorem v1_1 : TreeValue (1 / 2 ^ 1 : ℚ) :=
    fuse_eq v0_0 v0_0 (by norm_num) (by norm_num)

private theorem v2_3 : TreeValue (3 / 2 ^ 2 : ℚ) :=
    fuse_eq v0_0 v1_1 (by norm_num) (by norm_num)

private theorem v3_9 : TreeValue (9 / 2 ^ 3 : ℚ) :=
    fuse_eq v1_1 v2_3 (by norm_num) (by norm_num)

private theorem v4_21 : TreeValue (21 / 2 ^ 4 : ℚ) :=
    fuse_eq v1_1 v3_9 (by norm_num) (by norm_num)

private theorem v5_49 : TreeValue (49 / 2 ^ 5 : ℚ) :=
    fuse_eq v2_3 v4_21 (by norm_num) (by norm_num)

private theorem v3_7 : TreeValue (7 / 2 ^ 3 : ℚ) :=
    fuse_eq v0_0 v2_3 (by norm_num) (by norm_num)

private theorem v4_15 : TreeValue (15 / 2 ^ 4 : ℚ) :=
    fuse_eq v0_0 v3_7 (by norm_num) (by norm_num)

private theorem v5_31 : TreeValue (31 / 2 ^ 5 : ℚ) :=
    fuse_eq v0_0 v4_15 (by norm_num) (by norm_num)

private theorem v6_63 : TreeValue (63 / 2 ^ 6 : ℚ) :=
    fuse_eq v0_0 v5_31 (by norm_num) (by norm_num)

private theorem v7_189 : TreeValue (189 / 2 ^ 7 : ℚ) :=
    fuse_eq v5_31 v6_63 (by norm_num) (by norm_num)

private theorem v7_127 : TreeValue (127 / 2 ^ 7 : ℚ) :=
    fuse_eq v0_0 v6_63 (by norm_num) (by norm_num)

private theorem v8_255 : TreeValue (255 / 2 ^ 8 : ℚ) :=
    fuse_eq v7_127 v0_0 (by norm_num) (by norm_num)

private theorem v9_511 : TreeValue (511 / 2 ^ 9 : ℚ) :=
    fuse_eq v8_255 v0_0 (by norm_num) (by norm_num)

private theorem v10_1503 : TreeValue (1503 / 2 ^ 10 : ℚ) :=
    fuse_eq v4_15 v9_511 (by norm_num) (by norm_num)

private theorem v8_375 : TreeValue (375 / 2 ^ 8 : ℚ) :=
    fuse_eq v4_15 v7_127 (by norm_num) (by norm_num)

private theorem v5_45 : TreeValue (45 / 2 ^ 5 : ℚ) :=
    fuse_eq v1_1 v4_21 (by norm_num) (by norm_num)

private theorem v6_93 : TreeValue (93 / 2 ^ 6 : ℚ) :=
    fuse_eq v1_1 v5_45 (by norm_num) (by norm_num)

private theorem v10_1023 : TreeValue (1023 / 2 ^ 10 : ℚ) :=
    fuse_eq v9_511 v0_0 (by norm_num) (by norm_num)

private theorem v11_2047 : TreeValue (2047 / 2 ^ 11 : ℚ) :=
    fuse_eq v10_1023 v0_0 (by norm_num) (by norm_num)

private theorem v12_4095 : TreeValue (4095 / 2 ^ 12 : ℚ) :=
    fuse_eq v11_2047 v0_0 (by norm_num) (by norm_num)

private theorem v13_11775 : TreeValue (11775 / 2 ^ 13 : ℚ) :=
    fuse_eq v12_4095 v3_7 (by norm_num) (by norm_num)

private theorem v11_2943 : TreeValue (2943 / 2 ^ 11 : ℚ) :=
    fuse_eq v10_1023 v3_7 (by norm_num) (by norm_num)

private theorem v9_735 : TreeValue (735 / 2 ^ 9 : ℚ) :=
    fuse_eq v3_7 v8_255 (by norm_num) (by norm_num)

private theorem v7_183 : TreeValue (183 / 2 ^ 7 : ℚ) :=
    fuse_eq v3_7 v6_63 (by norm_num) (by norm_num)

private theorem v13_8191 : TreeValue (8191 / 2 ^ 13 : ℚ) :=
    fuse_eq v12_4095 v0_0 (by norm_num) (by norm_num)

private theorem v14_16383 : TreeValue (16383 / 2 ^ 14 : ℚ) :=
    fuse_eq v13_8191 v0_0 (by norm_num) (by norm_num)

private theorem v15_32767 : TreeValue (32767 / 2 ^ 15 : ℚ) :=
    fuse_eq v14_16383 v0_0 (by norm_num) (by norm_num)

private theorem v16_90111 : TreeValue (90111 / 2 ^ 16 : ℚ) :=
    fuse_eq v15_32767 v2_3 (by norm_num) (by norm_num)

private theorem v14_22527 : TreeValue (22527 / 2 ^ 14 : ℚ) :=
    fuse_eq v13_8191 v2_3 (by norm_num) (by norm_num)

private theorem v12_5631 : TreeValue (5631 / 2 ^ 12 : ℚ) :=
    fuse_eq v11_2047 v2_3 (by norm_num) (by norm_num)

private theorem v10_1407 : TreeValue (1407 / 2 ^ 10 : ℚ) :=
    fuse_eq v9_511 v2_3 (by norm_num) (by norm_num)

private theorem v8_351 : TreeValue (351 / 2 ^ 8 : ℚ) :=
    fuse_eq v2_3 v7_127 (by norm_num) (by norm_num)

private theorem v5_39 : TreeValue (39 / 2 ^ 5 : ℚ) :=
    fuse_eq v1_1 v4_15 (by norm_num) (by norm_num)

private theorem v6_87 : TreeValue (87 / 2 ^ 6 : ℚ) :=
    fuse_eq v1_1 v5_39 (by norm_num) (by norm_num)

private theorem v16_65535 : TreeValue (65535 / 2 ^ 16 : ℚ) :=
    fuse_eq v15_32767 v0_0 (by norm_num) (by norm_num)

private theorem v17_131071 : TreeValue (131071 / 2 ^ 17 : ℚ) :=
    fuse_eq v16_65535 v0_0 (by norm_num) (by norm_num)

private theorem v18_262143 : TreeValue (262143 / 2 ^ 18 : ℚ) :=
    fuse_eq v17_131071 v0_0 (by norm_num) (by norm_num)

private theorem v19_655359 : TreeValue (655359 / 2 ^ 19 : ℚ) :=
    fuse_eq v18_262143 v1_1 (by norm_num) (by norm_num)

private theorem v17_163839 : TreeValue (163839 / 2 ^ 17 : ℚ) :=
    fuse_eq v16_65535 v1_1 (by norm_num) (by norm_num)

private theorem v15_40959 : TreeValue (40959 / 2 ^ 15 : ℚ) :=
    fuse_eq v14_16383 v1_1 (by norm_num) (by norm_num)

private theorem v13_10239 : TreeValue (10239 / 2 ^ 13 : ℚ) :=
    fuse_eq v12_4095 v1_1 (by norm_num) (by norm_num)

private theorem v11_2559 : TreeValue (2559 / 2 ^ 11 : ℚ) :=
    fuse_eq v10_1023 v1_1 (by norm_num) (by norm_num)

private theorem v9_639 : TreeValue (639 / 2 ^ 9 : ℚ) :=
    fuse_eq v8_255 v1_1 (by norm_num) (by norm_num)

private theorem v7_159 : TreeValue (159 / 2 ^ 7 : ℚ) :=
    fuse_eq v1_1 v6_63 (by norm_num) (by norm_num)

private theorem v19_524287 : TreeValue (524287 / 2 ^ 19 : ℚ) :=
    fuse_eq v18_262143 v0_0 (by norm_num) (by norm_num)

private theorem v8_441 : TreeValue (441 / 2 ^ 8 : ℚ) :=
    fuse_eq v5_31 v7_189 (by norm_num) (by norm_num)

private theorem v9_945 : TreeValue (945 / 2 ^ 9 : ℚ) :=
    fuse_eq v5_31 v8_441 (by norm_num) (by norm_num)

private theorem v10_1953 : TreeValue (1953 / 2 ^ 10 : ℚ) :=
    fuse_eq v5_31 v9_945 (by norm_num) (by norm_num)

private theorem v11_3969 : TreeValue (3969 / 2 ^ 11 : ℚ) :=
    fuse_eq v5_31 v10_1953 (by norm_num) (by norm_num)

private theorem v19_1032319 : TreeValue (1032319 / 2 ^ 19 : ℚ) :=
    fuse_eq v18_262143 v11_3969 (by norm_num) (by norm_num)

private theorem v20_2080831 : TreeValue (2080831 / 2 ^ 20 : ℚ) :=
    fuse_eq v13_8191 v19_1032319 (by norm_num) (by norm_num)

private theorem v21_4177981 : TreeValue (4177981 / 2 ^ 21 : ℚ) :=
    fuse_eq v19_524287 v20_2080831 (by norm_num) (by norm_num)

private theorem v22_8372281 : TreeValue (8372281 / 2 ^ 22 : ℚ) :=
    fuse_eq v19_524287 v21_4177981 (by norm_num) (by norm_num)

private theorem v23_16760881 : TreeValue (16760881 / 2 ^ 23 : ℚ) :=
    fuse_eq v19_524287 v22_8372281 (by norm_num) (by norm_num)

private theorem v24_33538081 : TreeValue (33538081 / 2 ^ 24 : ℚ) :=
    fuse_eq v19_524287 v23_16760881 (by norm_num) (by norm_num)

private theorem v25_67092481 : TreeValue (67092481 / 2 ^ 25 : ℚ) :=
    fuse_eq v19_524287 v24_33538081 (by norm_num) (by norm_num)

private theorem v26_138395649 : TreeValue (138395649 / 2 ^ 26 : ℚ) :=
    fuse_eq v25_67092481 v3_9 (by norm_num) (by norm_num)

private theorem v27_287293441 : TreeValue (287293441 / 2 ^ 27 : ℚ) :=
    fuse_eq v5_39 v26_138395649 (by norm_num) (by norm_num)

private theorem v28_588234753 : TreeValue (588234753 / 2 ^ 28 : ℚ) :=
    fuse_eq v7_159 v27_287293441 (by norm_num) (by norm_num)

private theorem v29_1191690241 : TreeValue (1191690241 / 2 ^ 29 : ℚ) :=
    fuse_eq v9_639 v28_588234753 (by norm_num) (by norm_num)

private theorem v30_2399387649 : TreeValue (2399387649 / 2 ^ 30 : ℚ) :=
    fuse_eq v11_2559 v29_1191690241 (by norm_num) (by norm_num)

private theorem v31_4815175681 : TreeValue (4815175681 / 2 ^ 31 : ℚ) :=
    fuse_eq v13_10239 v30_2399387649 (by norm_num) (by norm_num)

private theorem v32_9646948353 : TreeValue (9646948353 / 2 ^ 32 : ℚ) :=
    fuse_eq v15_40959 v31_4815175681 (by norm_num) (by norm_num)

private theorem v33_19310592001 : TreeValue (19310592001 / 2 ^ 33 : ℚ) :=
    fuse_eq v17_163839 v32_9646948353 (by norm_num) (by norm_num)

private theorem v34_38637928449 : TreeValue (38637928449 / 2 ^ 34 : ℚ) :=
    fuse_eq v19_655359 v33_19310592001 (by norm_num) (by norm_num)

private theorem v35_78366375937 : TreeValue (78366375937 / 2 ^ 35 : ℚ) :=
    fuse_eq v4_21 v34_38637928449 (by norm_num) (by norm_num)

private theorem v36_159433883649 : TreeValue (159433883649 / 2 ^ 36 : ℚ) :=
    fuse_eq v6_87 v35_78366375937 (by norm_num) (by norm_num)

private theorem v37_322374205441 : TreeValue (322374205441 / 2 ^ 37 : ℚ) :=
    fuse_eq v8_351 v36_159433883649 (by norm_num) (by norm_num)

private theorem v38_648657502209 : TreeValue (648657502209 / 2 ^ 38 : ℚ) :=
    fuse_eq v10_1407 v37_322374205441 (by norm_num) (by norm_num)

private theorem v39_1301425422337 : TreeValue (1301425422337 / 2 ^ 39 : ℚ) :=
    fuse_eq v12_5631 v38_648657502209 (by norm_num) (by norm_num)

private theorem v40_2607061925889 : TreeValue (2607061925889 / 2 ^ 40 : ℚ) :=
    fuse_eq v14_22527 v39_1301425422337 (by norm_num) (by norm_num)

private theorem v41_5218385264641 : TreeValue (5218385264641 / 2 ^ 41 : ℚ) :=
    fuse_eq v16_90111 v40_2607061925889 (by norm_num) (by norm_num)

private theorem v42_10509784973313 : TreeValue (10509784973313 / 2 ^ 42 : ℚ) :=
    fuse_eq v5_45 v41_5218385264641 (by norm_num) (by norm_num)

private theorem v43_21195663605761 : TreeValue (21195663605761 / 2 ^ 43 : ℚ) :=
    fuse_eq v7_183 v42_10509784973313 (by norm_num) (by norm_num)

private theorem v44_42618960478209 : TreeValue (42618960478209 / 2 ^ 44 : ℚ) :=
    fuse_eq v9_735 v43_21195663605761 (by norm_num) (by norm_num)

private theorem v45_85491324026881 : TreeValue (85491324026881 / 2 ^ 45 : ℚ) :=
    fuse_eq v11_2943 v44_42618960478209 (by norm_num) (by norm_num)

private theorem v46_171248936026113 : TreeValue (171248936026113 / 2 ^ 46 : ℚ) :=
    fuse_eq v13_11775 v45_85491324026881 (by norm_num) (by norm_num)

private theorem v47_343872261586945 : TreeValue (343872261586945 / 2 ^ 47 : ℚ) :=
    fuse_eq v6_93 v46_171248936026113 (by norm_num) (by norm_num)

private theorem v48_690768180150273 : TreeValue (690768180150273 / 2 ^ 48 : ℚ) :=
    fuse_eq v8_375 v47_343872261586945 (by norm_num) (by norm_num)

private theorem v49_1385384650997761 : TreeValue (1385384650997761 / 2 ^ 49 : ℚ) :=
    fuse_eq v10_1503 v48_690768180150273 (by norm_num) (by norm_num)

private theorem v50_2779565395017729 : TreeValue (2779565395017729 / 2 ^ 50 : ℚ) :=
    fuse_eq v7_189 v49_1385384650997761 (by norm_num) (by norm_num)

private theorem v51_5629499534213121 : TreeValue (5629499534213121 / 2 ^ 51 : ℚ) :=
    fuse_eq v5_49 v50_2779565395017729 (by norm_num) (by norm_num)

private theorem endpoint_fusible : TreeValue (5 / 2 + 1 / 2 ^ 51) := by
  convert v51_5629499534213121 using 1 <;> norm_num

section
end
end OMA.S_oeis_a401905
theorem OMA.solution : OMA.R_oeis_a401905_R1.H1 := by
  change Fusible (5 / 2 + 1 / 2 ^ 51) ∧ (5 / 2 : ℚ) < 5 / 2 + 1 / 2 ^ 51
  exact ⟨(tree_iff _).mp endpoint_fusible, by norm_num⟩

