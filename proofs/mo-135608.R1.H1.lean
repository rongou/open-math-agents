import OMAReductions.R_mo_135608_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_135608_R1.H1 := by
  intro n hlo hhi
  by_cases h_1_200 : n ≤ 100
  ·
    by_cases h_1_100 : n ≤ 50
    ·
      by_cases h_1_50 : n ≤ 25
      ·
        by_cases h_1_25 : n ≤ 13
        ·
          by_cases h_1_13 : n ≤ 7
          ·
            by_cases h_1_7 : n ≤ 4
            ·
              by_cases h_1_4 : n ≤ 2
              ·
                by_cases h_1_2 : n ≤ 1
                ·
                  have h_eq : n = 1 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 2 := by omega
                  subst h_eq
                  exact ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                by_cases h_3_4 : n ≤ 3
                ·
                  have h_eq : n = 3 := by omega
                  subst h_eq
                  exact ⟨1, 13, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 4 := by omega
                  subst h_eq
                  exact ⟨1, 17, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_5_7 : n ≤ 6
              ·
                by_cases h_5_6 : n ≤ 5
                ·
                  have h_eq : n = 5 := by omega
                  subst h_eq
                  exact ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 6 := by omega
                  subst h_eq
                  exact ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 7 := by omega
                subst h_eq
                exact ⟨1, 29, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_8_13 : n ≤ 10
            ·
              by_cases h_8_10 : n ≤ 9
              ·
                by_cases h_8_9 : n ≤ 8
                ·
                  have h_eq : n = 8 := by omega
                  subst h_eq
                  exact ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 9 := by omega
                  subst h_eq
                  exact ⟨1, 37, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 10 := by omega
                subst h_eq
                exact ⟨1, 41, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_11_13 : n ≤ 12
              ·
                by_cases h_11_12 : n ≤ 11
                ·
                  have h_eq : n = 11 := by omega
                  subst h_eq
                  exact ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 12 := by omega
                  subst h_eq
                  exact ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 13 := by omega
                subst h_eq
                exact ⟨1, 53, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_14_25 : n ≤ 19
          ·
            by_cases h_14_19 : n ≤ 16
            ·
              by_cases h_14_16 : n ≤ 15
              ·
                by_cases h_14_15 : n ≤ 14
                ·
                  have h_eq : n = 14 := by omega
                  subst h_eq
                  exact ⟨2, 53, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 15 := by omega
                  subst h_eq
                  exact ⟨1, 61, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 16 := by omega
                subst h_eq
                exact ⟨2, 61, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_17_19 : n ≤ 18
              ·
                by_cases h_17_18 : n ≤ 17
                ·
                  have h_eq : n = 17 := by omega
                  subst h_eq
                  exact ⟨5, 29, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 18 := by omega
                  subst h_eq
                  exact ⟨1, 73, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 19 := by omega
                subst h_eq
                exact ⟨2, 73, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_20_25 : n ≤ 22
            ·
              by_cases h_20_22 : n ≤ 21
              ·
                by_cases h_20_21 : n ≤ 20
                ·
                  have h_eq : n = 20 := by omega
                  subst h_eq
                  exact ⟨5, 41, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 21 := by omega
                  subst h_eq
                  exact ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 22 := by omega
                subst h_eq
                exact ⟨1, 89, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_23_25 : n ≤ 24
              ·
                by_cases h_23_24 : n ≤ 23
                ·
                  have h_eq : n = 23 := by omega
                  subst h_eq
                  exact ⟨2, 89, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 24 := by omega
                  subst h_eq
                  exact ⟨1, 97, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 25 := by omega
                subst h_eq
                exact ⟨1, 101, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_26_50 : n ≤ 38
        ·
          by_cases h_26_38 : n ≤ 32
          ·
            by_cases h_26_32 : n ≤ 29
            ·
              by_cases h_26_29 : n ≤ 27
              ·
                by_cases h_26_27 : n ≤ 26
                ·
                  have h_eq : n = 26 := by omega
                  subst h_eq
                  exact ⟨2, 101, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 27 := by omega
                  subst h_eq
                  exact ⟨1, 109, by norm_num, by norm_num, by norm_num⟩
              ·
                by_cases h_28_29 : n ≤ 28
                ·
                  have h_eq : n = 28 := by omega
                  subst h_eq
                  exact ⟨1, 113, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 29 := by omega
                  subst h_eq
                  exact ⟨2, 113, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_30_32 : n ≤ 31
              ·
                by_cases h_30_31 : n ≤ 30
                ·
                  have h_eq : n = 30 := by omega
                  subst h_eq
                  exact ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 31 := by omega
                  subst h_eq
                  exact ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 32 := by omega
                subst h_eq
                exact ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_33_38 : n ≤ 35
            ·
              by_cases h_33_35 : n ≤ 34
              ·
                by_cases h_33_34 : n ≤ 33
                ·
                  have h_eq : n = 33 := by omega
                  subst h_eq
                  exact ⟨4, 109, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 34 := by omega
                  subst h_eq
                  exact ⟨1, 137, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 35 := by omega
                subst h_eq
                exact ⟨2, 137, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_36_38 : n ≤ 37
              ·
                by_cases h_36_37 : n ≤ 36
                ·
                  have h_eq : n = 36 := by omega
                  subst h_eq
                  exact ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 37 := by omega
                  subst h_eq
                  exact ⟨1, 149, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 38 := by omega
                subst h_eq
                exact ⟨2, 149, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_39_50 : n ≤ 44
          ·
            by_cases h_39_44 : n ≤ 41
            ·
              by_cases h_39_41 : n ≤ 40
              ·
                by_cases h_39_40 : n ≤ 39
                ·
                  have h_eq : n = 39 := by omega
                  subst h_eq
                  exact ⟨1, 157, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 40 := by omega
                  subst h_eq
                  exact ⟨2, 157, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 41 := by omega
                subst h_eq
                exact ⟨8, 53, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_42_44 : n ≤ 43
              ·
                by_cases h_42_43 : n ≤ 42
                ·
                  have h_eq : n = 42 := by omega
                  subst h_eq
                  exact ⟨3, 157, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 43 := by omega
                  subst h_eq
                  exact ⟨1, 173, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 44 := by omega
                subst h_eq
                exact ⟨2, 173, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_45_50 : n ≤ 47
            ·
              by_cases h_45_47 : n ≤ 46
              ·
                by_cases h_45_46 : n ≤ 45
                ·
                  have h_eq : n = 45 := by omega
                  subst h_eq
                  exact ⟨1, 181, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 46 := by omega
                  subst h_eq
                  exact ⟨2, 181, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 47 := by omega
                subst h_eq
                exact ⟨5, 149, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_48_50 : n ≤ 49
              ·
                by_cases h_48_49 : n ≤ 48
                ·
                  have h_eq : n = 48 := by omega
                  subst h_eq
                  exact ⟨1, 193, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 49 := by omega
                  subst h_eq
                  exact ⟨1, 197, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 50 := by omega
                subst h_eq
                exact ⟨2, 197, by norm_num, by norm_num, by norm_num⟩
    ·
      by_cases h_51_100 : n ≤ 75
      ·
        by_cases h_51_75 : n ≤ 63
        ·
          by_cases h_51_63 : n ≤ 57
          ·
            by_cases h_51_57 : n ≤ 54
            ·
              by_cases h_51_54 : n ≤ 52
              ·
                by_cases h_51_52 : n ≤ 51
                ·
                  have h_eq : n = 51 := by omega
                  subst h_eq
                  exact ⟨3, 193, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 52 := by omega
                  subst h_eq
                  exact ⟨3, 197, by norm_num, by norm_num, by norm_num⟩
              ·
                by_cases h_53_54 : n ≤ 53
                ·
                  have h_eq : n = 53 := by omega
                  subst h_eq
                  exact ⟨5, 173, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 54 := by omega
                  subst h_eq
                  exact ⟨4, 193, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_55_57 : n ≤ 56
              ·
                by_cases h_55_56 : n ≤ 55
                ·
                  have h_eq : n = 55 := by omega
                  subst h_eq
                  exact ⟨4, 197, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 56 := by omega
                  subst h_eq
                  exact ⟨8, 113, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 57 := by omega
                subst h_eq
                exact ⟨1, 229, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_58_63 : n ≤ 60
            ·
              by_cases h_58_60 : n ≤ 59
              ·
                by_cases h_58_59 : n ≤ 58
                ·
                  have h_eq : n = 58 := by omega
                  subst h_eq
                  exact ⟨1, 233, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 59 := by omega
                  subst h_eq
                  exact ⟨2, 233, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 60 := by omega
                subst h_eq
                exact ⟨1, 241, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_61_63 : n ≤ 62
              ·
                by_cases h_61_62 : n ≤ 61
                ·
                  have h_eq : n = 61 := by omega
                  subst h_eq
                  exact ⟨2, 241, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 62 := by omega
                  subst h_eq
                  exact ⟨8, 137, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 63 := by omega
                subst h_eq
                exact ⟨3, 241, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_64_75 : n ≤ 69
          ·
            by_cases h_64_69 : n ≤ 66
            ·
              by_cases h_64_66 : n ≤ 65
              ·
                by_cases h_64_65 : n ≤ 64
                ·
                  have h_eq : n = 64 := by omega
                  subst h_eq
                  exact ⟨1, 257, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 65 := by omega
                  subst h_eq
                  exact ⟨2, 257, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 66 := by omega
                subst h_eq
                exact ⟨4, 241, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_67_69 : n ≤ 68
              ·
                by_cases h_67_68 : n ≤ 67
                ·
                  have h_eq : n = 67 := by omega
                  subst h_eq
                  exact ⟨1, 269, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 68 := by omega
                  subst h_eq
                  exact ⟨2, 269, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 69 := by omega
                subst h_eq
                exact ⟨1, 277, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_70_75 : n ≤ 72
            ·
              by_cases h_70_72 : n ≤ 71
              ·
                by_cases h_70_71 : n ≤ 70
                ·
                  have h_eq : n = 70 := by omega
                  subst h_eq
                  exact ⟨1, 281, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 71 := by omega
                  subst h_eq
                  exact ⟨2, 281, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 72 := by omega
                subst h_eq
                exact ⟨3, 277, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_73_75 : n ≤ 74
              ·
                by_cases h_73_74 : n ≤ 73
                ·
                  have h_eq : n = 73 := by omega
                  subst h_eq
                  exact ⟨1, 293, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 74 := by omega
                  subst h_eq
                  exact ⟨2, 293, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 75 := by omega
                subst h_eq
                exact ⟨4, 277, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_76_100 : n ≤ 88
        ·
          by_cases h_76_88 : n ≤ 82
          ·
            by_cases h_76_82 : n ≤ 79
            ·
              by_cases h_76_79 : n ≤ 77
              ·
                by_cases h_76_77 : n ≤ 76
                ·
                  have h_eq : n = 76 := by omega
                  subst h_eq
                  exact ⟨3, 293, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 77 := by omega
                  subst h_eq
                  exact ⟨5, 269, by norm_num, by norm_num, by norm_num⟩
              ·
                by_cases h_78_79 : n ≤ 78
                ·
                  have h_eq : n = 78 := by omega
                  subst h_eq
                  exact ⟨1, 313, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 79 := by omega
                  subst h_eq
                  exact ⟨1, 317, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_80_82 : n ≤ 81
              ·
                by_cases h_80_81 : n ≤ 80
                ·
                  have h_eq : n = 80 := by omega
                  subst h_eq
                  exact ⟨2, 317, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 81 := by omega
                  subst h_eq
                  exact ⟨3, 313, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 82 := by omega
                subst h_eq
                exact ⟨3, 317, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_83_88 : n ≤ 85
            ·
              by_cases h_83_85 : n ≤ 84
              ·
                by_cases h_83_84 : n ≤ 83
                ·
                  have h_eq : n = 83 := by omega
                  subst h_eq
                  exact ⟨5, 293, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 84 := by omega
                  subst h_eq
                  exact ⟨1, 337, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 85 := by omega
                subst h_eq
                exact ⟨2, 337, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_86_88 : n ≤ 87
              ·
                by_cases h_86_87 : n ≤ 86
                ·
                  have h_eq : n = 86 := by omega
                  subst h_eq
                  exact ⟨8, 233, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 87 := by omega
                  subst h_eq
                  exact ⟨1, 349, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 88 := by omega
                subst h_eq
                exact ⟨1, 353, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_89_100 : n ≤ 94
          ·
            by_cases h_89_94 : n ≤ 91
            ·
              by_cases h_89_91 : n ≤ 90
              ·
                by_cases h_89_90 : n ≤ 89
                ·
                  have h_eq : n = 89 := by omega
                  subst h_eq
                  exact ⟨2, 353, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 90 := by omega
                  subst h_eq
                  exact ⟨3, 349, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 91 := by omega
                subst h_eq
                exact ⟨3, 353, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_92_94 : n ≤ 93
              ·
                by_cases h_92_93 : n ≤ 92
                ·
                  have h_eq : n = 92 := by omega
                  subst h_eq
                  exact ⟨8, 257, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 93 := by omega
                  subst h_eq
                  exact ⟨1, 373, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 94 := by omega
                subst h_eq
                exact ⟨2, 373, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_95_100 : n ≤ 97
            ·
              by_cases h_95_97 : n ≤ 96
              ·
                by_cases h_95_96 : n ≤ 95
                ·
                  have h_eq : n = 95 := by omega
                  subst h_eq
                  exact ⟨8, 269, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 96 := by omega
                  subst h_eq
                  exact ⟨3, 373, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 97 := by omega
                subst h_eq
                exact ⟨1, 389, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_98_100 : n ≤ 99
              ·
                by_cases h_98_99 : n ≤ 98
                ·
                  have h_eq : n = 98 := by omega
                  subst h_eq
                  exact ⟨2, 389, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 99 := by omega
                  subst h_eq
                  exact ⟨1, 397, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 100 := by omega
                subst h_eq
                exact ⟨1, 401, by norm_num, by norm_num, by norm_num⟩
  ·
    by_cases h_101_200 : n ≤ 150
    ·
      by_cases h_101_150 : n ≤ 125
      ·
        by_cases h_101_125 : n ≤ 113
        ·
          by_cases h_101_113 : n ≤ 107
          ·
            by_cases h_101_107 : n ≤ 104
            ·
              by_cases h_101_104 : n ≤ 102
              ·
                by_cases h_101_102 : n ≤ 101
                ·
                  have h_eq : n = 101 := by omega
                  subst h_eq
                  exact ⟨2, 401, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 102 := by omega
                  subst h_eq
                  exact ⟨1, 409, by norm_num, by norm_num, by norm_num⟩
              ·
                by_cases h_103_104 : n ≤ 103
                ·
                  have h_eq : n = 103 := by omega
                  subst h_eq
                  exact ⟨2, 409, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 104 := by omega
                  subst h_eq
                  exact ⟨11, 197, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_105_107 : n ≤ 106
              ·
                by_cases h_105_106 : n ≤ 105
                ·
                  have h_eq : n = 105 := by omega
                  subst h_eq
                  exact ⟨1, 421, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 106 := by omega
                  subst h_eq
                  exact ⟨2, 421, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 107 := by omega
                subst h_eq
                exact ⟨5, 389, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_108_113 : n ≤ 110
            ·
              by_cases h_108_110 : n ≤ 109
              ·
                by_cases h_108_109 : n ≤ 108
                ·
                  have h_eq : n = 108 := by omega
                  subst h_eq
                  exact ⟨1, 433, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 109 := by omega
                  subst h_eq
                  exact ⟨2, 433, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 110 := by omega
                subst h_eq
                exact ⟨5, 401, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_111_113 : n ≤ 112
              ·
                by_cases h_111_112 : n ≤ 111
                ·
                  have h_eq : n = 111 := by omega
                  subst h_eq
                  exact ⟨3, 433, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 112 := by omega
                  subst h_eq
                  exact ⟨1, 449, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 113 := by omega
                subst h_eq
                exact ⟨2, 449, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_114_125 : n ≤ 119
          ·
            by_cases h_114_119 : n ≤ 116
            ·
              by_cases h_114_116 : n ≤ 115
              ·
                by_cases h_114_115 : n ≤ 114
                ·
                  have h_eq : n = 114 := by omega
                  subst h_eq
                  exact ⟨1, 457, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 115 := by omega
                  subst h_eq
                  exact ⟨1, 461, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 116 := by omega
                subst h_eq
                exact ⟨2, 461, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_117_119 : n ≤ 118
              ·
                by_cases h_117_118 : n ≤ 117
                ·
                  have h_eq : n = 117 := by omega
                  subst h_eq
                  exact ⟨3, 457, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 118 := by omega
                  subst h_eq
                  exact ⟨3, 461, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 119 := by omega
                subst h_eq
                exact ⟨11, 257, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_120_125 : n ≤ 122
            ·
              by_cases h_120_122 : n ≤ 121
              ·
                by_cases h_120_121 : n ≤ 120
                ·
                  have h_eq : n = 120 := by omega
                  subst h_eq
                  exact ⟨4, 457, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 121 := by omega
                  subst h_eq
                  exact ⟨4, 461, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 122 := by omega
                subst h_eq
                exact ⟨5, 449, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_123_125 : n ≤ 124
              ·
                by_cases h_123_124 : n ≤ 123
                ·
                  have h_eq : n = 123 := by omega
                  subst h_eq
                  exact ⟨6, 433, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 124 := by omega
                  subst h_eq
                  exact ⟨5, 457, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 125 := by omega
                subst h_eq
                exact ⟨5, 461, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_126_150 : n ≤ 138
        ·
          by_cases h_126_138 : n ≤ 132
          ·
            by_cases h_126_132 : n ≤ 129
            ·
              by_cases h_126_129 : n ≤ 127
              ·
                by_cases h_126_127 : n ≤ 126
                ·
                  have h_eq : n = 126 := by omega
                  subst h_eq
                  exact ⟨7, 421, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 127 := by omega
                  subst h_eq
                  exact ⟨1, 509, by norm_num, by norm_num, by norm_num⟩
              ·
                by_cases h_128_129 : n ≤ 128
                ·
                  have h_eq : n = 128 := by omega
                  subst h_eq
                  exact ⟨2, 509, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 129 := by omega
                  subst h_eq
                  exact ⟨6, 457, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_130_132 : n ≤ 131
              ·
                by_cases h_130_131 : n ≤ 130
                ·
                  have h_eq : n = 130 := by omega
                  subst h_eq
                  exact ⟨1, 521, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 131 := by omega
                  subst h_eq
                  exact ⟨2, 521, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 132 := by omega
                subst h_eq
                exact ⟨10, 349, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_133_138 : n ≤ 135
            ·
              by_cases h_133_135 : n ≤ 134
              ·
                by_cases h_133_134 : n ≤ 133
                ·
                  have h_eq : n = 133 := by omega
                  subst h_eq
                  exact ⟨3, 521, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 134 := by omega
                  subst h_eq
                  exact ⟨11, 317, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 135 := by omega
                subst h_eq
                exact ⟨1, 541, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_136_138 : n ≤ 137
              ·
                by_cases h_136_137 : n ≤ 136
                ·
                  have h_eq : n = 136 := by omega
                  subst h_eq
                  exact ⟨2, 541, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 137 := by omega
                  subst h_eq
                  exact ⟨5, 509, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 138 := by omega
                subst h_eq
                exact ⟨3, 541, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_139_150 : n ≤ 144
          ·
            by_cases h_139_144 : n ≤ 141
            ·
              by_cases h_139_141 : n ≤ 140
              ·
                by_cases h_139_140 : n ≤ 139
                ·
                  have h_eq : n = 139 := by omega
                  subst h_eq
                  exact ⟨1, 557, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 140 := by omega
                  subst h_eq
                  exact ⟨2, 557, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 141 := by omega
                subst h_eq
                exact ⟨4, 541, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_142_144 : n ≤ 143
              ·
                by_cases h_142_143 : n ≤ 142
                ·
                  have h_eq : n = 142 := by omega
                  subst h_eq
                  exact ⟨1, 569, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 143 := by omega
                  subst h_eq
                  exact ⟨2, 569, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 144 := by omega
                subst h_eq
                exact ⟨1, 577, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_145_150 : n ≤ 147
            ·
              by_cases h_145_147 : n ≤ 146
              ·
                by_cases h_145_146 : n ≤ 145
                ·
                  have h_eq : n = 145 := by omega
                  subst h_eq
                  exact ⟨2, 577, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 146 := by omega
                  subst h_eq
                  exact ⟨17, 41, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 147 := by omega
                subst h_eq
                exact ⟨3, 577, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_148_150 : n ≤ 149
              ·
                by_cases h_148_149 : n ≤ 148
                ·
                  have h_eq : n = 148 := by omega
                  subst h_eq
                  exact ⟨1, 593, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 149 := by omega
                  subst h_eq
                  exact ⟨2, 593, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 150 := by omega
                subst h_eq
                exact ⟨1, 601, by norm_num, by norm_num, by norm_num⟩
    ·
      by_cases h_151_200 : n ≤ 175
      ·
        by_cases h_151_175 : n ≤ 163
        ·
          by_cases h_151_163 : n ≤ 157
          ·
            by_cases h_151_157 : n ≤ 154
            ·
              by_cases h_151_154 : n ≤ 152
              ·
                by_cases h_151_152 : n ≤ 151
                ·
                  have h_eq : n = 151 := by omega
                  subst h_eq
                  exact ⟨2, 601, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 152 := by omega
                  subst h_eq
                  exact ⟨5, 569, by norm_num, by norm_num, by norm_num⟩
              ·
                by_cases h_153_154 : n ≤ 153
                ·
                  have h_eq : n = 153 := by omega
                  subst h_eq
                  exact ⟨1, 613, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 154 := by omega
                  subst h_eq
                  exact ⟨1, 617, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_155_157 : n ≤ 156
              ·
                by_cases h_155_156 : n ≤ 155
                ·
                  have h_eq : n = 155 := by omega
                  subst h_eq
                  exact ⟨2, 617, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 156 := by omega
                  subst h_eq
                  exact ⟨3, 613, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 157 := by omega
                subst h_eq
                exact ⟨3, 617, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_158_163 : n ≤ 160
            ·
              by_cases h_158_160 : n ≤ 159
              ·
                by_cases h_158_159 : n ≤ 158
                ·
                  have h_eq : n = 158 := by omega
                  subst h_eq
                  exact ⟨5, 593, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 159 := by omega
                  subst h_eq
                  exact ⟨4, 613, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 160 := by omega
                subst h_eq
                exact ⟨1, 641, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_161_163 : n ≤ 162
              ·
                by_cases h_161_162 : n ≤ 161
                ·
                  have h_eq : n = 161 := by omega
                  subst h_eq
                  exact ⟨2, 641, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 162 := by omega
                  subst h_eq
                  exact ⟨13, 337, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 163 := by omega
                subst h_eq
                exact ⟨1, 653, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_164_175 : n ≤ 169
          ·
            by_cases h_164_169 : n ≤ 166
            ·
              by_cases h_164_166 : n ≤ 165
              ·
                by_cases h_164_165 : n ≤ 164
                ·
                  have h_eq : n = 164 := by omega
                  subst h_eq
                  exact ⟨2, 653, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 165 := by omega
                  subst h_eq
                  exact ⟨1, 661, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 166 := by omega
                subst h_eq
                exact ⟨2, 661, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_167_169 : n ≤ 168
              ·
                by_cases h_167_168 : n ≤ 167
                ·
                  have h_eq : n = 167 := by omega
                  subst h_eq
                  exact ⟨8, 557, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 168 := by omega
                  subst h_eq
                  exact ⟨1, 673, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 169 := by omega
                subst h_eq
                exact ⟨1, 677, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_170_175 : n ≤ 172
            ·
              by_cases h_170_172 : n ≤ 171
              ·
                by_cases h_170_171 : n ≤ 170
                ·
                  have h_eq : n = 170 := by omega
                  subst h_eq
                  exact ⟨2, 677, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 171 := by omega
                  subst h_eq
                  exact ⟨3, 673, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 172 := by omega
                subst h_eq
                exact ⟨3, 677, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_173_175 : n ≤ 174
              ·
                by_cases h_173_174 : n ≤ 173
                ·
                  have h_eq : n = 173 := by omega
                  subst h_eq
                  exact ⟨5, 653, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 174 := by omega
                  subst h_eq
                  exact ⟨4, 673, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 175 := by omega
                subst h_eq
                exact ⟨1, 701, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_176_200 : n ≤ 188
        ·
          by_cases h_176_188 : n ≤ 182
          ·
            by_cases h_176_182 : n ≤ 179
            ·
              by_cases h_176_179 : n ≤ 177
              ·
                by_cases h_176_177 : n ≤ 176
                ·
                  have h_eq : n = 176 := by omega
                  subst h_eq
                  exact ⟨2, 701, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 177 := by omega
                  subst h_eq
                  exact ⟨1, 709, by norm_num, by norm_num, by norm_num⟩
              ·
                by_cases h_178_179 : n ≤ 178
                ·
                  have h_eq : n = 178 := by omega
                  subst h_eq
                  exact ⟨2, 709, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 179 := by omega
                  subst h_eq
                  exact ⟨5, 677, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_180_182 : n ≤ 181
              ·
                by_cases h_180_181 : n ≤ 180
                ·
                  have h_eq : n = 180 := by omega
                  subst h_eq
                  exact ⟨3, 709, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 181 := by omega
                  subst h_eq
                  exact ⟨4, 701, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 182 := by omega
                subst h_eq
                exact ⟨8, 617, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_183_188 : n ≤ 185
            ·
              by_cases h_183_185 : n ≤ 184
              ·
                by_cases h_183_184 : n ≤ 183
                ·
                  have h_eq : n = 183 := by omega
                  subst h_eq
                  exact ⟨1, 733, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 184 := by omega
                  subst h_eq
                  exact ⟨2, 733, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 185 := by omega
                subst h_eq
                exact ⟨5, 701, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_186_188 : n ≤ 187
              ·
                by_cases h_186_187 : n ≤ 186
                ·
                  have h_eq : n = 186 := by omega
                  subst h_eq
                  exact ⟨3, 733, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 187 := by omega
                  subst h_eq
                  exact ⟨5, 709, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 188 := by omega
                subst h_eq
                exact ⟨8, 641, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_189_200 : n ≤ 194
          ·
            by_cases h_189_194 : n ≤ 191
            ·
              by_cases h_189_191 : n ≤ 190
              ·
                by_cases h_189_190 : n ≤ 189
                ·
                  have h_eq : n = 189 := by omega
                  subst h_eq
                  exact ⟨1, 757, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 190 := by omega
                  subst h_eq
                  exact ⟨1, 761, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 191 := by omega
                subst h_eq
                exact ⟨2, 761, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_192_194 : n ≤ 193
              ·
                by_cases h_192_193 : n ≤ 192
                ·
                  have h_eq : n = 192 := by omega
                  subst h_eq
                  exact ⟨1, 769, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 193 := by omega
                  subst h_eq
                  exact ⟨1, 773, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 194 := by omega
                subst h_eq
                exact ⟨2, 773, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_195_200 : n ≤ 197
            ·
              by_cases h_195_197 : n ≤ 196
              ·
                by_cases h_195_196 : n ≤ 195
                ·
                  have h_eq : n = 195 := by omega
                  subst h_eq
                  exact ⟨3, 769, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 196 := by omega
                  subst h_eq
                  exact ⟨3, 773, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 197 := by omega
                subst h_eq
                exact ⟨8, 677, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_198_200 : n ≤ 199
              ·
                by_cases h_198_199 : n ≤ 198
                ·
                  have h_eq : n = 198 := by omega
                  subst h_eq
                  exact ⟨4, 769, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 199 := by omega
                  subst h_eq
                  exact ⟨1, 797, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 200 := by omega
                subst h_eq
                exact ⟨2, 797, by norm_num, by norm_num, by norm_num⟩
