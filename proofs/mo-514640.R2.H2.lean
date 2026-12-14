import OMAReductions.R_mo_514640_R2

-- Step mo-514640.R2.H2 of reduction mo-514640.R2.
-- The body below is the ACCEPTED root proof proofs/mo-514640.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_514640, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_mo_514640).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Problem: Dimension metric of the Hamming graph H(4,6)
-- Exact value: 10.
-- Upper bound: explicit 10-word resolving set verified via depth-11 balanced BST.
-- Lower bound: acyclic singleton/empty profile reduction (275 canonical profiles)
-- + row-symmetry-reduced MRV refutation certificate (7,066 tokens, kernel-checked).

namespace MO514640

open OMA.S_mo_514640

/-! ### Part 1: Match Counts and Upper Bound (10-word Resolving Set) -/

def matchCount (x w : Word) : Nat :=
  (if x 0 == w 0 then 1 else 0) +
  (if x 1 == w 1 then 1 else 0) +
  (if x 2 == w 2 then 1 else 0) +
  (if x 3 == w 3 then 1 else 0)

lemma hammingDist_add_matchCount (x w : Word) : hammingDist x w + matchCount x w = 4 := by
  have h1 : hammingDist x w =
      (if x 0 ≠ w 0 then 1 else 0) + (if x 1 ≠ w 1 then 1 else 0) +
      (if x 2 ≠ w 2 then 1 else 0) + (if x 3 ≠ w 3 then 1 else 0) := by
    simp [hammingDist, Finset.card_filter, Fin.sum_univ_four]
  rw [h1, matchCount]
  by_cases h0 : x 0 = w 0 <;> by_cases h1 : x 1 = w 1 <;>
  by_cases h2 : x 2 = w 2 <;> by_cases h3 : x 3 = w 3 <;>
  simp [h0, h1, h2, h3]

lemma matchCount_le_four (x w : Word) : matchCount x w ≤ 4 := by
  have := hammingDist_add_matchCount x w; omega

def mkWord (a b c d : Fin 6) : Word :=
  fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

def W10 : Fin 10 → Word
  | ⟨0, _⟩ => mkWord 1 0 2 3
  | ⟨1, _⟩ => mkWord 4 1 1 3
  | ⟨2, _⟩ => mkWord 3 3 1 1
  | ⟨3, _⟩ => mkWord 2 1 5 5
  | ⟨4, _⟩ => mkWord 1 2 0 1
  | ⟨5, _⟩ => mkWord 3 0 0 4
  | ⟨6, _⟩ => mkWord 1 5 4 5
  | ⟨7, _⟩ => mkWord 0 2 2 4
  | ⟨8, _⟩ => mkWord 4 5 5 0
  | ⟨9, _⟩ => mkWord 0 3 3 3

lemma W10_injective : Function.Injective W10 := by
  intro i j h
  have h' : ∀ c : Fin 4, W10 i c = W10 j c := fun c => congrFun h c
  revert i j h'
  decide

inductive BST where
  | leaf (v : Nat)
  | node (k : Nat) (l r : BST)

def BST.lookup : BST → Nat → Nat
  | .leaf v, _ => v
  | .node k l r, s => if s ≤ k then l.lookup s else r.lookup s

def inv10_0 : BST := (.node 15780 (.node 4005 (.node 3180 (.node 680 (.node 155 (.node 30 (.leaf 1232) (.leaf 584)) (.node 160 (.leaf 1124) (.node 285 (.leaf 476) (.leaf 1231)))) (.node 810 (.node 805 (.leaf 583) (.leaf 1123)) (.node 935 (.leaf 475) (.node 3156 (.leaf 1088) (.leaf 800))))) (.node 3830 (.node 3310 (.node 3281 (.leaf 440) (.leaf 692)) (.node 3750 (.leaf 1226) (.node 3806 (.leaf 1087) (.leaf 799)))) (.node 3880 (.node 3875 (.leaf 578) (.leaf 1118)) (.node 3931 (.leaf 439) (.node 3960 (.leaf 691) (.leaf 470)))))) (.node 7030 (.node 6306 (.node 4525 (.node 4400 (.leaf 1225) (.leaf 577)) (.node 4530 (.leaf 1117) (.node 4655 (.leaf 469) (.leaf 656)))) (.node 6900 (.node 6876 (.leaf 1082) (.leaf 794)) (.node 6956 (.leaf 655) (.node 7001 (.leaf 434) (.leaf 686))))) (.node 10026 (.node 7550 (.node 7526 (.leaf 1081) (.leaf 793)) (.node 7651 (.leaf 433) (.node 7680 (.leaf 685) (.leaf 650)))) (.node 15625 (.node 10676 (.leaf 649) (.leaf 1250)) (.node 15750 (.leaf 602) (.node 15755 (.leaf 1142) (.leaf 1235))))))) (.node 19060 (.node 16530 (.node 16275 (.node 15905 (.node 15880 (.leaf 494) (.leaf 587)) (.node 15910 (.leaf 1127) (.node 16035 (.leaf 479) (.leaf 1249)))) (.node 16400 (.node 16281 (.leaf 368) (.leaf 601)) (.node 16405 (.leaf 1141) (.node 16411 (.leaf 260) (.leaf 493))))) (.node 18876 (.node 17061 (.node 16931 (.leaf 367) (.leaf 259)) (.node 18751 (.leaf 1106) (.node 18775 (.leaf 818) (.leaf 458)))) (.node 18906 (.node 18905 (.leaf 710) (.leaf 1091)) (.node 18930 (.leaf 803) (.node 19031 (.leaf 443) (.leaf 695)))))) (.node 20001 (.node 19526 (.node 19407 (.node 19401 (.leaf 1105) (.leaf 224)) (.node 19425 (.leaf 817) (.node 19500 (.leaf 1229) (.leaf 457)))) (.node 19625 (.node 19555 (.leaf 709) (.leaf 581)) (.node 19630 (.leaf 1121) (.node 19755 (.leaf 473) (.leaf 362))))) (.node 21901 (.node 20131 (.node 20057 (.leaf 223) (.leaf 254)) (.node 20651 (.leaf 361) (.node 20781 (.leaf 253) (.leaf 674)))) (.node 22626 (.node 22056 (.leaf 659) (.node 22551 (.leaf 673) (.leaf 1085))) (.node 22650 (.leaf 797) (.node 22751 (.leaf 437) (.leaf 689))))))))
def inv10_1 : BST := (.node 81252 (.node 35652 (.node 32031 (.node 31500 (.node 23777 (.node 23127 (.leaf 218) (.leaf 217)) (.node 25776 (.leaf 653) (.node 31375 (.leaf 1253) (.leaf 605)))) (.node 31630 (.node 31505 (.leaf 1145) (.leaf 497)) (.node 31876 (.leaf 386) (.node 32006 (.leaf 278) (.leaf 371))))) (.node 34525 (.node 32526 (.node 32161 (.leaf 263) (.leaf 385)) (.node 32656 (.leaf 277) (.node 34501 (.leaf 1109) (.leaf 821)))) (.node 34655 (.node 34626 (.leaf 461) (.leaf 713)) (.node 35002 (.leaf 242) (.node 35157 (.leaf 227) (.leaf 241)))))) (.node 78256 (.node 47626 (.node 35881 (.node 35751 (.leaf 365) (.leaf 257)) (.node 37651 (.leaf 677) (.node 38877 (.leaf 221) (.leaf 389)))) (.node 50752 (.node 47756 (.leaf 281) (.leaf 245)) (.node 78126 (.leaf 1238) (.node 78251 (.leaf 590) (.leaf 1130))))) (.node 78905 (.node 78776 (.node 78381 (.leaf 482) (.leaf 1237)) (.node 78780 (.leaf 1160) (.node 78901 (.leaf 589) (.leaf 512)))) (.node 79031 (.node 78906 (.leaf 1129) (.leaf 481)) (.node 79430 (.leaf 1159) (.node 79555 (.leaf 511) (.leaf 1094))))))) (.node 84430 (.node 81930 (.node 81406 (.node 81280 (.node 81276 (.leaf 806) (.leaf 1234)) (.node 81377 (.leaf 446) (.node 81405 (.leaf 586) (.leaf 698)))) (.node 81535 (.node 81410 (.leaf 1126) (.leaf 478)) (.node 81902 (.leaf 1093) (.node 81926 (.leaf 805) (.leaf 728))))) (.node 82625 (.node 82056 (.node 82027 (.leaf 445) (.leaf 697)) (.node 82500 (.leaf 1154) (.node 82580 (.leaf 727) (.leaf 506)))) (.node 83275 (.node 83150 (.leaf 1153) (.leaf 505)) (.node 84402 (.leaf 662) (.node 84406 (.leaf 1090) (.leaf 802)))))) (.node 87556 (.node 85125 (.node 84560 (.node 84531 (.leaf 442) (.leaf 694)) (.node 85000 (.leaf 1228) (.node 85052 (.leaf 661) (.leaf 580)))) (.node 85255 (.node 85130 (.leaf 1120) (.leaf 472)) (.node 85650 (.leaf 722) (.node 86300 (.leaf 721) (.leaf 658))))) (.node 91276 (.node 88150 (.node 88126 (.leaf 1084) (.leaf 796)) (.node 88251 (.leaf 436) (.node 88280 (.leaf 688) (.leaf 652)))) (.node 94006 (.node 93876 (.leaf 1241) (.node 94001 (.leaf 593) (.leaf 1133))) (.node 94131 (.leaf 485) (.node 94375 (.leaf 1178) (.leaf 374))))))))
def inv10_2 : BST := (.node 104377 (.node 97525 (.node 95681 (.node 95025 (.node 94507 (.node 94500 (.leaf 530) (.leaf 266)) (.node 94530 (.leaf 1163) (.node 94655 (.leaf 515) (.leaf 1177)))) (.node 95031 (.node 95027 (.leaf 373) (.leaf 296)) (.node 95150 (.leaf 529) (.node 95157 (.leaf 265) (.leaf 295))))) (.node 97026 (.node 97000 (.node 96875 (.leaf 1252) (.leaf 604)) (.node 97002 (.leaf 1097) (.node 97005 (.leaf 1144) (.leaf 809)))) (.node 97130 (.node 97127 (.leaf 449) (.leaf 496)) (.node 97156 (.leaf 701) (.node 97503 (.leaf 230) (.leaf 746)))))) (.node 100001 (.node 98175 (.node 97661 (.node 97531 (.leaf 370) (.leaf 262)) (.node 97680 (.leaf 731) (.node 98153 (.leaf 229) (.leaf 745)))) (.node 98375 (.node 98250 (.leaf 1157) (.leaf 509)) (.node 98751 (.leaf 290) (.node 99401 (.leaf 289) (.leaf 1108))))) (.node 100657 (.node 100126 (.node 100025 (.leaf 820) (.leaf 460)) (.node 100152 (.leaf 665) (.node 100155 (.leaf 712) (.leaf 226)))) (.node 101381 (.node 101251 (.leaf 364) (.leaf 256)) (.node 101400 (.leaf 725) (.node 103151 (.leaf 676) (.leaf 220))))))) (.node 159501 (.node 113256 (.node 110626 (.node 110127 (.node 110125 (.leaf 1181) (.leaf 377)) (.node 110250 (.leaf 533) (.node 110257 (.leaf 269) (.leaf 314)))) (.node 111276 (.node 110781 (.leaf 299) (.leaf 313)) (.node 113126 (.leaf 388) (.node 113253 (.leaf 233) (.leaf 280))))) (.node 156876 (.node 114501 (.node 113275 (.leaf 749) (.leaf 293)) (.node 116252 (.leaf 244) (.node 126376 (.leaf 317) (.leaf 1166)))) (.node 157526 (.node 157001 (.leaf 518) (.leaf 1165)) (.node 157651 (.leaf 517) (.node 159376 (.leaf 1240) (.leaf 592)))))) (.node 162656 (.node 160155 (.node 159631 (.node 159506 (.leaf 1132) (.leaf 484)) (.node 160026 (.leaf 734) (.node 160030 (.leaf 1162) (.leaf 514)))) (.node 162502 (.node 160676 (.leaf 733) (.leaf 1096)) (.node 162526 (.leaf 808) (.node 162627 (.leaf 448) (.leaf 700))))) (.node 166900 (.node 163750 (.node 163180 (.leaf 730) (.leaf 1156)) (.node 163875 (.leaf 508) (.node 165652 (.leaf 664) (.leaf 724)))) (.node 173127 (.node 172626 (.leaf 1169) (.node 172751 (.leaf 521) (.leaf 302))) (.node 173777 (.leaf 301) (.node 175625 (.leaf 1180) (.leaf 376))))))))
def inv10_3 : BST := (.node 394380 (.node 390875 (.node 238126 (.node 178753 (.node 175757 (.node 175750 (.leaf 532) (.leaf 268)) (.node 175776 (.leaf 737) (.node 176281 (.leaf 298) (.leaf 232)))) (.node 180001 (.node 178775 (.leaf 748) (.leaf 292)) (.node 188877 (.leaf 305) (.node 191876 (.leaf 316) (.leaf 1168))))) (.node 390660 (.node 241276 (.node 238251 (.leaf 520) (.leaf 736)) (.node 254377 (.leaf 304) (.node 390655 (.leaf 1230) (.leaf 1016)))) (.node 390780 (.node 390750 (.leaf 1256) (.leaf 582)) (.node 390785 (.leaf 1122) (.node 390790 (.leaf 908) (.leaf 608)))))) (.node 393781 (.node 391400 (.node 390910 (.node 390880 (.leaf 1148) (.leaf 474)) (.node 391005 (.leaf 500) (.node 391310 (.leaf 1015) (.leaf 1255)))) (.node 391525 (.node 391440 (.leaf 907) (.leaf 607)) (.node 391530 (.leaf 1147) (.node 391655 (.leaf 499) (.leaf 1086))))) (.node 393906 (.node 393805 (.node 393786 (.leaf 872) (.leaf 798)) (.node 393876 (.leaf 1112) (.node 393900 (.leaf 824) (.leaf 438)))) (.node 394001 (.node 393935 (.leaf 690) (.leaf 464)) (.node 394030 (.leaf 716) (.node 394375 (.leaf 1224) (.leaf 1010))))))) (.node 398156 (.node 395030 (.node 394526 (.node 394500 (.node 394436 (.leaf 871) (.leaf 576)) (.node 394505 (.leaf 1116) (.node 394510 (.leaf 902) (.leaf 1111)))) (.node 394630 (.node 394550 (.leaf 823) (.leaf 468)) (.node 394651 (.leaf 463) (.node 394680 (.leaf 715) (.leaf 1009))))) (.node 397506 (.node 396931 (.node 395160 (.leaf 901) (.leaf 654)) (.node 397026 (.leaf 680) (.node 397501 (.leaf 1080) (.leaf 866)))) (.node 397626 (.node 397525 (.leaf 792) (.leaf 432)) (.node 397655 (.leaf 684) (.node 397676 (.leaf 679) (.leaf 865)))))) (.node 406500 (.node 406375 (.node 406250 (.node 400651 (.leaf 648) (.leaf 1248)) (.node 406255 (.leaf 1034) (.node 406280 (.leaf 1268) (.leaf 600)))) (.node 406385 (.node 406380 (.leaf 1140) (.leaf 926)) (.node 406405 (.leaf 620) (.node 406410 (.leaf 1019) (.leaf 1259))))) (.node 406755 (.node 406540 (.node 406505 (.leaf 492) (.leaf 911)) (.node 406625 (.leaf 611) (.node 406630 (.leaf 1151) (.leaf 503)))) (.node 406930 (.node 406905 (.leaf 1033) (.node 406906 (.leaf 366) (.leaf 1267))) (.node 407001 (.leaf 392) (.node 407035 (.leaf 925) (.leaf 258))))))))
def inv10_4 : BST := (.node 422155 (.node 410125 (.node 409530 (.node 409376 (.node 407131 (.node 407055 (.leaf 619) (.leaf 284)) (.node 407651 (.leaf 391) (.node 407781 (.leaf 283) (.leaf 1104)))) (.node 409400 (.node 409381 (.leaf 890) (.leaf 816)) (.node 409430 (.leaf 836) (.node 409501 (.leaf 456) (.leaf 708))))) (.node 409780 (.node 409626 (.node 409536 (.leaf 875) (.leaf 1115)) (.node 409650 (.leaf 827) (.node 409751 (.leaf 467) (.leaf 719)))) (.node 410031 (.node 410000 (.leaf 1262) (.leaf 889)) (.node 410032 (.leaf 222) (.node 410080 (.leaf 835) (.leaf 614)))))) (.node 412776 (.node 410650 (.node 410130 (.node 410127 (.leaf 248) (.leaf 1013)) (.node 410260 (.leaf 905) (.node 410626 (.leaf 360) (.leaf 1261)))) (.node 410775 (.node 410756 (.leaf 252) (.leaf 613)) (.node 410777 (.leaf 247) (.node 412526 (.leaf 672) (.leaf 683))))) (.node 421875 (.node 413256 (.node 413150 (.leaf 830) (.leaf 869)) (.node 413752 (.leaf 216) (.node 413800 (.leaf 829) (.leaf 1286)))) (.node 422005 (.node 422000 (.leaf 638) (.leaf 1037)) (.node 422030 (.leaf 1271) (.node 422135 (.leaf 929) (.leaf 623))))))) (.node 437625 (.node 425131 (.node 422650 (.node 422525 (.node 422501 (.leaf 384) (.leaf 1285)) (.node 422531 (.leaf 404) (.node 422631 (.leaf 276) (.leaf 637)))) (.node 422881 (.node 422751 (.leaf 395) (.leaf 287)) (.node 423181 (.leaf 403) (.node 425025 (.leaf 854) (.leaf 893))))) (.node 425875 (.node 425627 (.node 425180 (.leaf 839) (.leaf 240)) (.node 425675 (.leaf 853) (.node 425750 (.leaf 1265) (.leaf 617)))) (.node 426251 (.node 425877 (.leaf 251) (.leaf 398)) (.node 426901 (.leaf 397) (.node 428900 (.leaf 833) (.leaf 1289)))))) (.node 468876 (.node 440775 (.node 438126 (.node 437750 (.leaf 641) (.leaf 422)) (.node 438281 (.leaf 407) (.node 438776 (.leaf 421) (.leaf 857)))) (.node 453876 (.node 442001 (.leaf 401) (.leaf 425)) (.node 468751 (.leaf 1236) (.node 468756 (.leaf 1022) (.leaf 588))))) (.node 469406 (.node 468886 (.node 468881 (.leaf 1128) (.leaf 914)) (.node 469006 (.leaf 480) (.node 469405 (.leaf 1158) (.leaf 1021)))) (.node 469530 (.node 469410 (.leaf 944) (.node 469500 (.leaf 1184) (.leaf 510))) (.node 469536 (.leaf 913) (.node 469625 (.leaf 536) (.leaf 943))))))))
def inv10_5 : BST := (.node 485026 (.node 473300 (.node 472040 (.node 471901 (.node 470275 (.node 470150 (.leaf 1183) (.leaf 535)) (.node 471877 (.leaf 1092) (.node 471882 (.leaf 878) (.leaf 804)))) (.node 472000 (.node 471910 (.leaf 1018) (.leaf 1258)) (.node 472002 (.leaf 444) (.node 472031 (.leaf 696) (.leaf 910))))) (.node 472555 (.node 472130 (.node 472125 (.leaf 610) (.leaf 1150)) (.node 472255 (.leaf 502) (.node 472532 (.leaf 877) (.leaf 726)))) (.node 473125 (.node 472650 (.leaf 752) (.leaf 1152)) (.node 473130 (.leaf 938) (.node 473250 (.leaf 504) (.leaf 751)))))) (.node 476275 (.node 475150 (.node 475027 (.node 473780 (.leaf 937) (.leaf 660)) (.node 475036 (.leaf 874) (.node 475126 (.leaf 1114) (.leaf 826)))) (.node 475280 (.node 475251 (.leaf 466) (.leaf 718)) (.node 475630 (.leaf 1012) (.node 475760 (.leaf 904) (.leaf 720))))) (.node 484506 (.node 478756 (.node 478276 (.leaf 682) (.leaf 868)) (.node 484376 (.leaf 1274) (.node 484501 (.leaf 626) (.leaf 1025)))) (.node 485000 (.node 484636 (.leaf 917) (.leaf 1176)) (.node 485002 (.leaf 372) (.node 485005 (.leaf 962) (.leaf 1273))))))) (.node 488251 (.node 486401 (.node 485250 (.node 485132 (.node 485125 (.leaf 528) (.leaf 264)) (.node 485151 (.leaf 625) (.node 485160 (.leaf 947) (.leaf 1187)))) (.node 485655 (.node 485375 (.leaf 539) (.leaf 961)) (.node 485656 (.leaf 294) (.node 485751 (.leaf 320) (.leaf 319))))) (.node 487635 (.node 487526 (.node 487505 (.leaf 1036) (.leaf 842)) (.node 487530 (.leaf 1270) (.node 487632 (.leaf 881) (.leaf 928)))) (.node 488128 (.node 487655 (.leaf 622) (.leaf 228)) (.node 488150 (.leaf 744) (.node 488176 (.leaf 841) (.leaf 394)))))) (.node 494400 (.node 490631 (.node 488400 (.node 488381 (.leaf 286) (.leaf 755)) (.node 488880 (.leaf 941) (.node 489376 (.leaf 288) (.leaf 892)))) (.node 491250 (.node 490680 (.leaf 838) (.leaf 1264)) (.node 491375 (.leaf 616) (.node 491377 (.leaf 250) (.leaf 832))))) (.node 501251 (.node 500251 (.node 500126 (.leaf 1277) (.leaf 629)) (.node 500627 (.leaf 410) (.node 500755 (.leaf 965) (.leaf 312)))) (.node 503125 (.node 501277 (.leaf 409) (.node 501501 (.leaf 323) (.leaf 1288))) (.node 503250 (.leaf 640) (.node 503276 (.leaf 845) (.leaf 406))))))))
def inv10_6 : BST := (.node 784525 (.node 565626 (.node 550136 (.node 547501 (.node 507501 (.node 506275 (.leaf 856) (.leaf 400)) (.node 516377 (.leaf 413) (.node 519376 (.leaf 424) (.leaf 1164)))) (.node 547626 (.node 547506 (.leaf 950) (.leaf 516)) (.node 548156 (.leaf 949) (.node 550006 (.leaf 1024) (.leaf 916))))) (.node 553132 (.node 550660 (.node 550651 (.leaf 732) (.leaf 946)) (.node 550750 (.leaf 1186) (.node 550875 (.leaf 538) (.leaf 880)))) (.node 554380 (.node 553900 (.leaf 754) (.leaf 940)) (.node 563256 (.leaf 953) (.node 563752 (.leaf 300) (.leaf 1276)))))) (.node 781415 (.node 581877 (.node 566255 (.node 565751 (.leaf 628) (.leaf 964)) (.node 567001 (.leaf 322) (.node 568776 (.leaf 844) (.leaf 412)))) (.node 781285 (.node 628756 (.leaf 952) (.leaf 1014)) (.node 781375 (.leaf 1254) (.node 781380 (.leaf 1040) (.leaf 906))))) (.node 782030 (.node 781505 (.node 781500 (.leaf 606) (.leaf 1146)) (.node 781510 (.leaf 932) (.node 781630 (.leaf 498) (.leaf 1039)))) (.node 784411 (.node 782160 (.leaf 931) (.leaf 870)) (.node 784501 (.leaf 1110) (.node 784506 (.leaf 896) (.leaf 822))))))) (.node 797756 (.node 796910 (.node 785156 (.node 784655 (.node 784626 (.leaf 462) (.leaf 714)) (.node 785005 (.leaf 1008) (.node 785135 (.leaf 900) (.leaf 895)))) (.node 788131 (.node 787651 (.leaf 678) (.leaf 864)) (.node 796880 (.leaf 1032) (.node 796905 (.leaf 1266) (.leaf 1052))))) (.node 797130 (.node 797010 (.node 797000 (.leaf 1292) (.leaf 924)) (.node 797030 (.leaf 618) (.node 797125 (.leaf 644) (.leaf 1043)))) (.node 797560 (.node 797260 (.leaf 935) (.leaf 1051)) (.node 797626 (.leaf 390) (.node 797650 (.leaf 1291) (.leaf 282)))))) (.node 800800 (.node 800256 (.node 800006 (.node 797775 (.leaf 643) (.leaf 888)) (.node 800055 (.leaf 834) (.node 800150 (.leaf 860) (.leaf 899)))) (.node 800630 (.node 800625 (.leaf 1260) (.leaf 1046)) (.node 800750 (.leaf 612) (.node 800752 (.leaf 246) (.leaf 859))))) (.node 812625 (.node 803775 (.node 801280 (.leaf 1045) (.leaf 828)) (.node 812500 (.leaf 1284) (.node 812505 (.leaf 1070) (.leaf 636)))) (.node 812875 (.node 812660 (.leaf 1055) (.node 812750 (.leaf 1295) (.leaf 647))) (.node 813155 (.leaf 1069) (.node 813156 (.leaf 402) (.leaf 428))))))))
def inv10_7 : BST := (.node 941380 (.node 863755 (.node 859511 (.node 816876 (.node 815650 (.node 813901 (.leaf 427) (.leaf 852)) (.node 815900 (.leaf 863) (.node 816380 (.leaf 1049) (.leaf 396)))) (.node 828751 (.node 828255 (.leaf 1073) (.leaf 420)) (.node 829001 (.leaf 431) (.node 859381 (.leaf 1020) (.leaf 912))))) (.node 860780 (.node 860125 (.node 860035 (.leaf 942) (.leaf 1182)) (.node 860130 (.leaf 968) (.node 860250 (.leaf 534) (.leaf 967)))) (.node 862630 (.node 862507 (.leaf 876) (.leaf 1042)) (.node 862760 (.leaf 934) (.node 863275 (.leaf 750) (.leaf 936)))))) (.node 878160 (.node 875630 (.node 875001 (.node 865756 (.leaf 898) (.leaf 1272)) (.node 875006 (.leaf 1058) (.node 875126 (.leaf 624) (.leaf 960)))) (.node 875880 (.node 875656 (.leaf 1057) (.leaf 971)) (.node 876376 (.leaf 318) (.node 878151 (.leaf 840) (.leaf 1054))))) (.node 890756 (.node 878375 (.node 878250 (.leaf 1294) (.leaf 646)) (.node 881400 (.leaf 862) (.node 881880 (.leaf 1048) (.leaf 1061)))) (.node 893755 (.node 891252 (.leaf 408) (.leaf 1072)) (.node 894501 (.leaf 430) (.node 938131 (.leaf 948) (.leaf 970))))))) (.node 1953161 (.node 1190775 (.node 1187535 (.node 1172005 (.node 956256 (.leaf 1060) (.leaf 1038)) (.node 1172135 (.leaf 930) (.node 1175131 (.leaf 894) (.leaf 1050)))) (.node 1187630 (.node 1187625 (.leaf 1290) (.leaf 1076)) (.node 1187750 (.leaf 642) (.node 1188280 (.leaf 1075) (.leaf 858))))) (.node 1250755 (.node 1203130 (.node 1191255 (.leaf 1044) (.leaf 1068)) (.node 1203380 (.leaf 1079) (.node 1203876 (.leaf 426) (.leaf 966)))) (.node 1268880 (.node 1265631 (.leaf 1056) (.leaf 1078)) (.node 1578255 (.leaf 1074) (.node 1953125 (.leaf 1244) (.leaf 1233)))))) (.node 1953830 (.node 1953291 (.node 1953250 (.node 1953180 (.leaf 1196) (.leaf 596)) (.node 1953255 (.leaf 1136) (.node 1953286 (.leaf 585) (.leaf 1125)))) (.node 1953380 (.node 1953305 (.leaf 548) (.leaf 488)) (.node 1953416 (.leaf 477) (.node 1953775 (.leaf 1243) (.leaf 1195))))) (.node 1956251 (.node 1953905 (.node 1953900 (.leaf 595) (.leaf 1135)) (.node 1953955 (.leaf 547) (.node 1954030 (.leaf 487) (.leaf 1100)))) (.node 1956311 (.node 1956275 (.leaf 812) (.node 1956287 (.leaf 1089) (.leaf 801))) (.node 1956330 (.leaf 764) (.node 1956376 (.leaf 452) (.leaf 704))))))))
def inv10_8 : BST := (.node 1969425 (.node 1960050 (.node 1957025 (.node 1956901 (.node 1956441 (.node 1956412 (.leaf 441) (.leaf 693)) (.node 1956881 (.leaf 1227) (.node 1956900 (.leaf 1190) (.leaf 1099)))) (.node 1956980 (.node 1956925 (.leaf 811) (.leaf 763)) (.node 1957006 (.leaf 579) (.node 1957011 (.leaf 1119) (.leaf 542))))) (.node 1957675 (.node 1957055 (.node 1957026 (.leaf 451) (.leaf 703)) (.node 1957136 (.leaf 471) (.node 1957550 (.leaf 1189) (.leaf 541)))) (.node 1959437 (.node 1959401 (.leaf 668) (.leaf 657)) (.node 1960007 (.leaf 1083) (.node 1960031 (.leaf 795) (.leaf 758)))))) (.node 1968886 (.node 1963157 (.node 1960132 (.node 1960051 (.leaf 667) (.leaf 435)) (.node 1960161 (.leaf 687) (.node 1960700 (.leaf 757) (.leaf 651)))) (.node 1968775 (.node 1968756 (.leaf 1251) (.leaf 1214)) (.node 1968875 (.leaf 1247) (.node 1968881 (.leaf 603) (.leaf 1143))))) (.node 1969011 (.node 1968930 (.node 1968900 (.leaf 566) (.leaf 1199)) (.node 1969000 (.leaf 599) (.node 1969005 (.leaf 1139) (.leaf 495)))) (.node 1969130 (.node 1969055 (.leaf 551) (.leaf 491)) (.node 1969376 (.leaf 380) (.node 1969412 (.leaf 369) (.leaf 1213))))))) (.node 1972575 (.node 1971925 (.node 1970026 (.node 1969506 (.node 1969431 (.leaf 332) (.leaf 272)) (.node 1969542 (.leaf 261) (.node 1969550 (.leaf 565) (.leaf 379)))) (.node 1970156 (.node 1970081 (.leaf 331) (.leaf 271)) (.node 1971882 (.leaf 1107) (.node 1971906 (.leaf 819) (.leaf 782))))) (.node 1972080 (.node 1972007 (.node 1972001 (.leaf 1103) (.leaf 459)) (.node 1972025 (.leaf 815) (.node 1972036 (.leaf 711) (.leaf 767)))) (.node 1972155 (.node 1972126 (.leaf 455) (.leaf 707)) (.node 1972502 (.leaf 236) (.node 1972538 (.leaf 225) (.leaf 781)))))) (.node 1975800 (.node 1973152 (.node 1972775 (.node 1972650 (.leaf 1193) (.leaf 545)) (.node 1973132 (.leaf 363) (.node 1973151 (.leaf 326) (.leaf 235)))) (.node 1973801 (.node 1973262 (.leaf 255) (.leaf 325)) (.node 1975032 (.leaf 675) (.node 1975151 (.leaf 671) (.leaf 761))))) (.node 1985026 (.node 1984525 (.node 1976258 (.leaf 219) (.leaf 1217)) (.node 1984650 (.leaf 569) (.node 1985007 (.leaf 387) (.leaf 350)))) (.node 1985181 (.node 1985126 (.leaf 383) (.node 1985137 (.leaf 279) (.leaf 335))) (.node 1985256 (.leaf 275) (.node 1985676 (.leaf 349) (.leaf 785))))))))
def inv10_9 : BST := (.node 2035130 (.node 2032060 (.node 2031401 (.node 2031257 (.node 1988252 (.node 1988133 (.leaf 243) (.leaf 239)) (.node 1988901 (.leaf 329) (.node 2000776 (.leaf 353) (.leaf 1239)))) (.node 2031280 (.node 2031276 (.leaf 1202) (.leaf 152)) (.node 2031382 (.leaf 591) (.node 2031387 (.leaf 1131) (.leaf 554))))) (.node 2031926 (.node 2031512 (.node 2031410 (.leaf 44) (.leaf 483)) (.node 2031875 (.leaf 1172) (.node 2031911 (.leaf 1161) (.leaf 1201)))) (.node 2032000 (.node 2031930 (.leaf 151) (.leaf 524)) (.node 2032036 (.leaf 513) (.node 2032051 (.leaf 553) (.leaf 43)))))) (.node 2034505 (.node 2034406 (.node 2032650 (.node 2032525 (.leaf 1171) (.leaf 523)) (.node 2034375 (.leaf 1246) (.node 2034383 (.leaf 1095) (.leaf 8)))) (.node 2034426 (.node 2034407 (.leaf 807) (.leaf 770)) (.node 2034430 (.leaf 1198) (.node 2034500 (.leaf 598) (.leaf 1138))))) (.node 2035000 (.node 2034537 (.node 2034508 (.leaf 447) (.leaf 699)) (.node 2034555 (.leaf 550) (.node 2034630 (.leaf 490) (.leaf 146)))) (.node 2035056 (.node 2035025 (.leaf 740) (.leaf 7)) (.node 2035061 (.leaf 729) (.node 2035076 (.leaf 769) (.leaf 38))))))) (.node 2047005 (.node 2037626 (.node 2035780 (.node 2035650 (.node 2035631 (.leaf 1155) (.leaf 145)) (.node 2035675 (.leaf 739) (.node 2035756 (.leaf 507) (.leaf 37)))) (.node 2037525 (.node 2037501 (.leaf 1102) (.leaf 814)) (.node 2037533 (.leaf 663) (.node 2037580 (.leaf 766) (.leaf 454))))) (.node 2038776 (.node 2038126 (.node 2037655 (.leaf 706) (.leaf 2)) (.node 2038150 (.leaf 1192) (.node 2038275 (.leaf 544) (.leaf 1)))) (.node 2040651 (.node 2038781 (.leaf 723) (.leaf 670)) (.node 2041300 (.leaf 760) (.node 2046875 (.leaf 170) (.leaf 62)))))) (.node 2047631 (.node 2047506 (.node 2047030 (.node 2047026 (.leaf 1205) (.leaf 155)) (.node 2047151 (.leaf 557) (.node 2047160 (.leaf 47) (.leaf 1179)))) (.node 2047525 (.node 2047508 (.leaf 375) (.leaf 169)) (.node 2047527 (.leaf 338) (.node 2047625 (.leaf 1175) (.leaf 531))))) (.node 2048162 (.node 2047655 (.node 2047638 (.leaf 267) (.leaf 61)) (.node 2047750 (.leaf 527) (.node 2048126 (.leaf 308) (.leaf 297)))) (.node 2050001 (.node 2048177 (.leaf 337) (.node 2048776 (.leaf 307) (.leaf 26))) (.node 2050025 (.leaf 1216) (.node 2050150 (.leaf 568) (.leaf 11))))))))
def inv10_10 : BST := (.node 2113750 (.node 2063876 (.node 2050880 (.node 2050656 (.node 2050626 (.node 2050176 (.leaf 773) (.leaf 382)) (.node 2050634 (.leaf 231) (.node 2050651 (.leaf 25) (.leaf 747)))) (.node 2050750 (.node 2050681 (.leaf 334) (.leaf 149)) (.node 2050756 (.leaf 274) (.node 2050775 (.leaf 743) (.leaf 41))))) (.node 2054401 (.node 2053175 (.node 2051882 (.leaf 291) (.leaf 784)) (.node 2053752 (.leaf 238) (.node 2053876 (.leaf 5) (.leaf 328)))) (.node 2062755 (.node 2062625 (.leaf 173) (.leaf 65)) (.node 2063277 (.leaf 341) (.node 2063757 (.leaf 315) (.leaf 311)))))) (.node 2110680 (.node 2110007 (.node 2066276 (.node 2065751 (.leaf 29) (.leaf 352)) (.node 2109376 (.leaf 158) (.node 2109506 (.leaf 50) (.leaf 1167)))) (.node 2110030 (.node 2110026 (.leaf 157) (.leaf 80)) (.node 2110132 (.leaf 519) (.node 2110156 (.leaf 49) (.leaf 79))))) (.node 2112660 (.node 2112526 (.node 2112502 (.leaf 14) (.leaf 1204)) (.node 2112530 (.leaf 154) (.node 2112651 (.leaf 556) (.leaf 46)))) (.node 2113152 (.node 2113125 (.leaf 1174) (.leaf 13)) (.node 2113157 (.leaf 735) (.node 2113250 (.leaf 526) (.leaf 74))))))) (.node 2131251 (.node 2125625 (.node 2116275 (.node 2115656 (.node 2114400 (.leaf 73) (.leaf 10)) (.node 2115676 (.leaf 772) (.node 2116250 (.leaf 148) (.leaf 742)))) (.node 2119376 (.node 2116380 (.leaf 40) (.leaf 4)) (.node 2125126 (.leaf 161) (.node 2125256 (.leaf 53) (.leaf 98))))) (.node 2128252 (.node 2126258 (.node 2125780 (.leaf 83) (.leaf 303)) (.node 2126275 (.leaf 97) (.node 2128125 (.leaf 172) (.leaf 17)))) (.node 2128777 (.node 2128255 (.leaf 64) (.leaf 340)) (.node 2129376 (.leaf 310) (.node 2129500 (.leaf 77) (.leaf 28)))))) (.node 2206875 (.node 2190756 (.node 2188126 (.node 2141375 (.leaf 101) (.leaf 86)) (.node 2188776 (.leaf 85) (.node 2190626 (.leaf 160) (.leaf 52)))) (.node 2193752 (.node 2191280 (.leaf 82) (.leaf 16)) (.node 2195000 (.leaf 76) (.node 2203876 (.leaf 89) (.leaf 100))))) (.node 2343805 (.node 2343750 (.node 2269376 (.leaf 88) (.leaf 1242)) (.node 2343755 (.leaf 1028) (.node 2343791 (.leaf 1017) (.leaf 1194)))) (.node 2343880 (.node 2343810 (.leaf 980) (.node 2343875 (.leaf 594) (.leaf 1134))) (.node 2343881 (.leaf 1257) (.node 2343885 (.leaf 920) (.leaf 1220))))))))
def inv10_11 : BST := (.node 2359405 (.node 2347030 (.node 2344535 (.node 2344011 (.node 2343930 (.node 2343921 (.leaf 909) (.leaf 546)) (.node 2344005 (.leaf 486) (.node 2344006 (.leaf 609) (.leaf 1149)))) (.node 2344136 (.node 2344025 (.leaf 572) (.leaf 501)) (.node 2344405 (.leaf 1027) (.node 2344460 (.leaf 979) (.leaf 919))))) (.node 2346900 (.node 2344675 (.node 2344550 (.leaf 1219) (.leaf 571)) (.node 2346876 (.leaf 1098) (.node 2346881 (.leaf 884) (.leaf 810)))) (.node 2346955 (.node 2346917 (.leaf 873) (.leaf 762)) (.node 2347001 (.leaf 450) (.node 2347007 (.leaf 1113) (.leaf 702)))))) (.node 2347650 (.node 2347511 (.node 2347050 (.node 2347031 (.leaf 825) (.leaf 788)) (.node 2347132 (.leaf 465) (.node 2347161 (.leaf 717) (.leaf 1011)))) (.node 2347530 (.node 2347525 (.leaf 1188) (.leaf 974)) (.node 2347531 (.leaf 883) (.node 2347641 (.leaf 903) (.leaf 540))))) (.node 2350637 (.node 2348180 (.node 2347700 (.leaf 787) (.leaf 973)) (.node 2350026 (.leaf 666) (.node 2350157 (.leaf 681) (.leaf 867)))) (.node 2359375 (.node 2350675 (.leaf 756) (.leaf 1280)) (.node 2359386 (.leaf 1035) (.node 2359400 (.leaf 1212) (.leaf 998))))))) (.node 2360801 (.node 2359775 (.node 2359525 (.node 2359500 (.node 2359411 (.leaf 1269) (.leaf 632)) (.node 2359505 (.leaf 1031) (.node 2359516 (.leaf 927) (.leaf 564)))) (.node 2359560 (.node 2359536 (.leaf 621) (.leaf 983)) (.node 2359635 (.leaf 923) (.node 2359650 (.leaf 1223) (.leaf 575))))) (.node 2360131 (.node 2360025 (.node 2360001 (.leaf 378) (.leaf 1279)) (.node 2360055 (.leaf 997) (.node 2360056 (.leaf 330) (.leaf 270)))) (.node 2360150 (.node 2360132 (.leaf 393) (.leaf 631)) (.node 2360151 (.leaf 356) (.node 2360262 (.leaf 285) (.leaf 355)))))) (.node 2363256 (.node 2362631 (.node 2362525 (.node 2362512 (.leaf 891) (.leaf 848)) (.node 2362550 (.leaf 780) (.node 2362561 (.leaf 837) (.leaf 887)))) (.node 2363127 (.node 2362800 (.leaf 791) (.leaf 234)) (.node 2363131 (.leaf 1263) (.node 2363175 (.leaf 847) (.leaf 615))))) (.node 2375006 (.node 2363280 (.node 2363258 (.leaf 249) (.leaf 977)) (.node 2363776 (.leaf 324) (.node 2366281 (.leaf 831) (.leaf 1287)))) (.node 2375155 (.node 2375125 (.leaf 1283) (.node 2375131 (.leaf 639) (.leaf 1001))) (.node 2375250 (.leaf 635) (.node 2375626 (.leaf 416) (.leaf 348))))))))
def inv10_12 : BST := (.node 2425776 (.node 2422541 (.node 2421901 (.node 2378275 (.node 2375901 (.node 2375662 (.leaf 405) (.leaf 359)) (.node 2376276 (.leaf 415) (.node 2378156 (.leaf 855) (.leaf 851)))) (.node 2391257 (.node 2379382 (.leaf 399) (.leaf 423)) (.node 2391376 (.leaf 419) (.node 2421887 (.leaf 1023) (.leaf 1200))))) (.node 2422026 (.node 2421906 (.node 2421905 (.leaf 150) (.leaf 986)) (.node 2422000 (.leaf 176) (.node 2422017 (.leaf 915) (.leaf 552)))) (.node 2422130 (.node 2422035 (.leaf 42) (.leaf 68)) (.node 2422500 (.leaf 1170) (.node 2422505 (.leaf 956) (.leaf 945)))))) (.node 2425031 (.node 2422756 (.node 2422625 (.node 2422556 (.leaf 985) (.leaf 522)) (.node 2422631 (.leaf 1185) (.node 2422650 (.leaf 175) (.leaf 537)))) (.node 2423155 (.node 2422780 (.leaf 67) (.leaf 955)) (.node 2425005 (.leaf 1030) (.node 2425013 (.leaf 879) (.leaf 6))))) (.node 2425150 (.node 2425060 (.node 2425051 (.leaf 768) (.leaf 982)) (.node 2425126 (.leaf 32) (.node 2425135 (.leaf 922) (.leaf 1222)))) (.node 2425625 (.node 2425275 (.leaf 574) (.leaf 144)) (.node 2425650 (.leaf 738) (.node 2425755 (.leaf 36) (.leaf 31))))))) (.node 2438882 (.node 2437630 (.node 2428751 (.node 2426261 (.node 2425781 (.leaf 753) (.leaf 939)) (.node 2428131 (.leaf 886) (.node 2428300 (.leaf 790) (.leaf 0)))) (.node 2437500 (.node 2428780 (.leaf 976) (.leaf 168)) (.node 2437507 (.leaf 1275) (.node 2437530 (.leaf 188) (.leaf 60))))) (.node 2438136 (.node 2437656 (.node 2437632 (.leaf 627) (.leaf 989)) (.node 2437750 (.leaf 179) (.node 2437880 (.leaf 71) (.leaf 963)))) (.node 2438180 (.node 2438152 (.leaf 336) (.leaf 187)) (.node 2438255 (.leaf 959) (.node 2438751 (.leaf 306) (.leaf 321)))))) (.node 2443775 (.node 2440750 (.node 2440626 (.node 2440625 (.leaf 1282) (.leaf 24)) (.node 2440655 (.leaf 1000) (.node 2440657 (.leaf 843) (.leaf 634)))) (.node 2441250 (.node 2440876 (.leaf 35) (.leaf 182)) (.node 2441401 (.leaf 358) (.node 2441900 (.leaf 181) (.leaf 850))))) (.node 2456876 (.node 2453280 (.node 2453125 (.leaf 206) (.leaf 191)) (.node 2453758 (.leaf 411) (.node 2453775 (.leaf 205) (.leaf 418)))) (.node 2500001 (.node 2457000 (.leaf 185) (.node 2468875 (.leaf 209) (.leaf 156))) (.node 2500131 (.leaf 48) (.node 2500637 (.leaf 951) (.leaf 78))))))))
def inv10_13 : BST := (.node 2750256 (.node 2596876 (.node 2515626 (.node 2503250 (.node 2501400 (.node 2500750 (.leaf 104) (.leaf 103)) (.node 2503127 (.leaf 12) (.node 2503156 (.leaf 988) (.leaf 178)))) (.node 2503755 (.node 2503380 (.leaf 70) (.leaf 958)) (.node 2504375 (.leaf 72) (.node 2506376 (.leaf 34) (.leaf 194))))) (.node 2522500 (.node 2516276 (.node 2516250 (.leaf 96) (.leaf 193)) (.node 2516500 (.leaf 107) (.node 2518780 (.leaf 190) (.leaf 184)))) (.node 2534375 (.node 2531376 (.leaf 197) (.leaf 208)) (.node 2578751 (.leaf 84) (.node 2582000 (.leaf 106) (.leaf 196)))))) (.node 2737506 (.node 2734525 (.node 2734435 (.node 2734380 (.leaf 1026) (.leaf 978)) (.node 2734510 (.leaf 918) (.node 2734511 (.leaf 1041) (.leaf 1218)))) (.node 2734641 (.node 2734530 (.leaf 1004) (.leaf 933)) (.node 2734650 (.leaf 570) (.node 2735180 (.leaf 1003) (.leaf 882))))) (.node 2750005 (.node 2737675 (.node 2737637 (.leaf 897) (.leaf 786)) (.node 2738155 (.leaf 972) (.node 2750000 (.leaf 1278) (.leaf 1064)))) (.node 2750041 (.node 2750030 (.leaf 996) (.leaf 1053)) (.node 2750125 (.leaf 630) (.node 2750131 (.leaf 1293) (.leaf 645))))))) (.node 2828250 (.node 2766382 (.node 2753281 (.node 2750655 (.node 2750280 (.leaf 1007) (.leaf 1063)) (.node 2750776 (.leaf 354) (.node 2753150 (.leaf 846) (.leaf 861)))) (.node 2765636 (.node 2753761 (.leaf 1047) (.leaf 1071)) (.node 2765755 (.leaf 1067) (.node 2766251 (.leaf 414) (.leaf 429))))) (.node 2813261 (.node 2812625 (.node 2812531 (.leaf 984) (.leaf 174)) (.node 2812755 (.leaf 66) (.node 2813130 (.leaf 954) (.leaf 969)))) (.node 2815780 (.node 2815751 (.leaf 30) (.leaf 1006)) (.node 2828137 (.leaf 1059) (.node 2828155 (.leaf 186) (.leaf 212)))))) (.node 3140630 (.node 2844000 (.node 2831255 (.node 2828900 (.leaf 211) (.leaf 1066)) (.node 2831875 (.leaf 180) (.node 2843750 (.leaf 204) (.leaf 215)))) (.node 2906251 (.node 2891375 (.leaf 102) (.leaf 192)) (.node 2909500 (.leaf 214) (.node 3125155 (.leaf 1002) (.leaf 1062))))) (.node 3906311 (.node 3218875 (.node 3140761 (.leaf 1077) (.leaf 210)) (.node 3906256 (.leaf 1245) (.node 3906275 (.leaf 1208) (.leaf 1197)))) (.node 3906400 (.node 3906381 (.leaf 597) (.node 3906386 (.leaf 1137) (.leaf 560))) (.node 3906436 (.leaf 549) (.node 3906511 (.leaf 489) (.leaf 1207))))))))
def inv10_14 : BST := (.node 3987501 (.node 3922637 (.node 3910156 (.node 3909461 (.node 3909382 (.node 3907050 (.leaf 559) (.leaf 1101)) (.node 3909406 (.leaf 813) (.node 3909425 (.leaf 776) (.leaf 765)))) (.node 3909536 (.node 3909507 (.leaf 453) (.leaf 705)) (.node 3910031 (.leaf 1191) (.node 3910075 (.leaf 775) (.leaf 543))))) (.node 3922031 (.node 3913181 (.node 3912532 (.leaf 669) (.leaf 759)) (.node 3921906 (.leaf 1215) (.node 3922025 (.leaf 1211) (.leaf 567)))) (.node 3922507 (.node 3922150 (.leaf 563) (.leaf 381)) (.node 3922526 (.leaf 344) (.node 3922562 (.leaf 333) (.leaf 273)))))) (.node 3984411 (.node 3926282 (.node 3925056 (.node 3923176 (.leaf 343) (.leaf 783)) (.node 3925175 (.leaf 779) (.node 3925633 (.leaf 237) (.leaf 327)))) (.node 3938276 (.node 3938157 (.leaf 351) (.leaf 347)) (.node 3984375 (.leaf 164) (.node 3984407 (.leaf 1203) (.leaf 153))))) (.node 3985006 (.node 3984505 (.node 3984430 (.leaf 116) (.leaf 56)) (.node 3984532 (.leaf 555) (.node 3984541 (.leaf 45) (.leaf 1173)))) (.node 3985080 (.node 3985025 (.leaf 163) (.leaf 115)) (.node 3985131 (.leaf 525) (.node 3985155 (.leaf 55) (.leaf 20))))))) (.node 4000675 (.node 3988800 (.node 3988131 (.node 3987537 (.node 3987525 (.leaf 1210) (.leaf 9)) (.node 3987557 (.leaf 771) (.node 3987650 (.leaf 562) (.leaf 147)))) (.node 3988151 (.node 3988150 (.leaf 110) (.leaf 19)) (.node 3988156 (.leaf 741) (.node 3988261 (.leaf 39) (.leaf 109))))) (.node 4000125 (.node 3991257 (.node 3990675 (.leaf 778) (.leaf 3)) (.node 4000006 (.leaf 171) (.node 4000025 (.leaf 134) (.leaf 167)))) (.node 4000180 (.node 4000136 (.leaf 63) (.leaf 119)) (.node 4000255 (.leaf 59) (.node 4000658 (.leaf 339) (.leaf 133)))))) (.node 4063125 (.node 4003900 (.node 4003132 (.node 4001257 (.leaf 309) (.leaf 27)) (.node 4003251 (.leaf 23) (.node 4003776 (.leaf 346) (.leaf 113)))) (.node 4062507 (.node 4015775 (.leaf 137) (.leaf 159)) (.node 4062526 (.leaf 122) (.node 4062637 (.leaf 51) (.leaf 92))))) (.node 4065633 (.node 4063176 (.node 4063161 (.leaf 81) (.leaf 121)) (.node 4063775 (.leaf 91) (.node 4065625 (.leaf 166) (.leaf 15)))) (.node 4066881 (.node 4065680 (.leaf 118) (.node 4065755 (.leaf 58) (.leaf 75))) (.node 4068751 (.leaf 22) (.node 4069400 (.leaf 112) (.leaf 125))))))))
def inv10_15 : BST := (.node 4378775 (.node 4312506 (.node 4296941 (.node 4143776 (.node 4078875 (.node 4078756 (.leaf 99) (.leaf 95)) (.node 4081275 (.leaf 136) (.node 4141257 (.leaf 87) (.leaf 124)))) (.node 4296886 (.node 4144375 (.leaf 94) (.leaf 1029)) (.node 4296900 (.leaf 1206) (.node 4296905 (.leaf 992) (.leaf 981))))) (.node 4297555 (.node 4297025 (.node 4297016 (.leaf 921) (.leaf 558)) (.node 4297031 (.leaf 1221) (.node 4297156 (.leaf 573) (.leaf 991)))) (.node 4300050 (.node 4300012 (.leaf 885) (.leaf 774)) (.node 4300181 (.leaf 789) (.node 4300661 (.leaf 975) (.leaf 1281)))))) (.node 4375055 (.node 4313282 (.node 4312631 (.node 4312536 (.leaf 999) (.leaf 633)) (.node 4312655 (.leaf 995) (.node 4313151 (.leaf 342) (.leaf 357)))) (.node 4328757 (.node 4315656 (.leaf 849) (.leaf 417)) (.node 4375000 (.leaf 162) (.node 4375037 (.leaf 987) (.leaf 114))))) (.node 4375636 (.node 4375131 (.node 4375130 (.leaf 54) (.leaf 177)) (.node 4375150 (.leaf 140) (.node 4375261 (.leaf 69) (.leaf 957)))) (.node 4378126 (.node 4375800 (.leaf 139) (.leaf 18)) (.node 4378155 (.leaf 994) (.node 4378257 (.leaf 33) (.leaf 108))))))) (.node 4781381 (.node 4453750 (.node 4391275 (.node 4390650 (.node 4390625 (.leaf 200) (.leaf 132)) (.node 4390661 (.leaf 189) (.node 4390900 (.leaf 143) (.leaf 199)))) (.node 4406256 (.node 4394381 (.leaf 183) (.leaf 207)) (.node 4406375 (.leaf 203) (.node 4453151 (.leaf 120) (.leaf 90))))) (.node 4687530 (.node 4456400 (.node 4453881 (.leaf 105) (.leaf 142)) (.node 4468757 (.leaf 195) (.node 4471875 (.leaf 202) (.leaf 990)))) (.node 4703136 (.node 4687661 (.leaf 1005) (.leaf 1065)) (.node 4765775 (.leaf 138) (.node 4781250 (.leaf 198) (.leaf 213)))))) (.node 5940632 (.node 5937506 (.node 5859531 (.node 5859406 (.leaf 1209) (.leaf 561)) (.node 5862556 (.leaf 777) (.node 5875657 (.leaf 345) (.leaf 165)))) (.node 5937561 (.node 5937525 (.leaf 128) (.leaf 117)) (.node 5937636 (.leaf 57) (.node 5938175 (.leaf 127) (.leaf 21))))) (.node 6016256 (.node 5953156 (.node 5941281 (.leaf 111) (.leaf 135)) (.node 5953275 (.leaf 131) (.node 6015657 (.leaf 123) (.leaf 93)))) (.node 6328150 (.node 6018775 (.leaf 130) (.node 6250036 (.leaf 993) (.leaf 126))) (.node 6328281 (.leaf 141) (.node 6343756 (.leaf 201) (.leaf 129))))))))
def inv10 : BST := (.node 1956405 (.node 407036 (.node 94377 (.node 22780 inv10_0 inv10_1) (.node 175627 inv10_2 inv10_3)) (.node 503781 (.node 470060 inv10_4 inv10_5) (.node 813251 inv10_6 inv10_7))) (.node 2375651 (.node 2050156 (.node 1987675 inv10_8 inv10_9) (.node 2343900 inv10_10 inv10_11)) (.node 3906925 (.node 2500655 inv10_12 inv10_13) (.node 4078276 inv10_14 inv10_15))))

def sig10 (u : Nat) : Nat :=
  let x0 := u / 216; let x1 := (u / 36) % 6; let x2 := (u / 6) % 6; let x3 := u % 6
  ((if x0 == 1 then 1 else 0) + (if x1 == 0 then 1 else 0) + (if x2 == 2 then 1 else 0) + (if x3 == 3 then 1 else 0)) * 1 +
  ((if x0 == 4 then 1 else 0) + (if x1 == 1 then 1 else 0) + (if x2 == 1 then 1 else 0) + (if x3 == 3 then 1 else 0)) * 5 +
  ((if x0 == 3 then 1 else 0) + (if x1 == 3 then 1 else 0) + (if x2 == 1 then 1 else 0) + (if x3 == 1 then 1 else 0)) * 25 +
  ((if x0 == 2 then 1 else 0) + (if x1 == 1 then 1 else 0) + (if x2 == 5 then 1 else 0) + (if x3 == 5 then 1 else 0)) * 125 +
  ((if x0 == 1 then 1 else 0) + (if x1 == 2 then 1 else 0) + (if x2 == 0 then 1 else 0) + (if x3 == 1 then 1 else 0)) * 625 +
  ((if x0 == 3 then 1 else 0) + (if x1 == 0 then 1 else 0) + (if x2 == 0 then 1 else 0) + (if x3 == 4 then 1 else 0)) * 3125 +
  ((if x0 == 1 then 1 else 0) + (if x1 == 5 then 1 else 0) + (if x2 == 4 then 1 else 0) + (if x3 == 5 then 1 else 0)) * 15625 +
  ((if x0 == 0 then 1 else 0) + (if x1 == 2 then 1 else 0) + (if x2 == 2 then 1 else 0) + (if x3 == 4 then 1 else 0)) * 78125 +
  ((if x0 == 4 then 1 else 0) + (if x1 == 5 then 1 else 0) + (if x2 == 5 then 1 else 0) + (if x3 == 0 then 1 else 0)) * 390625 +
  ((if x0 == 0 then 1 else 0) + (if x1 == 3 then 1 else 0) + (if x2 == 3 then 1 else 0) + (if x3 == 3 then 1 else 0)) * 1953125

def all6 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

lemma all6_true {f : Nat → Bool} (h : all6 f = true) (a : Fin 6) : f a.val = true := by
  simp only [all6, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  fin_cases a <;> assumption

theorem inv10_ok :
    all6 (fun x0 => all6 (fun x1 => all6 (fun x2 => all6 (fun x3 =>
      let u := x0 * 216 + x1 * 36 + x2 * 6 + x3
      inv10.lookup (sig10 u) == u)))) = true := by decide

def wordToNat (x : Word) : Nat :=
  (x 0).val * 216 + (x 1).val * 36 + (x 2).val * 6 + (x 3).val

lemma wordToNat_injective : Function.Injective wordToNat := by
  intro x y h
  simp only [wordToNat] at h
  have hx0 := (x 0).isLt; have hx1 := (x 1).isLt; have hx2 := (x 2).isLt; have hx3 := (x 3).isLt
  have hy0 := (y 0).isLt; have hy1 := (y 1).isLt; have hy2 := (y 2).isLt; have hy3 := (y 3).isLt
  funext c
  fin_cases c
  · apply Fin.ext; change (x 0).val = (y 0).val; omega
  · apply Fin.ext; change (x 1).val = (y 1).val; omega
  · apply Fin.ext; change (x 2).val = (y 2).val; omega
  · apply Fin.ext; change (x 3).val = (y 3).val; omega

lemma fin6_beq_val : ∀ a b : Fin 6, (a == b) = (a.val == b.val) := by decide

lemma sig10_wordToNat (x : Word) :
    sig10 (wordToNat x) =
      matchCount x (W10 0) * 1 + matchCount x (W10 1) * 5 + matchCount x (W10 2) * 25 +
      matchCount x (W10 3) * 125 + matchCount x (W10 4) * 625 + matchCount x (W10 5) * 3125 +
      matchCount x (W10 6) * 15625 + matchCount x (W10 7) * 78125 + matchCount x (W10 8) * 390625 +
      matchCount x (W10 9) * 1953125 := by
  have hx0 := (x 0).isLt; have hx1 := (x 1).isLt; have hx2 := (x 2).isLt; have hx3 := (x 3).isLt
  have d0 : wordToNat x / 216 = (x 0).val := by simp only [wordToNat]; omega
  have d1 : (wordToNat x / 36) % 6 = (x 1).val := by simp only [wordToNat]; omega
  have d2 : (wordToNat x / 6) % 6 = (x 2).val := by simp only [wordToNat]; omega
  have d3 : wordToNat x % 6 = (x 3).val := by simp only [wordToNat]; omega
  simp only [sig10, d0, d1, d2, d3, matchCount, W10, mkWord, fin6_beq_val]
  rfl

lemma inv10_sig10_word (x : Word) : inv10.lookup (sig10 (wordToNat x)) = wordToNat x := by
  have h := all6_true (all6_true (all6_true (all6_true inv10_ok (x 0)) (x 1)) (x 2)) (x 3)
  simpa [wordToNat] using h

theorem exists_ten_resolving : ∃ S : Finset Word, S.card = 10 ∧ Resolves S := by
  let S : Finset Word := Finset.univ.image W10
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ W10_injective]
    simp
  · intro x y hxy
    have hm : ∀ i : Fin 10, matchCount x (W10 i) = matchCount y (W10 i) := by
      intro i
      have hi : W10 i ∈ S := Finset.mem_image_of_mem W10 (Finset.mem_univ i)
      have hd : hammingDist x (W10 i) = hammingDist y (W10 i) := congrFun hxy ⟨W10 i, hi⟩
      have hx := hammingDist_add_matchCount x (W10 i)
      have hy := hammingDist_add_matchCount y (W10 i)
      omega
    have hs : sig10 (wordToNat x) = sig10 (wordToNat y) := by
      rw [sig10_wordToNat, sig10_wordToNat]
      simp only [hm]
    have hw : wordToNat x = wordToNat y := by
      rw [← inv10_sig10_word x, ← inv10_sig10_word y, hs]
    exact wordToNat_injective hw

/-! ### Part 2: Lower Bound Foundations (Fibers and Base-5 Sums) -/

def ResolvesW (W : Fin 9 → Word) : Prop :=
  Function.Injective (fun x : Word => fun r : Fin 9 => matchCount x (W r))

lemma resolves_imp_resolvesW {S : Finset Word} (hcard : S.card < 10) (hres : Resolves S) :
    ∃ W : Fin 9 → Word, ResolvesW W := by
  by_cases hne : S.Nonempty
  · classical
    let s0 := hne.choose
    let e := S.equivFin
    let W : Fin 9 → Word := fun r =>
      if h : r.val < S.card then (e.symm ⟨r.val, h⟩).val else s0
    refine ⟨W, ?_⟩
    intro x y hxy
    apply hres
    funext ⟨s, hs⟩
    let idx := e ⟨s, hs⟩
    have hlt : idx.val < 9 := by omega
    have hW : W ⟨idx.val, hlt⟩ = s := by
      simp only [W, idx.isLt, ↓reduceDIte]
      have := e.symm_apply_apply ⟨s, hs⟩
      simp [idx, this]
    have hm : matchCount x (W ⟨idx.val, hlt⟩) = matchCount y (W ⟨idx.val, hlt⟩) :=
      congrFun hxy ⟨idx.val, hlt⟩
    rw [hW] at hm
    have hx := hammingDist_add_matchCount x s
    have hy := hammingDist_add_matchCount y s
    dsimp only
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exfalso
    have h01 : (fun _ : Fin 4 => (0 : Fin 6)) = (fun _ : Fin 4 => (1 : Fin 6)) := by
      apply hres
      funext ⟨s, hs⟩
      rw [hne] at hs
      exact False.elim (Finset.notMem_empty s hs)
    have : (0 : Fin 6) = (1 : Fin 6) := congrFun h01 0
    exact absurd this (by decide)

def pow2 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | _ => 0

lemma pow2_0 : pow2 0 = 1 := rfl
lemma pow2_1 : pow2 1 = 2 := rfl
lemma pow2_2 : pow2 2 = 4 := rfl
lemma pow2_3 : pow2 3 = 8 := rfl
lemma pow2_4 : pow2 4 = 16 := rfl
lemma pow2_5 : pow2 5 = 32 := rfl
lemma pow2_6 : pow2 6 = 64 := rfl
lemma pow2_7 : pow2 7 = 128 := rfl
lemma pow2_8 : pow2 8 = 256 := rfl

def bit (r m : Nat) : Bool := (m / pow2 r) % 2 == 1

def pop4 (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2)

def pop9 (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) + ((m / 16) % 2) +
  ((m / 32) % 2) + ((m / 64) % 2) + ((m / 128) % 2) + ((m / 256) % 2)

def maskToB5 (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2) * 5 + ((m / 4) % 2) * 25 + ((m / 8) % 2) * 125 +
  ((m / 16) % 2) * 625 + ((m / 32) % 2) * 3125 + ((m / 64) % 2) * 15625 +
  ((m / 128) % 2) * 78125 + ((m / 256) % 2) * 390625

lemma bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by cases b <;> simp_all
lemma bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all

def b2n (b : Bool) : Nat := if b then 1 else 0

lemma b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide
lemma b2n_true : b2n true = 1 := rfl
lemma b2n_false : b2n false = 0 := rfl

def maskOf (f : Fin 9 → Bool) : Nat :=
  b2n (f ⟨0, by decide⟩) + b2n (f ⟨1, by decide⟩) * 2 + b2n (f ⟨2, by decide⟩) * 4 +
  b2n (f ⟨3, by decide⟩) * 8 + b2n (f ⟨4, by decide⟩) * 16 + b2n (f ⟨5, by decide⟩) * 32 +
  b2n (f ⟨6, by decide⟩) * 64 + b2n (f ⟨7, by decide⟩) * 128 + b2n (f ⟨8, by decide⟩) * 256

lemma maskOf_lt (f : Fin 9 → Bool) : maskOf f < 512 := by
  simp only [maskOf]
  have h0 := b2n_le_one (f ⟨0, by decide⟩); have h1 := b2n_le_one (f ⟨1, by decide⟩)
  have h2 := b2n_le_one (f ⟨2, by decide⟩); have h3 := b2n_le_one (f ⟨3, by decide⟩)
  have h4 := b2n_le_one (f ⟨4, by decide⟩); have h5 := b2n_le_one (f ⟨5, by decide⟩)
  have h6 := b2n_le_one (f ⟨6, by decide⟩); have h7 := b2n_le_one (f ⟨7, by decide⟩)
  have h8 := b2n_le_one (f ⟨8, by decide⟩)
  omega

lemma sum_fin9 (g : Fin 9 → Nat) :
    ∑ r : Fin 9, g r = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ +
      g ⟨3, by decide⟩ + g ⟨4, by decide⟩ + g ⟨5, by decide⟩ +
      g ⟨6, by decide⟩ + g ⟨7, by decide⟩ + g ⟨8, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change g ⟨0, by decide⟩ + (g ⟨1, by decide⟩ + (g ⟨2, by decide⟩ + (g ⟨3, by decide⟩ +
    (g ⟨4, by decide⟩ + (g ⟨5, by decide⟩ + (g ⟨6, by decide⟩ + (g ⟨7, by decide⟩ +
    g ⟨8, by decide⟩))))))) = _
  omega

lemma bit_maskOf (f : Fin 9 → Bool) (r : Fin 9) : bit r.val (maskOf f) = f r := by
  have h0 := b2n_le_one (f ⟨0, by decide⟩); have h1 := b2n_le_one (f ⟨1, by decide⟩)
  have h2 := b2n_le_one (f ⟨2, by decide⟩); have h3 := b2n_le_one (f ⟨3, by decide⟩)
  have h4 := b2n_le_one (f ⟨4, by decide⟩); have h5 := b2n_le_one (f ⟨5, by decide⟩)
  have h6 := b2n_le_one (f ⟨6, by decide⟩); have h7 := b2n_le_one (f ⟨7, by decide⟩)
  have h8 := b2n_le_one (f ⟨8, by decide⟩)
  fin_cases r
  · cases hf : f ⟨0, by decide⟩ <;> simp only [bit, pow2_0, maskOf, hf, b2n_true, b2n_false, Nat.div_one, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  · cases hf : f ⟨1, by decide⟩ <;> simp only [bit, pow2_1, maskOf, hf, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  · cases hf : f ⟨2, by decide⟩ <;> simp only [bit, pow2_2, maskOf, hf, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  · cases hf : f ⟨3, by decide⟩ <;> simp only [bit, pow2_3, maskOf, hf, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  · cases hf : f ⟨4, by decide⟩ <;> simp only [bit, pow2_4, maskOf, hf, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  · cases hf : f ⟨5, by decide⟩ <;> simp only [bit, pow2_5, maskOf, hf, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  · cases hf : f ⟨6, by decide⟩ <;> simp only [bit, pow2_6, maskOf, hf, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  · cases hf : f ⟨7, by decide⟩ <;> simp only [bit, pow2_7, maskOf, hf, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  · cases hf : f ⟨8, by decide⟩ <;> simp only [bit, pow2_8, maskOf, hf, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega

lemma pop9_maskOf (f : Fin 9 → Bool) :
    pop9 (maskOf f) = ∑ r : Fin 9, if f r then 1 else 0 := by
  have hb : ∀ r : Fin 9, (maskOf f / pow2 r.val) % 2 = if f r then 1 else 0 := by
    intro r
    have h := bit_maskOf f r
    simp only [bit] at h
    cases hf : f r <;> simp [hf] at h ⊢ <;> omega
  rw [sum_fin9]
  simp only [pop9]
  have h0 := hb ⟨0, by decide⟩; have h1 := hb ⟨1, by decide⟩; have h2 := hb ⟨2, by decide⟩
  have h3 := hb ⟨3, by decide⟩; have h4 := hb ⟨4, by decide⟩; have h5 := hb ⟨5, by decide⟩
  have h6 := hb ⟨6, by decide⟩; have h7 := hb ⟨7, by decide⟩; have h8 := hb ⟨8, by decide⟩
  simp only [pow2_0, pow2_1, pow2_2, pow2_3, pow2_4, pow2_5, pow2_6, pow2_7, pow2_8, Nat.div_one] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]

lemma maskToB5_maskOf (f : Fin 9 → Bool) :
    maskToB5 (maskOf f) = ∑ r : Fin 9, (if f r then 1 else 0) * 5 ^ r.val := by
  have hb : ∀ r : Fin 9, (maskOf f / pow2 r.val) % 2 = if f r then 1 else 0 := by
    intro r
    have h := bit_maskOf f r
    simp only [bit] at h
    cases hf : f r <;> simp [hf] at h ⊢ <;> omega
  rw [sum_fin9]
  simp only [maskToB5]
  have h0 := hb ⟨0, by decide⟩; have h1 := hb ⟨1, by decide⟩; have h2 := hb ⟨2, by decide⟩
  have h3 := hb ⟨3, by decide⟩; have h4 := hb ⟨4, by decide⟩; have h5 := hb ⟨5, by decide⟩
  have h6 := hb ⟨6, by decide⟩; have h7 := hb ⟨7, by decide⟩; have h8 := hb ⟨8, by decide⟩
  simp only [pow2_0, pow2_1, pow2_2, pow2_3, pow2_4, pow2_5, pow2_6, pow2_7, pow2_8, Nat.div_one] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

lemma nat_binary_9 {m : Nat} (hm : m < 512) :
    m = (m % 2) + ((m / 2) % 2) * 2 + ((m / 4) % 2) * 4 + ((m / 8) % 2) * 8 +
        ((m / 16) % 2) * 16 + ((m / 32) % 2) * 32 + ((m / 64) % 2) * 64 +
        ((m / 128) % 2) * 128 + ((m / 256) % 2) * 256 := by
  have h1 : m = m % 2 + 2 * (m / 2) := (Nat.mod_add_div m 2).symm
  have h2 : m / 2 = (m / 2) % 2 + 2 * (m / 4) := by
    have : m / 2 / 2 = m / 4 := Nat.div_div_eq_div_mul m 2 2
    rw [← this]; exact (Nat.mod_add_div (m / 2) 2).symm
  have h3 : m / 4 = (m / 4) % 2 + 2 * (m / 8) := by
    have : m / 4 / 2 = m / 8 := Nat.div_div_eq_div_mul m 4 2
    rw [← this]; exact (Nat.mod_add_div (m / 4) 2).symm
  have h4 : m / 8 = (m / 8) % 2 + 2 * (m / 16) := by
    have : m / 8 / 2 = m / 16 := Nat.div_div_eq_div_mul m 8 2
    rw [← this]; exact (Nat.mod_add_div (m / 8) 2).symm
  have h5 : m / 16 = (m / 16) % 2 + 2 * (m / 32) := by
    have : m / 16 / 2 = m / 32 := Nat.div_div_eq_div_mul m 16 2
    rw [← this]; exact (Nat.mod_add_div (m / 16) 2).symm
  have h6 : m / 32 = (m / 32) % 2 + 2 * (m / 64) := by
    have : m / 32 / 2 = m / 64 := Nat.div_div_eq_div_mul m 32 2
    rw [← this]; exact (Nat.mod_add_div (m / 32) 2).symm
  have h7 : m / 64 = (m / 64) % 2 + 2 * (m / 128) := by
    have : m / 64 / 2 = m / 128 := Nat.div_div_eq_div_mul m 64 2
    rw [← this]; exact (Nat.mod_add_div (m / 64) 2).symm
  have h8 : m / 128 = (m / 128) % 2 + 2 * (m / 256) := by
    have : m / 128 / 2 = m / 256 := Nat.div_div_eq_div_mul m 128 2
    rw [← this]; exact (Nat.mod_add_div (m / 128) 2).symm
  have h9 : m / 256 = (m / 256) % 2 := (Nat.mod_eq_of_lt (by omega : m / 256 < 2)).symm
  linarith

lemma nat_binary_4 {m : Nat} (hm : m < 16) :
    m = (m % 2) + ((m / 2) % 2) * 2 + ((m / 4) % 2) * 4 + ((m / 8) % 2) * 8 := by
  have h1 : m = m % 2 + 2 * (m / 2) := (Nat.mod_add_div m 2).symm
  have h2 : m / 2 = (m / 2) % 2 + 2 * (m / 4) := by
    have : m / 2 / 2 = m / 4 := Nat.div_div_eq_div_mul m 2 2
    rw [← this]; exact (Nat.mod_add_div (m / 2) 2).symm
  have h3 : m / 4 = (m / 4) % 2 + 2 * (m / 8) := by
    have : m / 4 / 2 = m / 8 := Nat.div_div_eq_div_mul m 4 2
    rw [← this]; exact (Nat.mod_add_div (m / 4) 2).symm
  have h4 : m / 8 = (m / 8) % 2 := (Nat.mod_eq_of_lt (by omega : m / 8 < 2)).symm
  linarith

lemma mod2_eq_of_beq {a b : Nat} (ha : a < 2) (hb : b < 2) (h : (a == 1) = (b == 1)) : a = b := by
  have : a = 0 ∨ a = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> simp_all

lemma mask_ext {m1 m2 : Nat} (h1 : m1 < 512) (h2 : m2 < 512)
    (hb : ∀ r : Fin 9, bit r.val m1 = bit r.val m2) : m1 = m2 := by
  have hbit : ∀ r : Fin 9, (m1 / pow2 r.val) % 2 = (m2 / pow2 r.val) % 2 := fun r =>
    mod2_eq_of_beq (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (hb r)
  have b0 := hbit ⟨0, by decide⟩; have b1 := hbit ⟨1, by decide⟩; have b2 := hbit ⟨2, by decide⟩
  have b3 := hbit ⟨3, by decide⟩; have b4 := hbit ⟨4, by decide⟩; have b5 := hbit ⟨5, by decide⟩
  have b6 := hbit ⟨6, by decide⟩; have b7 := hbit ⟨7, by decide⟩; have b8 := hbit ⟨8, by decide⟩
  simp only [pow2_0, pow2_1, pow2_2, pow2_3, pow2_4, pow2_5, pow2_6, pow2_7, pow2_8, Nat.div_one] at b0 b1 b2 b3 b4 b5 b6 b7 b8
  rw [nat_binary_9 h1, nat_binary_9 h2, b0, b1, b2, b3, b4, b5, b6, b7, b8]

lemma mask4_ext {m1 m2 : Nat} (h1 : m1 < 16) (h2 : m2 < 16)
    (hb : ∀ c : Fin 4, bit c.val m1 = bit c.val m2) : m1 = m2 := by
  have hbit : ∀ c : Fin 4, (m1 / pow2 c.val) % 2 = (m2 / pow2 c.val) % 2 := fun c =>
    mod2_eq_of_beq (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (hb c)
  have b0 := hbit ⟨0, by decide⟩; have b1 := hbit ⟨1, by decide⟩
  have b2 := hbit ⟨2, by decide⟩; have b3 := hbit ⟨3, by decide⟩
  simp only [pow2_0, pow2_1, pow2_2, pow2_3, Nat.div_one] at b0 b1 b2 b3
  rw [nat_binary_4 h1, nat_binary_4 h2, b0, b1, b2, b3]

lemma mask_eq_maskOf {m : Nat} (hm : m < 512) :
    m = maskOf (fun r : Fin 9 => bit r.val m) := by
  apply mask_ext hm (maskOf_lt _)
  intro r
  rw [bit_maskOf]

lemma bit_zero (r : Nat) : bit r 0 = false := by
  simp [bit, pow2]

lemma bit_pow2 (r s : Fin 9) : bit r.val (pow2 s.val) = decide (r = s) := by
  fin_cases r <;> fin_cases s <;> decide

lemma bit_pow2_four (c d : Fin 4) : bit c.val (pow2 d.val) = decide (c = d) := by
  fin_cases c <;> fin_cases d <;> decide

lemma pow2_lt_512 (r : Fin 9) : pow2 r.val < 512 := by
  fin_cases r <;> decide

lemma pow2_ne_zero (r : Fin 9) : pow2 r.val ≠ 0 := by
  fin_cases r <;> decide

lemma pow2_inj {r s : Fin 9} (h : pow2 r.val = pow2 s.val) : r = s := by
  fin_cases r <;> fin_cases s <;> simp_all [pow2]

lemma pop9_zero : pop9 0 = 0 := by decide

lemma pop9_pow2 (r : Fin 9) : pop9 (pow2 r.val) = 1 := by
  fin_cases r <;> decide

lemma pop9_eq_zero_iff {m : Nat} (hm : m < 512) : pop9 m = 0 ↔ m = 0 := by
  have hb := nat_binary_9 hm
  simp only [pop9]
  generalize m % 2 = d0, (m / 2) % 2 = d1, (m / 4) % 2 = d2, (m / 8) % 2 = d3,
    (m / 16) % 2 = d4, (m / 32) % 2 = d5, (m / 64) % 2 = d6, (m / 128) % 2 = d7,
    (m / 256) % 2 = d8 at hb ⊢
  omega

lemma pop9_eq_one_iff {m : Nat} (hm : m < 512) :
    pop9 m = 1 ↔ ∃ r : Fin 9, m = pow2 r.val := by
  constructor
  · intro h
    have hb := nat_binary_9 hm
    simp only [pop9] at h
    generalize m % 2 = d0, (m / 2) % 2 = d1, (m / 4) % 2 = d2, (m / 8) % 2 = d3,
      (m / 16) % 2 = d4, (m / 32) % 2 = d5, (m / 64) % 2 = d6, (m / 128) % 2 = d7,
      (m / 256) % 2 = d8 at hb h
    by_cases h0 : d0 = 1; · exact ⟨⟨0, by decide⟩, by simp only [pow2_0]; omega⟩
    by_cases h1 : d1 = 1; · exact ⟨⟨1, by decide⟩, by simp only [pow2_1]; omega⟩
    by_cases h2 : d2 = 1; · exact ⟨⟨2, by decide⟩, by simp only [pow2_2]; omega⟩
    by_cases h3 : d3 = 1; · exact ⟨⟨3, by decide⟩, by simp only [pow2_3]; omega⟩
    by_cases h4 : d4 = 1; · exact ⟨⟨4, by decide⟩, by simp only [pow2_4]; omega⟩
    by_cases h5 : d5 = 1; · exact ⟨⟨5, by decide⟩, by simp only [pow2_5]; omega⟩
    by_cases h6 : d6 = 1; · exact ⟨⟨6, by decide⟩, by simp only [pow2_6]; omega⟩
    by_cases h7 : d7 = 1; · exact ⟨⟨7, by decide⟩, by simp only [pow2_7]; omega⟩
    exact ⟨⟨8, by decide⟩, by simp only [pow2_8]; omega⟩
  · rintro ⟨r, rfl⟩
    exact pop9_pow2 r

lemma bit_sub {m b : Nat} (hm : m < 512) (hb : b < 512)
    (hsub : ∀ r : Fin 9, bit r.val b = true → bit r.val m = true) :
    b ≤ m ∧ m - b < 512 ∧
    (∀ r : Fin 9, bit r.val (m - b) = (bit r.val m && !bit r.val b)) ∧
    pop9 (m - b) + pop9 b = pop9 m := by
  let d := maskOf (fun r : Fin 9 => bit r.val m && !bit r.val b)
  have hterm : ∀ r : Fin 9,
      b2n (bit r.val m && !bit r.val b) + b2n (bit r.val b) = b2n (bit r.val m) := by
    intro r
    have hr := hsub r
    cases hm' : bit r.val m <;> cases hb' : bit r.val b <;> simp_all [b2n]
  have hd_add : d + b = m := by
    conv_rhs => rw [mask_eq_maskOf hm]
    conv_lhs => rw [mask_eq_maskOf hb]
    dsimp only [d, maskOf]
    have t0 := hterm ⟨0, by decide⟩; have t1 := hterm ⟨1, by decide⟩; have t2 := hterm ⟨2, by decide⟩
    have t3 := hterm ⟨3, by decide⟩; have t4 := hterm ⟨4, by decide⟩; have t5 := hterm ⟨5, by decide⟩
    have t6 := hterm ⟨6, by decide⟩; have t7 := hterm ⟨7, by decide⟩; have t8 := hterm ⟨8, by decide⟩
    dsimp only at t0 t1 t2 t3 t4 t5 t6 t7 t8
    omega
  have hsub_eq : m - b = d := by omega
  rw [hsub_eq]
  refine ⟨by omega, maskOf_lt _, fun r => bit_maskOf _ r, ?_⟩
  have hpop_d : pop9 d = ∑ r : Fin 9, if (bit r.val m && !bit r.val b) = true then 1 else 0 := pop9_maskOf _
  have hpop_b : pop9 b = ∑ r : Fin 9, if bit r.val b = true then 1 else 0 := by
    conv_lhs => rw [mask_eq_maskOf hb]
    exact pop9_maskOf _
  have hpop_m : pop9 m = ∑ r : Fin 9, if bit r.val m = true then 1 else 0 := by
    conv_lhs => rw [mask_eq_maskOf hm]
    exact pop9_maskOf _
  rw [hpop_d, hpop_b, hpop_m, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hr := hsub r
  cases hm' : bit r.val m <;> cases hb' : bit r.val b <;> simp_all

lemma bit_add_disjoint {m : Nat} {s : Fin 9} (hm : m < 512) (h0 : bit s.val m = false) :
    m + pow2 s.val < 512 ∧
    (∀ r : Fin 9, bit r.val (m + pow2 s.val) = (bit r.val m || decide (r = s))) ∧
    pop9 (m + pow2 s.val) = pop9 m + 1 := by
  let d := maskOf (fun r : Fin 9 => bit r.val m || decide (r = s))
  have hpow : pow2 s.val = maskOf (fun r : Fin 9 => decide (r = s)) := by
    apply mask_ext (pow2_lt_512 s) (maskOf_lt _)
    intro r; rw [bit_pow2, bit_maskOf]
  have hterm : ∀ r : Fin 9,
      b2n (bit r.val m) + b2n (decide (r = s)) = b2n (bit r.val m || decide (r = s)) := by
    intro r
    by_cases hrs : r = s
    · subst hrs; simp [h0, b2n]
    · cases bit r.val m <;> simp [hrs, b2n]
  have hd_eq : m + pow2 s.val = d := by
    conv_lhs => rw [mask_eq_maskOf hm, hpow]
    dsimp only [d, maskOf]
    have t0 := hterm ⟨0, by decide⟩; have t1 := hterm ⟨1, by decide⟩; have t2 := hterm ⟨2, by decide⟩
    have t3 := hterm ⟨3, by decide⟩; have t4 := hterm ⟨4, by decide⟩; have t5 := hterm ⟨5, by decide⟩
    have t6 := hterm ⟨6, by decide⟩; have t7 := hterm ⟨7, by decide⟩; have t8 := hterm ⟨8, by decide⟩
    dsimp only at t0 t1 t2 t3 t4 t5 t6 t7 t8
    omega
  rw [hd_eq]
  refine ⟨maskOf_lt _, fun r => bit_maskOf _ r, ?_⟩
  have hpop_d : pop9 d = ∑ r : Fin 9, if (bit r.val m || decide (r = s)) = true then 1 else 0 := pop9_maskOf _
  have hpop_m : pop9 m = ∑ r : Fin 9, if bit r.val m = true then 1 else 0 := by
    conv_lhs => rw [mask_eq_maskOf hm]
    exact pop9_maskOf _
  rw [hpop_d, hpop_m]
  have h1 : (∑ r : Fin 9, if (bit r.val m || decide (r = s)) = true then 1 else 0) =
      (∑ r : Fin 9, ((if bit r.val m = true then 1 else 0) + (if r = s then 1 else 0))) := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases hrs : r = s
    · subst hrs; simp [h0]
    · cases bit r.val m <;> simp [hrs]
  rw [h1, Finset.sum_add_distrib]
  simp

lemma base5_digits_inj {a b : Fin 9 → Nat} (ha : ∀ r, a r ≤ 4) (hb : ∀ r, b r ≤ 4)
    (heq : ∑ r : Fin 9, a r * 5 ^ r.val = ∑ r : Fin 9, b r * 5 ^ r.val) :
    ∀ r : Fin 9, a r = b r := by
  rw [sum_fin9, sum_fin9] at heq
  dsimp only at heq
  have ha0 := ha ⟨0, by decide⟩; have ha1 := ha ⟨1, by decide⟩; have ha2 := ha ⟨2, by decide⟩
  have ha3 := ha ⟨3, by decide⟩; have ha4 := ha ⟨4, by decide⟩; have ha5 := ha ⟨5, by decide⟩
  have ha6 := ha ⟨6, by decide⟩; have ha7 := ha ⟨7, by decide⟩; have ha8 := ha ⟨8, by decide⟩
  have hb0 := hb ⟨0, by decide⟩; have hb1 := hb ⟨1, by decide⟩; have hb2 := hb ⟨2, by decide⟩
  have hb3 := hb ⟨3, by decide⟩; have hb4 := hb ⟨4, by decide⟩; have hb5 := hb ⟨5, by decide⟩
  have hb6 := hb ⟨6, by decide⟩; have hb7 := hb ⟨7, by decide⟩; have hb8 := hb ⟨8, by decide⟩
  intro r
  fin_cases r
  · exact (by omega : a ⟨0, by decide⟩ = b ⟨0, by decide⟩)
  · exact (by omega : a ⟨1, by decide⟩ = b ⟨1, by decide⟩)
  · exact (by omega : a ⟨2, by decide⟩ = b ⟨2, by decide⟩)
  · exact (by omega : a ⟨3, by decide⟩ = b ⟨3, by decide⟩)
  · exact (by omega : a ⟨4, by decide⟩ = b ⟨4, by decide⟩)
  · exact (by omega : a ⟨5, by decide⟩ = b ⟨5, by decide⟩)
  · exact (by omega : a ⟨6, by decide⟩ = b ⟨6, by decide⟩)
  · exact (by omega : a ⟨7, by decide⟩ = b ⟨7, by decide⟩)
  · exact (by omega : a ⟨8, by decide⟩ = b ⟨8, by decide⟩)

def fiberMask (W : Fin 9 → Word) (c : Fin 4) (a : Fin 6) : Nat :=
  maskOf (fun r : Fin 9 => decide (W r c = a))

lemma fiberMask_lt (W : Fin 9 → Word) (c : Fin 4) (a : Fin 6) : fiberMask W c a < 512 :=
  maskOf_lt _

lemma bit_fiberMask (W : Fin 9 → Word) (c : Fin 4) (a : Fin 6) (r : Fin 9) :
    bit r.val (fiberMask W c a) = decide (W r c = a) :=
  bit_maskOf _ r

lemma fiberMask_disjoint (W : Fin 9 → Word) (c : Fin 4) {a b : Fin 6} {r : Fin 9}
    (ha : bit r.val (fiberMask W c a) = true) (hb : bit r.val (fiberMask W c b) = true) :
    a = b := by
  rw [bit_fiberMask, decide_eq_true_eq] at ha hb
  exact ha.symm.trans hb

lemma fiberMask_injective {W : Fin 9 → Word} (hW : ResolvesW W) (c : Fin 4) :
    Function.Injective (fiberMask W c) := by
  intro a b hab
  by_contra hne
  have hnone : ∀ r : Fin 9, W r c ≠ a ∧ W r c ≠ b := by
    intro r
    have hbit : bit r.val (fiberMask W c a) = bit r.val (fiberMask W c b) := by rw [hab]
    rw [bit_fiberMask, bit_fiberMask] at hbit
    constructor
    · intro h1
      rw [h1] at hbit
      have : decide (a = b) = true := by simpa using hbit.symm
      exact hne (of_decide_eq_true this)
    · intro h2
      rw [h2] at hbit
      have : decide (b = a) = true := by simpa using hbit
      exact hne (of_decide_eq_true this).symm
  let x : Word := fun c' => if c' = c then a else 0
  let y : Word := fun c' => if c' = c then b else 0
  have hxy : x = y := by
    apply hW
    funext r
    have ⟨hna, hnb⟩ := hnone r
    simp only [matchCount, x, y]
    fin_cases c
    · have hna' : a ≠ W r 0 := hna.symm; have hnb' : b ≠ W r 0 := hnb.symm
      simp [hna', hnb']
    · have hna' : a ≠ W r 1 := hna.symm; have hnb' : b ≠ W r 1 := hnb.symm
      simp [hna', hnb']
    · have hna' : a ≠ W r 2 := hna.symm; have hnb' : b ≠ W r 2 := hnb.symm
      simp [hna', hnb']
    · have hna' : a ≠ W r 3 := hna.symm; have hnb' : b ≠ W r 3 := hnb.symm
      simp [hna', hnb']
  have : a = b := by simpa [x, y] using congrFun hxy c
  exact hne this

lemma sum_maskToB5_eq (W : Fin 9 → Word) (x : Word) :
    (∑ c : Fin 4, maskToB5 (fiberMask W c (x c))) =
      ∑ r : Fin 9, matchCount x (W r) * 5 ^ r.val := by
  have h1 : ∀ c : Fin 4, maskToB5 (fiberMask W c (x c)) =
      ∑ r : Fin 9, (if W r c = x c then 1 else 0) * 5 ^ r.val := by
    intro c
    simp only [fiberMask, maskToB5_maskOf, decide_eq_true_eq]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_mul]
  congr 1
  simp only [matchCount, Fin.sum_univ_four]
  have heq : ∀ c : Fin 4, (if W r c = x c then 1 else 0) = (if (x c == W r c) = true then 1 else 0) := by
    intro c
    by_cases h : x c = W r c
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [heq]

lemma base5_collision {W : Fin 9 → Word} (hW : ResolvesW W) {x y : Word} (hxy : x ≠ y)
    (hsum : ∑ c : Fin 4, maskToB5 (fiberMask W c (x c)) =
            ∑ c : Fin 4, maskToB5 (fiberMask W c (y c))) : False := by
  rw [sum_maskToB5_eq, sum_maskToB5_eq] at hsum
  have hdig := base5_digits_inj (fun r => matchCount_le_four x (W r))
    (fun r => matchCount_le_four y (W r)) hsum
  exact hxy (hW (funext hdig))

lemma sum_pop9_fibers (W : Fin 9 → Word) (c : Fin 4) :
    ∑ a : Fin 6, pop9 (fiberMask W c a) = 9 := by
  have h1 : ∀ a : Fin 6, pop9 (fiberMask W c a) = ∑ r : Fin 9, if W r c = a then 1 else 0 := by
    intro a; simp only [fiberMask, pop9_maskOf, decide_eq_true_eq]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ r : Fin 9, (∑ a : Fin 6, if W r c = a then 1 else 0) = 1 := by
    intro r; simp
  simp [h2]

/-! ### Part 3: Profile Extraction, Column Degree Bounds, and Acyclicity -/

def hasEmpty (W : Fin 9 → Word) (c : Fin 4) : Bool :=
  decide (∃ a : Fin 6, fiberMask W c a = 0)

def isSingleton (W : Fin 9 → Word) (r : Fin 9) (c : Fin 4) : Bool :=
  decide (fiberMask W c (W r c) = pow2 r.val)

def mBot (W : Fin 9 → Word) : Nat :=
  (if hasEmpty W 0 then 1 else 0) + (if hasEmpty W 1 then 2 else 0) +
  (if hasEmpty W 2 then 4 else 0) + (if hasEmpty W 3 then 8 else 0)

def rowMask (W : Fin 9 → Word) (r : Fin 9) : Nat :=
  (if isSingleton W r 0 then 1 else 0) + (if isSingleton W r 1 then 2 else 0) +
  (if isSingleton W r 2 then 4 else 0) + (if isSingleton W r 3 then 8 else 0)

lemma mBot_lt (W : Fin 9 → Word) : mBot W < 16 := by
  simp only [mBot]
  have h0 : (if hasEmpty W 0 = true then 1 else 0) ≤ 1 := by cases hasEmpty W 0 <;> decide
  have h1 : (if hasEmpty W 1 = true then 2 else 0) ≤ 2 := by cases hasEmpty W 1 <;> decide
  have h2 : (if hasEmpty W 2 = true then 4 else 0) ≤ 4 := by cases hasEmpty W 2 <;> decide
  have h3 : (if hasEmpty W 3 = true then 8 else 0) ≤ 8 := by cases hasEmpty W 3 <;> decide
  omega

lemma rowMask_lt (W : Fin 9 → Word) (r : Fin 9) : rowMask W r < 16 := by
  simp only [rowMask]
  have h0 : (if isSingleton W r 0 = true then 1 else 0) ≤ 1 := by cases isSingleton W r 0 <;> decide
  have h1 : (if isSingleton W r 1 = true then 2 else 0) ≤ 2 := by cases isSingleton W r 1 <;> decide
  have h2 : (if isSingleton W r 2 = true then 4 else 0) ≤ 4 := by cases isSingleton W r 2 <;> decide
  have h3 : (if isSingleton W r 3 = true then 8 else 0) ≤ 8 := by cases isSingleton W r 3 <;> decide
  omega

lemma bit_mBot (W : Fin 9 → Word) (c : Fin 4) : bit c.val (mBot W) = hasEmpty W c := by
  have hdec : ∀ (b0 b1 b2 b3 : Bool) (c : Fin 4),
      bit c.val ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) =
      match c with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 := by decide
  have h := hdec (hasEmpty W 0) (hasEmpty W 1) (hasEmpty W 2) (hasEmpty W 3) c
  fin_cases c <;> exact h

lemma bit_rowMask (W : Fin 9 → Word) (r : Fin 9) (c : Fin 4) :
    bit c.val (rowMask W r) = isSingleton W r c := by
  have hdec : ∀ (b0 b1 b2 b3 : Bool) (c : Fin 4),
      bit c.val ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) =
      match c with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 := by decide
  have h := hdec (isSingleton W r 0) (isSingleton W r 1) (isSingleton W r 2) (isSingleton W r 3) c
  fin_cases c <;> exact h

lemma isSingleton_iff (W : Fin 9 → Word) (r : Fin 9) (c : Fin 4) :
    isSingleton W r c = true ↔ ∃ a : Fin 6, fiberMask W c a = pow2 r.val := by
  simp only [isSingleton, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨W r c, h⟩
  · rintro ⟨a, ha⟩
    have hbit : bit r.val (fiberMask W c a) = true := by
      rw [ha, bit_pow2]; simp
    rw [bit_fiberMask, decide_eq_true_eq] at hbit
    rwa [hbit]

lemma col_deg_bounds {W : Fin 9 → Word} (hW : ResolvesW W) (c : Fin 4) :
    let sc := (Finset.univ.filter fun r : Fin 9 => isSingleton W r c = true).card
    (if hasEmpty W c then 1 ≤ sc ∧ sc ≤ 4 else 3 ≤ sc ∧ sc ≤ 5) := by
  intro sc
  let E := Finset.univ.filter fun a : Fin 6 => pop9 (fiberMask W c a) = 0
  let S := Finset.univ.filter fun a : Fin 6 => pop9 (fiberMask W c a) = 1
  let B := Finset.univ.filter fun a : Fin 6 => 2 ≤ pop9 (fiberMask W c a)
  have hpart : E.card + S.card + B.card = 6 := by
    have h1 : ∀ a : Fin 6, (if pop9 (fiberMask W c a) = 0 then 1 else 0) +
        (if pop9 (fiberMask W c a) = 1 then 1 else 0) +
        (if 2 ≤ pop9 (fiberMask W c a) then 1 else 0) = 1 := fun a => by split_ifs <;> omega
    have hsum : (∑ a : Fin 6, ((if pop9 (fiberMask W c a) = 0 then 1 else 0) +
        (if pop9 (fiberMask W c a) = 1 then 1 else 0) +
        (if 2 ≤ pop9 (fiberMask W c a) then 1 else 0))) = ∑ _a : Fin 6, 1 :=
      Finset.sum_congr rfl (fun a _ => h1 a)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ← Finset.card_filter] at hsum
    exact hsum
  have hE : E.card = if hasEmpty W c then 1 else 0 := by
    by_cases he : hasEmpty W c = true
    · simp only [he, ↓reduceIte]
      rw [hasEmpty, decide_eq_true_eq] at he
      rcases he with ⟨a0, ha0⟩
      have hEq : E = {a0} := by
        ext a
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          pop9_eq_zero_iff (fiberMask_lt W c a)]
        constructor
        · intro ha; exact fiberMask_injective hW c (ha.trans ha0.symm)
        · rintro rfl; exact ha0
      rw [hEq, Finset.card_singleton]
    · have hEf : hasEmpty W c = false := by cases h : hasEmpty W c <;> simp_all
      simp only [hEf, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ h0
      rw [pop9_eq_zero_iff (fiberMask_lt W c a)] at h0
      exact he (by rw [hasEmpty, decide_eq_true_eq]; exact ⟨a, h0⟩)
  have hS : sc = S.card := by
    apply Finset.card_bij (fun r _ => W r c)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSingleton, decide_eq_true_eq] at hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hr, pop9_pow2]
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSingleton, decide_eq_true_eq] at hr1 hr2
      rw [heq] at hr1
      exact pow2_inj (hr1.symm.trans hr2)
    · intro a ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        pop9_eq_one_iff (fiberMask_lt W c a)] at ha
      rcases ha with ⟨r, hr⟩
      have hWrc : W r c = a := by
        have hb : bit r.val (fiberMask W c a) = true := by rw [hr, bit_pow2]; simp
        rwa [bit_fiberMask, decide_eq_true_eq] at hb
      refine ⟨r, ?_, hWrc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSingleton, decide_eq_true_eq, hWrc, hr]
  have h9 : S.card + 2 * B.card ≤ 9 := by
    have hle : ∀ a : Fin 6,
        (if pop9 (fiberMask W c a) = 1 then 1 else 0) +
        (if 2 ≤ pop9 (fiberMask W c a) then 2 else 0) ≤ pop9 (fiberMask W c a) :=
      fun a => by split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) (fun a _ => hle a)
    rw [sum_pop9_fibers] at hsum
    have hB : (∑ a : Fin 6, if 2 ≤ pop9 (fiberMask W c a) then 2 else 0) = 2 * B.card := by
      rw [← Finset.sum_filter]; simp [B, mul_comm]
    have hSc : (∑ a : Fin 6, if pop9 (fiberMask W c a) = 1 then 1 else 0) = S.card := by
      rw [← Finset.card_filter]
    rw [Finset.sum_add_distrib, hSc, hB] at hsum
    exact hsum
  have hBpos : 1 ≤ B.card := by
    by_contra hB0
    have hBz : B.card = 0 := by omega
    have hle1 : ∀ a : Fin 6, pop9 (fiberMask W c a) ≤ 1 := by
      intro a
      by_contra h2
      have haB : a ∈ B := by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have := Finset.card_pos.mpr ⟨a, haB⟩
      omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) (fun a _ => hle1 a)
    rw [sum_pop9_fibers] at hsum
    simp at hsum
  cases he : hasEmpty W c <;> simp only [he, ↓reduceIte, Bool.false_eq_true] at hE ⊢ <;> omega

/-! #### Acyclicity via Connected-Component Chains -/

def specialMask : Option (Fin 9) → Nat
  | none => 0
  | some r => pow2 r.val

lemma specialMask_injective : Function.Injective specialMask := by
  intro v1 v2 h
  cases v1 with
  | none =>
    cases v2 with
    | none => rfl
    | some r => exact absurd h.symm (pow2_ne_zero r)
  | some r1 =>
    cases v2 with
    | none => exact absurd h (pow2_ne_zero r1)
    | some r2 => exact congrArg some (pow2_inj h)

def hasSpecial (W : Fin 9 → Word) (c : Fin 4) : Option (Fin 9) → Bool
  | none => hasEmpty W c
  | some r => isSingleton W r c

lemma hasSpecial_iff (W : Fin 9 → Word) (c : Fin 4) (v : Option (Fin 9)) :
    hasSpecial W c v = true ↔ ∃ a : Fin 6, fiberMask W c a = specialMask v := by
  cases v with
  | none => simp [hasSpecial, hasEmpty, specialMask]
  | some r => exact isSingleton_iff W r c

structure Chain (W : Fin 9 → Word) (used : List (Option (Fin 9))) (c1 c2 : Fin 4) where
  cols : List (Fin 4)
  vs : List (Option (Fin 9))
  hlen : cols.length = vs.length + 1
  hhead : cols.head? = some c1
  hlast : cols.getLast? = some c2
  hcol_nodup : cols.Nodup
  hv_nodup : vs.Nodup
  hv_used : ∀ v ∈ vs, v ∈ used
  hedge : ∀ i (hi : i < vs.length),
    hasSpecial W (cols[i]'(by omega)) (vs[i]'hi) = true ∧
    hasSpecial W (cols[i + 1]'(by omega)) (vs[i]'hi) = true

lemma no_closed_cycle {W : Fin 9 → Word} (hW : ResolvesW W) {used : List (Option (Fin 9))}
    {c1 c2 : Fin 4} (hne : c1 ≠ c2) (Ch : Chain W used c1 c2)
    {v : Option (Fin 9)} (hv_new : v ∉ used)
    (hc1 : hasSpecial W c1 v = true) (hc2 : hasSpecial W c2 v = true) : False := by
  classical
  have hclen := Ch.hlen
  let n := Ch.vs.length
  have hn : 1 ≤ n := by
    by_contra h0
    have hz : n = 0 := by omega
    have hcl : Ch.cols.length = 1 := by omega
    cases hcs : Ch.cols with
    | nil => simp [hcs] at hcl
    | cons a tl =>
      cases tl with
      | nil =>
        have h1 := Ch.hhead; have h2 := Ch.hlast
        simp [hcs] at h1 h2
        exact hne (h1.symm.trans h2)
      | cons _ _ => simp [hcs] at hcl
  let p : Fin (n + 1) → Fin 4 := fun i => Ch.cols[i.val]'(by omega)
  have hp_inj : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff Ch.hcol_nodup).mp hij
  have hp0 : p ⟨0, by omega⟩ = c1 := by
    have h := Ch.hhead
    rw [List.head?_eq_getElem?] at h
    have hlt : 0 < Ch.cols.length := by omega
    simp [List.getElem?_eq_getElem hlt] at h
    exact h
  have hpn : p ⟨n, by omega⟩ = c2 := by
    have h := Ch.hlast
    rw [List.getLast?_eq_getElem?] at h
    have hlt : Ch.cols.length - 1 < Ch.cols.length := by omega
    rw [List.getElem?_eq_getElem hlt] at h
    have heq : Ch.cols.length - 1 = n := by omega
    simpa [p, heq] using h
  let u : Fin (n + 1) → Option (Fin 9) := fun i =>
    if h : i.val < n then Ch.vs[i.val]'h else v
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp only [u, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff Ch.hv_nodup).mp hij)
    · simp only [u, hi, hj, ↓reduceDIte] at hij
      exact False.elim (hv_new (hij ▸ Ch.hv_used _ (List.getElem_mem hi)))
    · simp only [u, hi, hj, ↓reduceDIte] at hij
      exact False.elim (hv_new (hij.symm ▸ Ch.hv_used _ (List.getElem_mem hj)))
    · exact Fin.ext (by omega)
  let prev : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := fun i => ⟨(i.val + n) % (n + 1), Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => Fin.ext (by
        dsimp only
        have hi := i.isLt
        by_cases h0 : i.val = 0
        · simp [h0, Nat.mod_eq_of_lt (by omega : n < n + 1)]
        · have h1 : (i.val + n) % (n + 1) = i.val - 1 := by
            have : i.val + n = (i.val - 1) + (n + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : i.val - 1 + 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi])
      right_inv := fun i => Fin.ext (by
        dsimp only
        have hi := i.isLt
        by_cases hlast : i.val = n
        · simp [hlast, Nat.mod_eq_of_lt (by omega : n < n + 1)]
        · have h1 : (i.val + 1) % (n + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : i.val + 1 + n = i.val + (n + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]) }
  have hcur : ∀ i : Fin (n + 1), ∃ a : Fin 6, fiberMask W (p i) a = specialMask (u i) := by
    intro i
    rw [← hasSpecial_iff]
    by_cases hi : i.val < n
    · simp only [u, hi, ↓reduceDIte]; exact (Ch.hedge i.val hi).1
    · have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by show i.val = n; have := i.isLt; omega)
      rw [hin]
      simp only [u, lt_irrefl, ↓reduceDIte, hpn]
      exact hc2
  have hprv : ∀ i : Fin (n + 1), ∃ a : Fin 6, fiberMask W (p i) a = specialMask (u (prev i)) := by
    intro i
    rw [← hasSpecial_iff]
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      rw [hi0]
      have hpv : prev ⟨0, Nat.zero_lt_succ n⟩ = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (by simp [prev, Nat.mod_eq_of_lt (Nat.lt_succ_self n)])
      rw [hp0, hpv]
      simp only [u, lt_irrefl, ↓reduceDIte]
      exact hc1
    · have hk : i.val - 1 < n := by have := i.isLt; omega
      have hpv : prev i = ⟨i.val - 1, by omega⟩ := Fin.ext (by
        change (i.val + n) % (n + 1) = i.val - 1
        have h1 : i.val + n = (i.val - 1) + (n + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [hpv]
      simp only [u, hk, ↓reduceDIte]
      have hstep := (Ch.hedge (i.val - 1) hk).2
      have hidx : i.val - 1 + 1 = i.val := by omega
      simpa [p, hidx] using hstep
  let x : Word := fun c =>
    if h : ∃ i : Fin (n + 1), p i = c then (hcur h.choose).choose else 0
  let y : Word := fun c =>
    if h : ∃ i : Fin (n + 1), p i = c then (hprv h.choose).choose else 0
  have hx_p : ∀ i : Fin (n + 1), fiberMask W (p i) (x (p i)) = specialMask (u i) := by
    intro i
    have hex : ∃ j : Fin (n + 1), p j = p i := ⟨i, rfl⟩
    have hch : hex.choose = i := hp_inj hex.choose_spec
    simp only [x, hex, ↓reduceDIte]
    rw [hch]
    exact (hcur i).choose_spec
  have hy_p : ∀ i : Fin (n + 1), fiberMask W (p i) (y (p i)) = specialMask (u (prev i)) := by
    intro i
    have hex : ∃ j : Fin (n + 1), p j = p i := ⟨i, rfl⟩
    have hch : hex.choose = i := hp_inj hex.choose_spec
    simp only [y, hex, ↓reduceDIte]
    rw [hch]
    exact (hprv i).choose_spec
  have hxy : x ≠ y := by
    intro heq
    have h0 := hx_p ⟨0, by omega⟩
    have hy0 := hy_p ⟨0, by omega⟩
    rw [heq] at h0
    have hsm := h0.symm.trans hy0
    have hu0 := specialMask_injective hsm
    have hi0 := hu_inj hu0
    have hpv : prev ⟨0, by omega⟩ = ⟨n, by omega⟩ :=
      Fin.ext (by simp [prev, Nat.mod_eq_of_lt (by omega : n < n + 1)])
    rw [hpv] at hi0
    have : (0 : Nat) = n := congrArg Fin.val hi0
    omega
  apply base5_collision hW hxy
  let Scols : Finset (Fin 4) := Finset.univ.image p
  rw [← Finset.sum_add_sum_compl Scols, ← Finset.sum_add_sum_compl Scols]
  congr 1
  · rw [Finset.sum_image (fun a _ b _ h => hp_inj h),
        Finset.sum_image (fun a _ b _ h => hp_inj h)]
    simp_rw [hx_p, hy_p]
    exact (Equiv.sum_comp prev (fun i => maskToB5 (specialMask (u i)))).symm
  · apply Finset.sum_congr rfl
    intro c hc
    have hnot : ¬ ∃ i : Fin (n + 1), p i = c := by
      intro hex
      rw [Finset.mem_compl] at hc
      exact hc (Finset.mem_image.mpr ⟨hex.choose, Finset.mem_univ _, hex.choose_spec⟩)
    simp [x, y, hnot]

def getC (c : Nat × Nat × Nat × Nat) : Nat → Nat
  | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | _ => c.2.2.2

def mergeComp (comp : Nat × Nat × Nat × Nat) (m : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let b0 := bit 0 m; let b1 := bit 1 m; let b2 := bit 2 m; let b3 := bit 3 m
  let (c0, c1, c2, c3) := comp
  if (b0 && b1 && c0 == c1) || (b0 && b2 && c0 == c2) || (b0 && b3 && c0 == c3) ||
     (b1 && b2 && c1 == c2) || (b1 && b3 && c1 == c3) || (b2 && b3 && c2 == c3) then
    none
  else
    let tgt := if b0 then c0 else if b1 then c1 else if b2 then c2 else c3
    let upd (x : Nat) : Nat :=
      if (b0 && x == c0) || (b1 && x == c1) || (b2 && x == c2) || (b3 && x == c3) then tgt else x
    some (upd c0, upd c1, upd c2, upd c3)

def numComps (comp : Nat × Nat × Nat × Nat) : Nat :=
  let (c0, c1, c2, c3) := comp
  1 + (if c1 == c0 then 0 else 1) +
      (if c2 == c0 || c2 == c1 then 0 else 1) +
      (if c3 == c0 || c3 == c1 || c3 == c2 then 0 else 1)

def all4 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3
def all16 (f : Nat → Bool) : Bool :=
  all4 (fun a => all4 (fun b => f (a * 4 + b)))

lemma all4_true {f : Nat → Bool} (h : all4 f = true) (a : Fin 4) : f a.val = true := by
  simp only [all4, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  fin_cases a <;> assumption

lemma all16_true {f : Nat → Bool} (h : all16 f = true) (m : Fin 16) : f m.val = true := by
  have h1 := all4_true (all4_true h ⟨m.val / 4, by omega⟩) ⟨m.val % 4, by omega⟩
  have heq : m.val / 4 * 4 + m.val % 4 = m.val := by omega
  simpa [heq] using h1

def compLt4 (comp : Nat × Nat × Nat × Nat) : Prop :=
  comp.1 < 4 ∧ comp.2.1 < 4 ∧ comp.2.2.1 < 4 ∧ comp.2.2.2 < 4

lemma card_insert_eq (a : Nat) (s : Finset Nat) :
    (insert a s).card = s.card + if a ∈ s then 0 else 1 := by
  by_cases h : a ∈ s <;> simp [h]

lemma numComps_eq_card (comp : Nat × Nat × Nat × Nat) :
    numComps comp = (Finset.univ.image (fun i : Fin 4 => getC comp i.val)).card := by
  rcases comp with ⟨c0, c1, c2, c3⟩
  have himg : (Finset.univ.image (fun i : Fin 4 => getC (c0, c1, c2, c3) i.val)) =
      insert c3 (insert c2 (insert c1 {c0})) := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [getC]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  rw [himg, numComps, card_insert_eq, card_insert_eq, card_insert_eq, Finset.card_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq]
  have h2 : (if c2 = c1 ∨ c2 = c0 then 0 else 1) = (if c2 = c0 ∨ c2 = c1 then 0 else 1) := by
    by_cases ha : c2 = c0 <;> by_cases hb : c2 = c1 <;> simp [ha, hb]
  have h3 : (if c3 = c2 ∨ c3 = c1 ∨ c3 = c0 then 0 else 1) =
      (if (c3 = c0 ∨ c3 = c1) ∨ c3 = c2 then 0 else 1) := by
    by_cases ha : c3 = c0 <;> by_cases hb : c3 = c1 <;> by_cases hc : c3 = c2 <;> simp [ha, hb, hc]
  rw [h2, h3]

lemma pop4_eq_card {m : Nat} (hm : m < 16) :
    pop4 m = (Finset.univ.filter fun i : Fin 4 => bit i.val m = true).card := by
  have hdec : ∀ m : Fin 16, pop4 m.val = (Finset.univ.filter fun i : Fin 4 => bit i.val m.val = true).card := by decide
  exact hdec ⟨m, hm⟩

lemma mergeComp_numComps_alg {comp nc : Nat × Nat × Nat × Nat} {m : Nat}
    (hm : m < 16) (h : mergeComp comp m = some nc) :
    numComps nc + (if 2 ≤ pop4 m then pop4 m - 1 else 0) = numComps comp := by
  rcases comp with ⟨c0, c1, c2, c3⟩
  dsimp only [mergeComp] at h
  by_cases hcond : ((bit 0 m && bit 1 m && (c0 == c1)) || (bit 0 m && bit 2 m && (c0 == c2)) ||
     (bit 0 m && bit 3 m && (c0 == c3)) || (bit 1 m && bit 2 m && (c1 == c2)) ||
     (bit 1 m && bit 3 m && (c1 == c3)) || (bit 2 m && bit 3 m && (c2 == c3))) = true
  · simp only [hcond, ↓reduceIte] at h; cases h
  · simp only [hcond, ↓reduceIte] at h
    injection h with hnc; subst hnc
    let C := Finset.univ.image (fun i : Fin 4 => getC (c0, c1, c2, c3) i.val)
    let S := Finset.univ.filter (fun i : Fin 4 => bit i.val m = true)
    let T := S.image (fun i : Fin 4 => getC (c0, c1, c2, c3) i.val)
    let tgt := if bit 0 m then c0 else if bit 1 m then c1 else if bit 2 m then c2 else c3
    let touched (x : Nat) : Bool :=
      (bit 0 m && x == c0) || (bit 1 m && x == c1) || (bit 2 m && x == c2) || (bit 3 m && x == c3)
    have hT_sub : T ⊆ C := Finset.image_subset_image (Finset.subset_univ S)
    have hT_card : T.card = pop4 m := by
      rw [pop4_eq_card hm]
      apply Finset.card_image_of_injOn
      intro i hi j hj hij
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
      fin_cases i <;> fin_cases j <;> simp_all [getC]
    have htouch_mem : ∀ x, touched x = true ↔ x ∈ T := by
      intro x
      simp only [touched, T, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (((⟨b, e⟩ | ⟨b, e⟩) | ⟨b, e⟩) | ⟨b, e⟩)
        · exact ⟨0, b, e.symm⟩
        · exact ⟨1, b, e.symm⟩
        · exact ⟨2, b, e.symm⟩
        · exact ⟨3, b, e.symm⟩
      · rintro ⟨i, bi, ei⟩
        fin_cases i
        · exact Or.inl (Or.inl (Or.inl ⟨bi, ei.symm⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨bi, ei.symm⟩))
        · exact Or.inl (Or.inr ⟨bi, ei.symm⟩)
        · exact Or.inr ⟨bi, ei.symm⟩
    let ncTuple : Nat × Nat × Nat × Nat :=
      (if touched c0 then tgt else c0, if touched c1 then tgt else c1,
       if touched c2 then tgt else c2, if touched c3 then tgt else c3)
    have hget : ∀ k : Fin 4, getC ncTuple k.val =
        if touched (getC (c0, c1, c2, c3) k.val) then tgt else getC (c0, c1, c2, c3) k.val := by
      intro k; fin_cases k <;> rfl
    change numComps ncTuple + (if 2 ≤ pop4 m then pop4 m - 1 else 0) = numComps (c0, c1, c2, c3)
    rw [numComps_eq_card, numComps_eq_card]
    by_cases hSne : S.Nonempty
    · have htgt_T : tgt ∈ T := by
        rcases hSne with ⟨i, hi⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [← htouch_mem]
        fin_cases i <;> simp only [tgt, touched] <;> split_ifs <;> simp_all
      have hCnew : Finset.univ.image (fun k : Fin 4 => getC ncTuple k.val) = insert tgt (C \ T) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_sdiff, hget]
        constructor
        · rintro ⟨k, rfl⟩
          by_cases hk : touched (getC (c0, c1, c2, c3) k.val) = true
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            right
            exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), fun h => hk ((htouch_mem _).mpr h)⟩
        · rintro (rfl | ⟨hxC, hxT⟩)
          · rcases Finset.mem_image.mp htgt_T with ⟨k, _, hkeq⟩
            refine ⟨k, ?_⟩
            have : touched (getC (c0, c1, c2, c3) k.val) = true := (htouch_mem _).mpr (hkeq ▸ htgt_T)
            simp [this]
          · rcases Finset.mem_image.mp hxC with ⟨k, _, rfl⟩
            refine ⟨k, ?_⟩
            have : touched (getC (c0, c1, c2, c3) k.val) = false :=
              bool_eq_false_of_ne_true (fun ht => hxT ((htouch_mem _).mp ht))
            simp [this]
      rw [hCnew, Finset.card_insert_of_notMem (by simp [htgt_T]), Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hT_card]
      have hT_pos : 1 ≤ pop4 m := by rw [pop4_eq_card hm]; exact Finset.card_pos.mpr hSne
      have hT_le : pop4 m ≤ C.card := by rw [← hT_card]; exact Finset.card_le_card hT_sub
      show C.card - pop4 m + 1 + (if 2 ≤ pop4 m then pop4 m - 1 else 0) = C.card
      split_ifs <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hT0 : pop4 m = 0 := by rw [pop4_eq_card hm]; exact congrArg Finset.card hSne
      have hTf : ∀ x, touched x = false := by
        intro x
        apply bool_eq_false_of_ne_true
        intro ht
        have : x ∈ T := (htouch_mem x).mp ht
        simp [T, hSne] at this
      have hCeq : Finset.univ.image (fun k : Fin 4 => getC ncTuple k.val) = C := by
        ext x; simp [C, hget, hTf]
      rw [hCeq, hT0]; simp [C]

lemma mergeComp_none_exists {comp : Nat × Nat × Nat × Nat} {m : Nat}
    (_ : compLt4 comp) (_ : m < 16) (h : mergeComp comp m = none) :
    ∃ i j : Fin 4, i ≠ j ∧ bit i.val m = true ∧ bit j.val m = true ∧
      getC comp i.val = getC comp j.val := by
  rcases comp with ⟨c0, c1, c2, c3⟩
  dsimp only [mergeComp] at h
  by_cases hcond : ((bit 0 m && bit 1 m && (c0 == c1)) || (bit 0 m && bit 2 m && (c0 == c2)) ||
     (bit 0 m && bit 3 m && (c0 == c3)) || (bit 1 m && bit 2 m && (c1 == c2)) ||
     (bit 1 m && bit 3 m && (c1 == c3)) || (bit 2 m && bit 3 m && (c2 == c3))) = true
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with (((((⟨⟨a, b⟩, e⟩ | ⟨⟨a, b⟩, e⟩) | ⟨⟨a, b⟩, e⟩) | ⟨⟨a, b⟩, e⟩) | ⟨⟨a, b⟩, e⟩) | ⟨⟨a, b⟩, e⟩)
    · exact ⟨0, 1, by decide, a, b, e⟩
    · exact ⟨0, 2, by decide, a, b, e⟩
    · exact ⟨0, 3, by decide, a, b, e⟩
    · exact ⟨1, 2, by decide, a, b, e⟩
    · exact ⟨1, 3, by decide, a, b, e⟩
    · exact ⟨2, 3, by decide, a, b, e⟩
  · have hcf : ((bit 0 m && bit 1 m && (c0 == c1)) || (bit 0 m && bit 2 m && (c0 == c2)) ||
       (bit 0 m && bit 3 m && (c0 == c3)) || (bit 1 m && bit 2 m && (c1 == c2)) ||
       (bit 1 m && bit 3 m && (c1 == c3)) || (bit 2 m && bit 3 m && (c2 == c3))) = false :=
      bool_eq_false_of_ne_true hcond
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h

lemma mergeComp_some_facts {comp nc : Nat × Nat × Nat × Nat} {m : Nat}
    (hc : compLt4 comp) (hm : m < 16) (h : mergeComp comp m = some nc) :
    compLt4 nc ∧
    numComps nc + (if 2 ≤ pop4 m then pop4 m - 1 else 0) = numComps comp ∧
    ∀ a b : Fin 4,
      (getC nc a.val = getC nc b.val) ↔
        (getC comp a.val = getC comp b.val ∨
         (∃ i : Fin 4, bit i.val m = true ∧ getC comp a.val = getC comp i.val) ∧
         (∃ j : Fin 4, bit j.val m = true ∧ getC comp b.val = getC comp j.val)) := by
  rcases comp with ⟨c0, c1, c2, c3⟩
  rcases hc with ⟨h0, h1, h2, h3⟩
  have hnum : numComps nc + (if 2 ≤ pop4 m then pop4 m - 1 else 0) = numComps (c0, c1, c2, c3) :=
    mergeComp_numComps_alg hm h
  dsimp only [mergeComp] at h
  by_cases hcond : ((bit 0 m && bit 1 m && (c0 == c1)) || (bit 0 m && bit 2 m && (c0 == c2)) ||
     (bit 0 m && bit 3 m && (c0 == c3)) || (bit 1 m && bit 2 m && (c1 == c2)) ||
     (bit 1 m && bit 3 m && (c1 == c3)) || (bit 2 m && bit 3 m && (c2 == c3))) = true
  · simp only [hcond, ↓reduceIte] at h; cases h
  · simp only [hcond, ↓reduceIte] at h
    injection h with hnc
    subst hnc
    let tgt := if bit 0 m then c0 else if bit 1 m then c1 else if bit 2 m then c2 else c3
    let touched (x : Nat) : Bool :=
      (bit 0 m && x == c0) || (bit 1 m && x == c1) || (bit 2 m && x == c2) || (bit 3 m && x == c3)
    let ncTuple : Nat × Nat × Nat × Nat :=
      (if touched c0 then tgt else c0, if touched c1 then tgt else c1,
       if touched c2 then tgt else c2, if touched c3 then tgt else c3)
    have htgt_lt : tgt < 4 := by dsimp [tgt]; split_ifs <;> omega
    have hlt' : compLt4 ncTuple := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [ncTuple] <;> split_ifs <;> omega
    have htouch_iff : ∀ x, touched x = true ↔ ∃ i : Fin 4, bit i.val m = true ∧ x = getC (c0, c1, c2, c3) i.val := by
      intro x
      simp only [touched, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (((⟨b, e⟩ | ⟨b, e⟩) | ⟨b, e⟩) | ⟨b, e⟩)
        · exact ⟨0, b, e⟩
        · exact ⟨1, b, e⟩
        · exact ⟨2, b, e⟩
        · exact ⟨3, b, e⟩
      · rintro ⟨i, bi, ei⟩
        fin_cases i
        · exact Or.inl (Or.inl (Or.inl ⟨bi, ei⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨bi, ei⟩))
        · exact Or.inl (Or.inr ⟨bi, ei⟩)
        · exact Or.inr ⟨bi, ei⟩
    change compLt4 ncTuple ∧ _ ∧ ∀ a b : Fin 4, (getC ncTuple a.val = getC ncTuple b.val) ↔ _
    refine ⟨hlt', hnum, ?_⟩
    intro a b
    have hget : ∀ k : Fin 4, getC ncTuple k.val =
        if touched (getC (c0, c1, c2, c3) k.val) then tgt else getC (c0, c1, c2, c3) k.val := by
      intro k; fin_cases k <;> rfl
    rw [hget a, hget b, ← htouch_iff, ← htouch_iff]
    by_cases ha : touched (getC (c0, c1, c2, c3) a.val) = true <;>
    by_cases hb : touched (getC (c0, c1, c2, c3) b.val) = true
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, and_false, or_false]
      have hne_ab : getC (c0, c1, c2, c3) a.val ≠ getC (c0, c1, c2, c3) b.val := by
        intro heq; rw [heq] at ha; exact hb ha
      have hne_tb : tgt ≠ getC (c0, c1, c2, c3) b.val := by
        intro heq
        rcases (htouch_iff _).mp ha with ⟨i, bi, _⟩
        have ht_true : touched tgt = true := by
          fin_cases i <;> simp only [tgt, touched] <;> split_ifs <;> simp_all
        rw [heq] at ht_true; exact hb ht_true
      simp [hne_ab, hne_tb]
    · simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, false_and, or_false]
      have hne_ab : getC (c0, c1, c2, c3) a.val ≠ getC (c0, c1, c2, c3) b.val := by
        intro heq; rw [← heq] at hb; exact ha hb
      have hne_at : getC (c0, c1, c2, c3) a.val ≠ tgt := by
        intro heq
        rcases (htouch_iff _).mp hb with ⟨i, bi, _⟩
        have ht_true : touched tgt = true := by
          fin_cases i <;> simp only [tgt, touched] <;> split_ifs <;> simp_all
        rw [← heq] at ht_true; exact ha ht_true
      simp [hne_ab, hne_at]
    · simp [ha, hb]

structure CompInv (W : Fin 9 → Word) (used : List (Option (Fin 9))) (comp : Nat × Nat × Nat × Nat) : Prop where
  hlt : compLt4 comp
  hchain : ∀ c1 c2 : Fin 4, getC comp c1.val = getC comp c2.val → Nonempty (Chain W used c1 c2)
  hclosed : ∀ v ∈ used, ∀ c1 c2 : Fin 4,
    hasSpecial W c1 v = true → hasSpecial W c2 v = true → getC comp c1.val = getC comp c2.val

lemma compInv_init (W : Fin 9 → Word) : CompInv W [] (0, 1, 2, 3) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro c1 c2 heq
    have hEq : c1 = c2 := by fin_cases c1 <;> fin_cases c2 <;> simp_all [getC]
    subst hEq
    exact ⟨⟨[c1], [], rfl, rfl, rfl, List.nodup_singleton c1, List.nodup_nil,
      by simp, fun i hi => by simp at hi⟩⟩
  · intro v hv; simp at hv

lemma chain_same_comp {W : Fin 9 → Word} {used : List (Option (Fin 9))} {comp : Nat × Nat × Nat × Nat}
    (hinv : CompInv W used comp) {c1 c2 : Fin 4} (Ch : Chain W used c1 c2) :
    (∀ c ∈ Ch.cols, getC comp c.val = getC comp c1.val) ∧
    (∀ v ∈ Ch.vs, ∀ c : Fin 4, hasSpecial W c v = true → getC comp c.val = getC comp c1.val) := by
  have hcol_idx : ∀ k (hk : k < Ch.cols.length), getC comp (Ch.cols[k]'hk).val = getC comp c1.val := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := Ch.hhead
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk] at h0
      exact congrArg (fun x : Fin 4 => getC comp x.val) (Option.some.inj h0)
    | succ k ih =>
      intro hk
      have hk1 : k < Ch.vs.length := by have := Ch.hlen; omega
      have hk0 : k < Ch.cols.length := by omega
      have he := Ch.hedge k hk1
      have hsame := hinv.hclosed (Ch.vs[k]'hk1) (Ch.hv_used _ (List.getElem_mem hk1))
        (Ch.cols[k + 1]'hk) (Ch.cols[k]'hk0) he.2 he.1
      rw [hsame, ih hk0]
  constructor
  · intro c hc
    rcases List.getElem_of_mem hc with ⟨k, hk, rfl⟩
    exact hcol_idx k hk
  · intro v hv c hsc
    rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
    have he := Ch.hedge k hk
    have hk0 : k < Ch.cols.length := by have := Ch.hlen; omega
    have hsame := hinv.hclosed (Ch.vs[k]'hk) (Ch.hv_used _ (List.getElem_mem hk))
      c (Ch.cols[k]'hk0) hsc he.1
    rw [hsame, hcol_idx k hk0]

def chain_concat {W : Fin 9 → Word} {used : List (Option (Fin 9))} {comp : Nat × Nat × Nat × Nat}
    (hinv : CompInv W used comp) {a c1 c2 b : Fin 4}
    (hdiff : getC comp a.val ≠ getC comp b.val)
    (hca : getC comp a.val = getC comp c1.val) (hcb : getC comp b.val = getC comp c2.val)
    (Ch1 : Chain W used a c1) (Ch2 : Chain W used c2 b)
    {v : Option (Fin 9)} (hv_new : v ∉ used)
    (hc1 : hasSpecial W c1 v = true) (hc2 : hasSpecial W c2 v = true) :
    Chain W (v :: used) a b := by
  have ⟨h1c, h1v⟩ := chain_same_comp hinv Ch1
  have ⟨h2c, h2v⟩ := chain_same_comp hinv Ch2
  have hdisj_c : ∀ x ∈ Ch1.cols, x ∉ Ch2.cols := by
    intro x hx1 hx2
    exact hdiff ((h1c x hx1).symm.trans ((h2c x hx2).trans hcb.symm))
  have hdisj_v : ∀ u ∈ Ch1.vs, u ∉ Ch2.vs := by
    intro u hu1 hu2
    rcases List.getElem_of_mem hu1 with ⟨k, hk, rfl⟩
    have he := Ch1.hedge k hk
    have h1 := h1v _ hu1 _ he.1
    have h2 := h2v _ hu2 _ he.1
    exact hdiff (h1.symm.trans (h2.trans hcb.symm))
  have hv_not1 : v ∉ Ch1.vs := fun h => hv_new (Ch1.hv_used v h)
  have hv_not2 : v ∉ Ch2.vs := fun h => hv_new (Ch2.hv_used v h)
  have h1ne : Ch1.cols ≠ [] := by intro h; have := Ch1.hlen; simp [h] at this
  have h2ne : Ch2.cols ≠ [] := by intro h; have := Ch2.hlen; simp [h] at this
  refine
    { cols := Ch1.cols ++ Ch2.cols
      vs := Ch1.vs ++ [v] ++ Ch2.vs
      hlen := by have := Ch1.hlen; have := Ch2.hlen; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      hhead := by rw [List.head?_append_of_ne_nil _ h1ne]; exact Ch1.hhead
      hlast := by rw [List.getLast?_append_of_ne_nil _ h2ne]; exact Ch2.hlast
      hcol_nodup := List.nodup_append.mpr ⟨Ch1.hcol_nodup, Ch2.hcol_nodup, fun x hx1 y hx2 hxy => hdisj_c x hx1 (hxy ▸ hx2)⟩
      hv_nodup := by
        rw [List.append_assoc]
        apply List.nodup_append.mpr
        refine ⟨Ch1.hv_nodup, List.nodup_cons.mpr ⟨hv_not2, Ch2.hv_nodup⟩, ?_⟩
        intro x hx1 y hy hxy
        subst hxy
        simp only [List.singleton_append, List.mem_cons] at hy
        rcases hy with rfl | hx2
        · exact hv_not1 hx1
        · exact hdisj_v x hx1 hx2
      hv_used := by
        intro u hu
        have h1 : (u ∈ Ch1.vs ++ [v] ++ Ch2.vs) ↔ u ∈ Ch1.vs ∨ u = v ∨ u ∈ Ch2.vs := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
        rcases h1.mp hu with h1' | rfl | h2'
        · exact List.mem_cons_of_mem v (Ch1.hv_used u h1')
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem v (Ch2.hv_used u h2')
      hedge := ?_ }
  intro i hi
  have hlen1 := Ch1.hlen; have hlen2 := Ch2.hlen
  have hi_len : i < Ch1.vs.length + 1 + Ch2.vs.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
  by_cases hlt : i < Ch1.vs.length
  · have hv_eq : (Ch1.vs ++ [v] ++ Ch2.vs)[i]'hi = Ch1.vs[i]'hlt := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
    have hc_eq1 : (Ch1.cols ++ Ch2.cols)[i]'(by simp; omega) = Ch1.cols[i]'(by omega) := by
      rw [List.getElem_append_left (by omega)]
    have hc_eq2 : (Ch1.cols ++ Ch2.cols)[i + 1]'(by simp; omega) = Ch1.cols[i + 1]'(by omega) := by
      rw [List.getElem_append_left (by omega)]
    rw [hv_eq, hc_eq1, hc_eq2]
    exact Ch1.hedge i hlt
  · by_cases heq : i = Ch1.vs.length
    · subst heq
      have hv_eq : (Ch1.vs ++ [v] ++ Ch2.vs)[Ch1.vs.length]'hi = v := by
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
            List.getElem_append_right (le_refl _)]
        simp
      have hc_eq1 : (Ch1.cols ++ Ch2.cols)[Ch1.vs.length]'(by simp; omega) = c1 := by
        rw [List.getElem_append_left (by omega)]
        have hl := Ch1.hlast
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
        have hsub : Ch1.cols.length - 1 = Ch1.vs.length := by omega
        simpa [hsub] using Option.some.inj hl
      have hc_eq2 : (Ch1.cols ++ Ch2.cols)[Ch1.vs.length + 1]'(by simp; omega) = c2 := by
        rw [List.getElem_append_right (by omega)]
        have hh := Ch2.hhead
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
        have hsub : Ch1.vs.length + 1 - Ch1.cols.length = 0 := by omega
        simpa [hsub] using Option.some.inj hh
      rw [hv_eq, hc_eq1, hc_eq2]
      exact ⟨hc1, hc2⟩
    · have hgt : Ch1.vs.length + 1 ≤ i := by omega
      let j := i - (Ch1.vs.length + 1)
      have hj : j < Ch2.vs.length := by omega
      have hv_eq : (Ch1.vs ++ [v] ++ Ch2.vs)[i]'hi = Ch2.vs[j]'hj := by
        rw [List.getElem_append_right (by simp; omega)]
        have : i - (Ch1.vs ++ [v]).length = j := by simp [j]
        simp only [this]
      have hc_eq1 : (Ch1.cols ++ Ch2.cols)[i]'(by simp; omega) = Ch2.cols[j]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        have : i - Ch1.cols.length = j := by omega
        simp only [this]
      have hc_eq2 : (Ch1.cols ++ Ch2.cols)[i + 1]'(by simp; omega) = Ch2.cols[j + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        have : i + 1 - Ch1.cols.length = j + 1 := by omega
        simp only [this]
      rw [hv_eq, hc_eq1, hc_eq2]
      exact Ch2.hedge j hj

lemma compInv_step {W : Fin 9 → Word} (hW : ResolvesW W)
    {used : List (Option (Fin 9))} {comp : Nat × Nat × Nat × Nat}
    (hinv : CompInv W used comp) {v : Option (Fin 9)} (hv_new : v ∉ used)
    {m : Nat} (hm : m < 16) (hbit : ∀ c : Fin 4, bit c.val m = hasSpecial W c v) :
    ∃ nc, mergeComp comp m = some nc ∧ CompInv W (v :: used) nc ∧
      numComps nc + (if 2 ≤ pop4 m then pop4 m - 1 else 0) = numComps comp := by
  cases hm_res : mergeComp comp m with
  | none =>
    exfalso
    rcases mergeComp_none_exists hinv.hlt hm hm_res with ⟨i, j, hij, bi, bj, hceq⟩
    rw [hbit i] at bi; rw [hbit j] at bj
    rcases hinv.hchain i j hceq with ⟨Ch⟩
    exact no_closed_cycle hW hij Ch hv_new bi bj
  | some nc =>
    rcases mergeComp_some_facts hinv.hlt hm hm_res with ⟨hlt', hnum, hiff⟩
    refine ⟨nc, rfl, ⟨hlt', ?_, ?_⟩, hnum⟩
    · intro a b hab
      rcases (hiff a b).mp hab with hsame | ⟨⟨c1, bc1, ha1⟩, ⟨c2, bc2, hb2⟩⟩
      · rcases hinv.hchain a b hsame with ⟨Ch⟩
        exact ⟨{ Ch with hv_used := fun u hu => List.mem_cons_of_mem v (Ch.hv_used u hu) }⟩
      · by_cases hsame : getC comp a.val = getC comp b.val
        · rcases hinv.hchain a b hsame with ⟨Ch⟩
          exact ⟨{ Ch with hv_used := fun u hu => List.mem_cons_of_mem v (Ch.hv_used u hu) }⟩
        · rcases hinv.hchain a c1 ha1 with ⟨Ch1⟩
          rcases hinv.hchain c2 b hb2.symm with ⟨Ch2⟩
          rw [hbit c1] at bc1; rw [hbit c2] at bc2
          exact ⟨chain_concat hinv hsame ha1 hb2 Ch1 Ch2 hv_new bc1 bc2⟩
    · intro u hu c1 c2 hc1 hc2
      simp only [List.mem_cons] at hu
      apply (hiff c1 c2).mpr
      rcases hu with rfl | hu_old
      · right
        exact ⟨⟨c1, (hbit c1).symm ▸ hc1, rfl⟩, ⟨c2, (hbit c2).symm ▸ hc2, rfl⟩⟩
      · left
        exact hinv.hclosed u hu_old c1 c2 hc1 hc2

/-! ### Part 4: Canonicalization and Profile Enumeration Completeness -/

def maskOrder : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 8
  | 5 => 3 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 9
  | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | _ => 15

def maskRank : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 4 => 3 | 8 => 4
  | 3 => 5 | 5 => 6 | 6 => 7 | 7 => 8 | 9 => 9
  | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | _ => 15

lemma maskOrder_maskRank : ∀ m : Fin 16, maskOrder (maskRank m.val) = m.val := by decide
lemma maskRank_maskOrder : ∀ rk : Fin 16, maskRank (maskOrder rk.val) = rk.val := by decide
lemma maskRank_lt : ∀ m : Fin 16, maskRank m.val < 16 := by decide
lemma maskRank_ge5_iff : ∀ m : Fin 16, (5 ≤ maskRank m.val) ↔ (2 ≤ pop4 m.val) := by decide

def allPerms4 : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

def permMask4 (p : Nat × Nat × Nat × Nat) (m : Nat) : Nat :=
  (if bit 0 m then pow2 p.1 else 0) +
  (if bit 1 m then pow2 p.2.1 else 0) +
  (if bit 2 m then pow2 p.2.2.1 else 0) +
  (if bit 3 m then pow2 p.2.2.2 else 0)

def pTuple (σ : Equiv.Perm (Fin 4)) : Nat × Nat × Nat × Nat :=
  ((σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val)

lemma pTuple_mem_allPerms4 (σ : Equiv.Perm (Fin 4)) : pTuple σ ∈ allPerms4 := by
  have hdec : all4 (fun a0 => all4 (fun a1 => all4 (fun a2 => all4 (fun a3 =>
      if a0 != a1 && a0 != a2 && a0 != a3 && a1 != a2 && a1 != a3 && a2 != a3 then
        decide ((a0, a1, a2, a3) ∈ allPerms4)
      else true)))) = true := by decide
  have hs := all4_true (all4_true (all4_true (all4_true hdec (σ 0)) (σ 1)) (σ 2)) (σ 3)
  have d01 : (σ 0).val ≠ (σ 1).val := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  have d02 : (σ 0).val ≠ (σ 2).val := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  have d03 : (σ 0).val ≠ (σ 3).val := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  have d12 : (σ 1).val ≠ (σ 2).val := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  have d13 : (σ 1).val ≠ (σ 3).val := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  have d23 : (σ 2).val ≠ (σ 3).val := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
  simpa [pTuple, d01, d02, d03, d12, d13, d23] using hs

lemma permMask4_all_facts :
    all16 (fun m => allPerms4.all fun t =>
      decide (permMask4 t m < 16) &&
      (bit t.1 (permMask4 t m) == bit 0 m) &&
      (bit t.2.1 (permMask4 t m) == bit 1 m) &&
      (bit t.2.2.1 (permMask4 t m) == bit 2 m) &&
      (bit t.2.2.2 (permMask4 t m) == bit 3 m)) = true := by decide

lemma bit_permMask4 (σ : Equiv.Perm (Fin 4)) {m : Nat} (hm : m < 16) (c : Fin 4) :
    bit (σ c).val (permMask4 (pTuple σ) m) = bit c.val m := by
  have hm1 := all16_true permMask4_all_facts ⟨m, hm⟩
  rw [List.all_eq_true] at hm1
  have ht := hm1 (pTuple σ) (pTuple_mem_allPerms4 σ)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, pTuple] at ht
  rcases ht with ⟨⟨⟨⟨_, b0⟩, b1⟩, b2⟩, b3⟩
  fin_cases c
  · exact b0
  · exact b1
  · exact b2
  · exact b3

lemma permMask4_lt (σ : Equiv.Perm (Fin 4)) {m : Nat} (hm : m < 16) :
    permMask4 (pTuple σ) m < 16 := by
  have hm1 := all16_true permMask4_all_facts ⟨m, hm⟩
  rw [List.all_eq_true] at hm1
  have ht := hm1 (pTuple σ) (pTuple_mem_allPerms4 σ)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  exact ht.1.1.1.1

lemma permMask4_one {m : Nat} (hm : m < 16) : permMask4 (pTuple (1 : Equiv.Perm (Fin 4))) m = m := by
  apply mask4_ext (permMask4_lt 1 hm) hm
  intro c
  simpa using bit_permMask4 1 hm c

lemma permMask4_mul (τ σ : Equiv.Perm (Fin 4)) {m : Nat} (hm : m < 16) :
    permMask4 (pTuple (τ * σ)) m = permMask4 (pTuple τ) (permMask4 (pTuple σ) m) := by
  apply mask4_ext (permMask4_lt (τ * σ) hm) (permMask4_lt τ (permMask4_lt σ hm))
  intro c
  have h1 := bit_permMask4 (τ * σ) hm ((τ * σ).symm c)
  have h2 := bit_permMask4 τ (permMask4_lt σ hm) (τ.symm c)
  have h3 := bit_permMask4 σ hm (σ.symm (τ.symm c))
  rw [Equiv.apply_symm_apply] at h1 h2 h3
  have hsymm : (τ * σ).symm c = σ.symm (τ.symm c) := rfl
  rw [hsymm] at h1
  rw [h1, h2, h3]

lemma allPerms4_exists_perm {t : Nat × Nat × Nat × Nat} (ht : t ∈ allPerms4) :
    ∃ σ : Equiv.Perm (Fin 4), pTuple σ = t := by
  have hvalid : ∀ t ∈ allPerms4,
      t.1 < 4 ∧ t.2.1 < 4 ∧ t.2.2.1 < 4 ∧ t.2.2.2 < 4 ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by decide
  rcases hvalid t ht with ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩
  let f : Fin 4 → Fin 4 := fun i => match i with
    | ⟨0, _⟩ => ⟨t.1, h0⟩ | ⟨1, _⟩ => ⟨t.2.1, h1⟩
    | ⟨2, _⟩ => ⟨t.2.2.1, h2⟩ | ⟨3, _⟩ => ⟨t.2.2.2, h3⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, Fin.ext_iff]
  have hf : Function.Bijective f := (Finite.injective_iff_bijective).mp hfinj
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  simp [pTuple, f]

lemma exists_bot_canon {m : Nat} (hm : m < 16) :
    ∃ σ : Equiv.Perm (Fin 4), permMask4 (pTuple σ) m = pow2 (pop4 m) - 1 := by
  have hdec : ∀ m : Fin 16, ∃ t ∈ allPerms4, permMask4 t m.val = pow2 (pop4 m.val) - 1 := by decide
  rcases hdec ⟨m, hm⟩ with ⟨t, ht, heq⟩
  rcases allPerms4_exists_perm ht with ⟨σ, rfl⟩
  exact ⟨σ, heq⟩

def insSort (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insSort x ys

def sortNats : List Nat → List Nat
  | [] => []
  | x :: xs => insSort x (sortNats xs)

lemma insSort_perm (x : Nat) (l : List Nat) : List.Perm (insSort x l) (x :: l) := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    simp only [insSort]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma sortNats_perm (l : List Nat) : List.Perm (sortNats l) l := by
  induction l with
  | nil => simp [sortNats]
  | cons x xs ih =>
    exact (insSort_perm x (sortNats xs)).trans (List.Perm.cons x ih)

lemma insSort_pairwise (x : Nat) {l : List Nat} (hl : l.Pairwise (· ≤ ·)) :
    (insSort x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    simp only [insSort]
    rcases List.pairwise_cons.mp hl with ⟨hy, hys⟩
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz => by
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hxy
        · exact le_trans hxy (hy z hz), hl⟩
    · apply List.pairwise_cons.mpr
      refine ⟨fun z hz => ?_, ih hys⟩
      have hz' : z ∈ x :: ys := (insSort_perm x ys).subset hz
      simp only [List.mem_cons] at hz'
      rcases hz' with rfl | hz'
      · omega
      · exact hy z hz'

lemma sortNats_pairwise (l : List Nat) : (sortNats l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortNats]
  | cons x xs ih => exact insSort_pairwise x ih

lemma pairwise_perm_eq {l1 l2 : List Nat} (hp : List.Perm l1 l2)
    (h1 : l1.Pairwise (· ≤ ·)) (h2 : l2.Pairwise (· ≤ ·)) : l1 = l2 :=
  hp.eq_of_pairwise (fun _ _ _ _ h12 h21 => le_antisymm h12 h21) h1 h2

lemma sortNats_eq_of_perm {l1 l2 : List Nat} (hp : List.Perm l1 l2) :
    sortNats l1 = sortNats l2 :=
  pairwise_perm_eq ((sortNats_perm l1).trans (hp.trans (sortNats_perm l2).symm))
    (sortNats_pairwise l1) (sortNats_pairwise l2)

lemma sortNats_eq_self {l : List Nat} (hl : l.Pairwise (· ≤ ·)) : sortNats l = l :=
  pairwise_perm_eq (sortNats_perm l) (sortNats_pairwise l) hl

def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then lexLt as bs else false

def listKey (l : List Nat) : Nat :=
  l.foldl (fun acc x => acc * 16 + x) 0

lemma foldl_listKey_shift (l : List Nat) (acc : Nat) :
    l.foldl (fun a x => a * 16 + x) acc = acc * 16 ^ l.length + listKey l := by
  induction l generalizing acc with
  | nil => simp [listKey]
  | cons x xs ih =>
    simp only [listKey, List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 16 + x), ih x]
    ring

lemma listKey_lt_pow (l : List Nat) (hl : ∀ x ∈ l, x < 16) :
    listKey l < 16 ^ l.length := by
  induction l with
  | nil => simp [listKey]
  | cons x xs ih =>
    simp only [listKey, List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [foldl_listKey_shift]
    have hx : x < 16 := hl x (List.mem_cons_self ..)
    have hxs : listKey xs < 16 ^ xs.length := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hpow : 16 ^ (xs.length + 1) = 16 * 16 ^ xs.length := by ring
    have hmul : (x + 1) * 16 ^ xs.length ≤ 16 * 16 ^ xs.length := Nat.mul_le_mul_right _ hx
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

lemma lexLt_imp_listKey_lt : ∀ {l1 l2 : List Nat},
    l1.length = l2.length → (∀ x ∈ l1, x < 16) → (∀ x ∈ l2, x < 16) →
    lexLt l1 l2 = true → listKey l1 < listKey l2
  | [], [], _, _, _, h => by simp [lexLt] at h
  | a :: as, b :: bs, hlen, h1, h2, hlt => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ha : a < 16 := h1 a (List.mem_cons_self ..)
    have hb : b < 16 := h2 b (List.mem_cons_self ..)
    have has : ∀ x ∈ as, x < 16 := fun x hx => h1 x (List.mem_cons_of_mem a hx)
    have hbs : ∀ x ∈ bs, x < 16 := fun x hx => h2 x (List.mem_cons_of_mem b hx)
    have hk1 : listKey as < 16 ^ as.length := listKey_lt_pow as has
    have hk2 : listKey bs < 16 ^ bs.length := listKey_lt_pow bs hbs
    have heq1 : listKey (a :: as) = a * 16 ^ as.length + listKey as := by
      simp only [listKey, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
      exact foldl_listKey_shift as a
    have heq2 : listKey (b :: bs) = b * 16 ^ bs.length + listKey bs := by
      simp only [listKey, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
      exact foldl_listKey_shift bs b
    rw [heq1, heq2, hlen]
    simp only [lexLt] at hlt
    split_ifs at hlt with hab heq
    · have hmul : (a + 1) * 16 ^ bs.length ≤ b * 16 ^ bs.length :=
        Nat.mul_le_mul_right _ hab
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rw [hlen] at hk1
      omega
    · have hab' : a = b := beq_iff_eq.mp heq
      subst hab'
      have hrec := lexLt_imp_listKey_lt hlen has hbs hlt
      omega

def isCanonRank (mBot : Nat) (ms : List Nat) : Bool :=
  let rm := ms.map maskRank
  allPerms4.all fun p =>
    if permMask4 p mBot == mBot then
      !(lexLt (sortNats (ms.map fun m => maskRank (permMask4 p m))) rm)
    else true

def permCols (W : Fin 9 → Word) (σ : Equiv.Perm (Fin 4)) : Fin 9 → Word :=
  fun r c => W r (σ.symm c)

lemma resolvesW_permCols {W : Fin 9 → Word} (hW : ResolvesW W) (σ : Equiv.Perm (Fin 4)) :
    ResolvesW (permCols W σ) := by
  intro x y hxy
  have hmatch : ∀ w : Word, ∀ z : Word, matchCount (fun c => z (σ.symm c)) (fun c => w (σ.symm c)) = matchCount z w := by
    intro w z
    have h1 : ∀ a b : Word, matchCount a b = ∑ c : Fin 4, if a c = b c then 1 else 0 := by
      intro a b; simp only [matchCount, Fin.sum_univ_four]
      have : ∀ c : Fin 4, (if (a c == b c) = true then 1 else 0) = (if a c = b c then 1 else 0) := by
        intro c; by_cases h : a c = b c <;> simp [h]
      simp only [this]
    rw [h1, h1]
    exact Equiv.sum_comp σ.symm (fun c => if z c = w c then 1 else 0)
  have hxy' : (fun c => x (σ c)) = (fun c => y (σ c)) := by
    apply hW
    funext r
    have hr := congrFun hxy r
    have hx := hmatch (W r) (fun c => x (σ c))
    have hy := hmatch (W r) (fun c => y (σ c))
    simp only [Equiv.apply_symm_apply] at hx hy
    change matchCount x (fun c => W r (σ.symm c)) = matchCount y (fun c => W r (σ.symm c)) at hr
    dsimp only
    rw [← hx, ← hy]
    exact hr
  funext c
  have := congrFun hxy' (σ.symm c)
  simpa using this

lemma fiberMask_permCols (W : Fin 9 → Word) (σ : Equiv.Perm (Fin 4)) (c : Fin 4) (a : Fin 6) :
    fiberMask (permCols W σ) c a = fiberMask W (σ.symm c) a := rfl

lemma mBot_permCols (W : Fin 9 → Word) (σ : Equiv.Perm (Fin 4)) :
    mBot (permCols W σ) = permMask4 (pTuple σ) (mBot W) := by
  apply mask4_ext (mBot_lt _) (permMask4_lt σ (mBot_lt W))
  intro c
  have h1 := bit_permMask4 σ (mBot_lt W) (σ.symm c)
  rw [Equiv.apply_symm_apply] at h1
  rw [h1, bit_mBot, bit_mBot]
  rfl

lemma rowMask_permCols (W : Fin 9 → Word) (σ : Equiv.Perm (Fin 4)) (r : Fin 9) :
    rowMask (permCols W σ) r = permMask4 (pTuple σ) (rowMask W r) := by
  apply mask4_ext (rowMask_lt _ r) (permMask4_lt σ (rowMask_lt W r))
  intro c
  have h1 := bit_permMask4 σ (rowMask_lt W r) (σ.symm c)
  rw [Equiv.apply_symm_apply] at h1
  rw [h1, bit_rowMask, bit_rowMask]
  rfl

def permMask9 (σ : Equiv.Perm (Fin 9)) (m : Nat) : Nat :=
  maskOf (fun r : Fin 9 => bit (σ r).val m)

lemma permMask9_lt (σ : Equiv.Perm (Fin 9)) (m : Nat) : permMask9 σ m < 512 :=
  maskOf_lt _

lemma bit_permMask9 (σ : Equiv.Perm (Fin 9)) (m : Nat) (r : Fin 9) :
    bit r.val (permMask9 σ m) = bit (σ r).val m :=
  bit_maskOf _ r

lemma fiberMask_permRows (W : Fin 9 → Word) (σ : Equiv.Perm (Fin 9)) (c : Fin 4) (a : Fin 6) :
    fiberMask (W ∘ σ) c a = permMask9 σ (fiberMask W c a) := by
  apply mask_ext (fiberMask_lt _ c a) (permMask9_lt _ _)
  intro r
  rw [bit_fiberMask, bit_permMask9, bit_fiberMask]
  rfl

lemma pop9_permMask9 (σ : Equiv.Perm (Fin 9)) {m : Nat} (hm : m < 512) :
    pop9 (permMask9 σ m) = pop9 m := by
  rw [permMask9, pop9_maskOf]
  conv_rhs => rw [mask_eq_maskOf hm, pop9_maskOf]
  exact Equiv.sum_comp σ (fun r : Fin 9 => if bit r.val m = true then 1 else 0)

lemma resolvesW_permRows {W : Fin 9 → Word} (hW : ResolvesW W) (σ : Equiv.Perm (Fin 9)) :
    ResolvesW (W ∘ σ) := by
  intro x y hxy
  apply hW
  funext r
  have := congrFun hxy (σ.symm r)
  simpa using this

lemma mBot_permRows (W : Fin 9 → Word) (σ : Equiv.Perm (Fin 9)) :
    mBot (W ∘ σ) = mBot W := by
  apply mask4_ext (mBot_lt _) (mBot_lt _)
  intro c
  rw [bit_mBot, bit_mBot]
  simp only [hasEmpty, decide_eq_decide]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← pop9_eq_zero_iff (fiberMask_lt W c a), ← pop9_permMask9 σ (fiberMask_lt W c a),
        ← fiberMask_permRows, ha, pop9_zero]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← pop9_eq_zero_iff (fiberMask_lt (W ∘ σ) c a), fiberMask_permRows,
        pop9_permMask9 σ (fiberMask_lt W c a), ha, pop9_zero]

lemma rowMask_permRows (W : Fin 9 → Word) (σ : Equiv.Perm (Fin 9)) (r : Fin 9) :
    rowMask (W ∘ σ) r = rowMask W (σ r) := by
  apply mask4_ext (rowMask_lt _ r) (rowMask_lt _ (σ r))
  intro c
  rw [bit_rowMask, bit_rowMask]
  simp only [isSingleton, decide_eq_decide, Function.comp_apply]
  constructor
  · intro h
    apply mask_ext (fiberMask_lt W c _) (pow2_lt_512 (σ r))
    intro r'
    have hbit := congrArg (bit (σ.symm r').val) h
    rw [fiberMask_permRows, bit_permMask9, Equiv.apply_symm_apply] at hbit
    rw [bit_pow2] at hbit
    rw [hbit, bit_pow2]
    simp [Equiv.symm_apply_eq]
  · intro h
    apply mask_ext (fiberMask_lt (W ∘ σ) c _) (pow2_lt_512 r)
    intro r'
    rw [fiberMask_permRows, bit_permMask9, h, bit_pow2, bit_pow2]
    simp [σ.injective.eq_iff]

lemma ofFn_perm_comp {n : Nat} (σ : Equiv.Perm (Fin n)) (f : Fin n → Nat) :
    List.Perm (List.ofFn (f ∘ σ)) (List.ofFn f) := by
  rw [List.perm_iff_count]
  intro a
  have hcnt : ∀ g : Fin n → Nat, (List.ofFn g).count a = (Finset.univ.filter fun i : Fin n => g i = a).card := by
    intro g
    rw [List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
    congr 1; ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Function.comp_apply,
      beq_iff_eq, Finset.mem_filter, Finset.mem_univ]
  rw [hcnt, hcnt]
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact σ.injective h
  · intro j hj; exact ⟨σ.symm j, by simpa using hj, Equiv.apply_symm_apply σ j⟩

lemma exists_canon_resolvesW {W : Fin 9 → Word} (hW : ResolvesW W) :
    ∃ W' : Fin 9 → Word, ResolvesW W' ∧
      ∃ k ≤ 4, mBot W' = pow2 k - 1 ∧
      ((List.ofFn (rowMask W')).map maskRank).Pairwise (· ≤ ·) ∧
      isCanonRank (mBot W') (List.ofFn (rowMask W')) = true := by
  rcases exists_bot_canon (mBot_lt W) with ⟨σ1, hσ1⟩
  let W1 := permCols W σ1
  have hW1 : ResolvesW W1 := resolvesW_permCols hW σ1
  have hm1 : mBot W1 = pow2 (pop4 (mBot W)) - 1 := by rw [mBot_permCols, hσ1]
  have hk_le : pop4 (mBot W) ≤ 4 := by
    have := mBot_lt W; simp only [pop4]; omega
  let Sfix : Finset (Equiv.Perm (Fin 4)) :=
    Finset.univ.filter fun σ => permMask4 (pTuple σ) (mBot W1) = mBot W1
  have h1mem : (1 : Equiv.Perm (Fin 4)) ∈ Sfix := by
    simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and]
    exact permMask4_one (mBot_lt W1)
  let obj : Equiv.Perm (Fin 4) → Nat := fun σ =>
    listKey (sortNats ((List.ofFn (rowMask W1)).map fun m => maskRank (permMask4 (pTuple σ) m)))
  rcases Finset.exists_min_image Sfix obj ⟨1, h1mem⟩ with ⟨σ2, hσ2_mem, hσ2_min⟩
  have hσ2_fix : permMask4 (pTuple σ2) (mBot W1) = mBot W1 := by
    simpa [Sfix] using hσ2_mem
  let W2 := permCols W1 σ2
  have hW2 : ResolvesW W2 := resolvesW_permCols hW1 σ2
  have hm2 : mBot W2 = pow2 (pop4 (mBot W)) - 1 := by
    rw [mBot_permCols, hσ2_fix, hm1]
  let σr : Equiv.Perm (Fin 9) := Tuple.sort (fun r : Fin 9 => maskRank (rowMask W2 r))
  let W3 := W2 ∘ σr
  have hW3 : ResolvesW W3 := resolvesW_permRows hW2 σr
  have hm3 : mBot W3 = pow2 (pop4 (mBot W)) - 1 := by rw [mBot_permRows, hm2]
  have hmono : Monotone (fun r : Fin 9 => maskRank (rowMask W3 r)) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun r : Fin 9 => maskRank (rowMask W2 r)) hij
    simpa [W3, rowMask_permRows, σr] using h
  have hpw : ((List.ofFn (rowMask W3)).map maskRank).Pairwise (· ≤ ·) := by
    rw [List.map_ofFn]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact hmono (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hperm_rows : ∀ (g : Nat → Nat),
      List.Perm ((List.ofFn (rowMask W3)).map g) ((List.ofFn (rowMask W2)).map g) := by
    intro g
    rw [List.map_ofFn, List.map_ofFn]
    have hcomp : g ∘ rowMask W3 = (g ∘ rowMask W2) ∘ σr := by
      funext r; simp [W3, rowMask_permRows]
    rw [hcomp]
    exact ofFn_perm_comp σr (g ∘ rowMask W2)
  have hrm3_eq : (List.ofFn (rowMask W3)).map maskRank =
      sortNats ((List.ofFn (rowMask W2)).map maskRank) := by
    rw [← sortNats_eq_self hpw]
    exact sortNats_eq_of_perm (hperm_rows maskRank)
  have hcanon : isCanonRank (mBot W3) (List.ofFn (rowMask W3)) = true := by
    simp only [isCanonRank, List.all_eq_true]
    intro t ht
    split_ifs with hfix
    · simp only [Bool.not_eq_true']
      by_contra hlt_ne
      have hlt : lexLt (sortNats ((List.ofFn (rowMask W3)).map fun m => maskRank (permMask4 t m)))
          ((List.ofFn (rowMask W3)).map maskRank) = true := by
        cases h : lexLt _ _ <;> simp_all
      rcases allPerms4_exists_perm ht with ⟨τ, rfl⟩
      have hτfix : permMask4 (pTuple τ) (mBot W2) = mBot W2 := by
        have := beq_iff_eq.mp hfix; rwa [mBot_permRows] at this
      have hτσ_mem : τ * σ2 ∈ Sfix := by
        simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [permMask4_mul τ σ2 (mBot_lt W1), hσ2_fix]
        simpa [W2, mBot_permCols, hσ2_fix] using hτfix
      have hle := hσ2_min (τ * σ2) hτσ_mem
      have hmap2 : (List.ofFn (rowMask W2)).map maskRank =
          (List.ofFn (rowMask W1)).map (fun m => maskRank (permMask4 (pTuple σ2) m)) := by
        rw [List.map_ofFn, List.map_ofFn]
        congr 1; funext r; simp [W2, rowMask_permCols]
      have hmap3 : (List.ofFn (rowMask W2)).map (fun m => maskRank (permMask4 (pTuple τ) m)) =
          (List.ofFn (rowMask W1)).map (fun m => maskRank (permMask4 (pTuple (τ * σ2)) m)) := by
        rw [List.map_ofFn, List.map_ofFn]
        congr 1; funext r
        simp [W2, rowMask_permCols, permMask4_mul τ σ2 (rowMask_lt W1 r)]
      have hsort_eq : sortNats ((List.ofFn (rowMask W3)).map fun m => maskRank (permMask4 (pTuple τ) m)) =
          sortNats ((List.ofFn (rowMask W1)).map fun m => maskRank (permMask4 (pTuple (τ * σ2)) m)) := by
        rw [← hmap3]
        exact sortNats_eq_of_perm (hperm_rows (fun m => maskRank (permMask4 (pTuple τ) m)))
      have hlen1 : (sortNats ((List.ofFn (rowMask W3)).map fun m => maskRank (permMask4 (pTuple τ) m))).length = 9 := by
        rw [(sortNats_perm _).length_eq]; simp
      have hlen2 : ((List.ofFn (rowMask W3)).map maskRank).length = 9 := by simp
      have hlt16_1 : ∀ x ∈ sortNats ((List.ofFn (rowMask W3)).map fun m => maskRank (permMask4 (pTuple τ) m)), x < 16 := by
        intro x hx
        have hx' := (sortNats_perm _).subset hx
        simp only [List.mem_map, List.mem_ofFn] at hx'
        rcases hx' with ⟨m, ⟨r, rfl⟩, rfl⟩
        exact maskRank_lt ⟨permMask4 (pTuple τ) (rowMask W3 r), permMask4_lt τ (rowMask_lt W3 r)⟩
      have hlt16_2 : ∀ x ∈ (List.ofFn (rowMask W3)).map maskRank, x < 16 := by
        intro x hx
        simp only [List.mem_map, List.mem_ofFn] at hx
        rcases hx with ⟨m, ⟨r, rfl⟩, rfl⟩
        exact maskRank_lt ⟨rowMask W3 r, rowMask_lt W3 r⟩
      have hkey_lt := lexLt_imp_listKey_lt (hlen1.trans hlen2.symm) hlt16_1 hlt16_2 hlt
      rw [hsort_eq, hrm3_eq, hmap2] at hkey_lt
      exact absurd hkey_lt (not_lt.mpr hle)
    · rfl
  exact ⟨W3, hW3, pop4 (mBot W), hk_le, hm3, hpw, hcanon⟩

/-! #### Profile Enumerator and Completeness -/

def rangeFromTo (lo hi : Nat) : List Nat :=
  if lo ≤ hi then (List.range (hi + 1 - lo)).map (· + lo) else []

lemma mem_rangeFromTo {lo hi x : Nat} : x ∈ rangeFromTo lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [rangeFromTo]
  split_ifs with h
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - lo, by omega, by omega⟩
  · simp; omega

def emitSingles (mBot : Nat) (min0 min1 min2 min3 max0 max1 max2 max3 : Nat)
    (chosen : List Nat) (mc0 mc1 mc2 mc3 : Nat) : List (Nat × List Nat) :=
  let remRows := 9 - chosen.length
  let lo0 := min0 - mc0; let lo1 := min1 - mc1; let lo2 := min2 - mc2; let lo3 := min3 - mc3
  let hi0 := max0 - mc0; let hi1 := max1 - mc1; let hi2 := max2 - mc2; let hi3 := max3 - mc3
  if mc0 ≤ max0 && mc1 ≤ max1 && mc2 ≤ max2 && mc3 ≤ max3 &&
     lo0 ≤ hi0 && lo1 ≤ hi1 && lo2 ≤ hi2 && lo3 ≤ hi3 &&
     lo0 + lo1 + lo2 + lo3 ≤ remRows then
    (rangeFromTo lo0 (Nat.min hi0 remRows)).flatMap fun s0 =>
      let r1 := remRows - s0
      if lo1 + lo2 + lo3 ≤ r1 then
        (rangeFromTo lo1 (Nat.min hi1 (r1 - lo2 - lo3))).flatMap fun s1 =>
          let r2 := r1 - s1
          (rangeFromTo lo2 (Nat.min hi2 (r2 - lo3))).flatMap fun s2 =>
            let r3 := r2 - s2
            (rangeFromTo lo3 (Nat.min hi3 r3)).flatMap fun s3 =>
              let z := r3 - s3
              let t := List.replicate z 0 ++ List.replicate s0 1 ++ List.replicate s1 2 ++
                       List.replicate s2 4 ++ List.replicate s3 8 ++ chosen
              if isCanonRank mBot t then [(mBot, t)] else []
      else []
  else []

def dfsMulti (mBot min0 min1 min2 min3 max0 max1 max2 max3 : Nat) :
    Nat → Nat → List Nat → (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat → List (Nat × List Nat)
  | 0, _, chosen, _, mc0, mc1, mc2, mc3, _ =>
    emitSingles mBot min0 min1 min2 min3 max0 max1 max2 max3 chosen mc0 mc1 mc2 mc3
  | fuel + 1, lastRk, chosen, comp, mc0, mc1, mc2, mc3, edges =>
    let cur := emitSingles mBot min0 min1 min2 min3 max0 max1 max2 max3 chosen mc0 mc1 mc2 mc3
    if edges ≥ 3 || chosen.length ≥ 3 then cur
    else
      cur ++ (rangeFromTo lastRk 15).flatMap fun rk =>
        let m := maskOrder rk
        let ne := edges + (pop4 m - 1)
        let nmc0 := mc0 + (if bit 0 m then 1 else 0)
        let nmc1 := mc1 + (if bit 1 m then 1 else 0)
        let nmc2 := mc2 + (if bit 2 m then 1 else 0)
        let nmc3 := mc3 + (if bit 3 m then 1 else 0)
        if ne ≤ 3 && nmc0 ≤ max0 && nmc1 ≤ max1 && nmc2 ≤ max2 && nmc3 ≤ max3 then
          match mergeComp comp m with
          | some ncomp =>
            dfsMulti mBot min0 min1 min2 min3 max0 max1 max2 max3
              fuel rk (chosen ++ [m]) ncomp nmc0 nmc1 nmc2 nmc3 ne
          | none => []
        else []

def genProfilesK (k : Nat) : List (Nat × List Nat) :=
  let mBot := pow2 k - 1
  let initComp := match mergeComp (0, 1, 2, 3) mBot with | some c => c | none => (0, 1, 2, 3)
  let initEdges := if k ≥ 1 then k - 1 else 0
  let min0 := if bit 0 mBot then 1 else 3; let max0 := if bit 0 mBot then 4 else 5
  let min1 := if bit 1 mBot then 1 else 3; let max1 := if bit 1 mBot then 4 else 5
  let min2 := if bit 2 mBot then 1 else 3; let max2 := if bit 2 mBot then 4 else 5
  let min3 := if bit 3 mBot then 1 else 3; let max3 := if bit 3 mBot then 4 else 5
  dfsMulti mBot min0 min1 min2 min3 max0 max1 max2 max3 4 5 [] initComp 0 0 0 0 initEdges

def genProfilesUltra : List (Nat × List Nat) :=
  genProfilesK 0 ++ genProfilesK 1 ++ genProfilesK 2 ++ genProfilesK 3 ++ genProfilesK 4

lemma sorted_lt5_decomp {l : List Nat}
    (hlt : ∀ m ∈ l, m < 16 ∧ maskRank m < 5)
    (hpw : (l.map maskRank).Pairwise (· ≤ ·)) :
    ∃ z s0 s1 s2 s3 : Nat,
      l = List.replicate z 0 ++ List.replicate s0 1 ++ List.replicate s1 2 ++
          List.replicate s2 4 ++ List.replicate s3 8 := by
  have hmem : ∀ m, m < 16 → maskRank m < 5 → m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 := by
    intro m hm hr
    have hdec : ∀ m : Fin 16, maskRank m.val < 5 →
        m.val = 0 ∨ m.val = 1 ∨ m.val = 2 ∨ m.val = 4 ∨ m.val = 8 := by decide
    exact hdec ⟨m, hm⟩ hr
  let z := l.count 0; let s0 := l.count 1; let s1 := l.count 2; let s2 := l.count 4; let s3 := l.count 8
  refine ⟨z, s0, s1, s2, s3, ?_⟩
  let t := List.replicate z 0 ++ List.replicate s0 1 ++ List.replicate s1 2 ++
           List.replicate s2 4 ++ List.replicate s3 8
  have hperm : List.Perm l t := by
    rw [List.perm_iff_count]
    intro a
    simp only [t, List.count_append, List.count_replicate]
    by_cases ha : a ∈ l
    · rcases hmem a (hlt a ha).1 (hlt a ha).2 with rfl | rfl | rfl | rfl | rfl <;> simp [z, s0, s1, s2, s3]
    · have hc0 : l.count a = 0 := List.count_eq_zero.mpr ha
      rw [hc0]
      by_cases h0 : 0 = a; · subst h0; simp [z, hc0]
      by_cases h1 : 1 = a; · subst h1; simp [s0, hc0]
      by_cases h2 : 2 = a; · subst h2; simp [s1, hc0]
      by_cases h4 : 4 = a; · subst h4; simp [s2, hc0]
      by_cases h8 : 8 = a; · subst h8; simp [s3, hc0]
      simp [h0, h1, h2, h4, h8]
  have htpw : (t.map maskRank).Pairwise (· ≤ ·) := by
    have hp_rep : ∀ (n c : Nat), (List.replicate n c).Pairwise (· ≤ ·) := fun n c =>
      List.pairwise_replicate.mpr (Or.inr (le_refl c))
    simp only [t, List.map_append, List.map_replicate, maskRank]
    apply List.pairwise_append.mpr
    refine ⟨?_, hp_rep s3 4, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨?_, hp_rep s2 3, ?_⟩
      · apply List.pairwise_append.mpr
        refine ⟨?_, hp_rep s1 2, ?_⟩
        · apply List.pairwise_append.mpr
          refine ⟨hp_rep z 0, hp_rep s0 1, ?_⟩
          intro a ha b hb; simp only [List.mem_replicate] at ha hb; omega
        · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega
      · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega
    · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega
  have hmap_eq : l.map maskRank = t.map maskRank :=
    pairwise_perm_eq (hperm.map maskRank) hpw htpw
  have hlt_t : ∀ m ∈ t, m < 16 := fun m hm => (hlt m (hperm.symm.subset hm)).1
  have hmap_inv : ∀ (ls : List Nat), (∀ m ∈ ls, m < 16) → (ls.map maskRank).map maskOrder = ls := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hxs
      simp only [List.map_cons, maskOrder_maskRank ⟨x, hxs x (List.mem_cons_self ..)⟩,
        ih (fun m hm => hxs m (List.mem_cons_of_mem x hm))]
  have h1 := hmap_inv l (fun m hm => (hlt m hm).1)
  have h2 := hmap_inv t hlt_t
  exact h1.symm.trans ((congrArg (List.map maskOrder) hmap_eq).trans h2)

lemma foldl_option_none {α β : Type} (f : α → β → Option α) (l : List β) :
    l.foldl (fun st x => st.bind (fun a => f a x)) none = none := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact ih

lemma dfsMulti_mem_suffix {mBot min0 min1 min2 min3 max0 max1 max2 max3 : Nat}
    (fuel : Nat) (lastRk : Nat) (pref suf : List Nat)
    (comp : Nat × Nat × Nat × Nat) (mc0 mc1 mc2 mc3 edges : Nat)
    (hfuel : suf.length ≤ fuel)
    (hsuf_lt : ∀ m ∈ suf, m < 16 ∧ lastRk ≤ maskRank m ∧ 2 ≤ pop4 m)
    (hsuf_pw : (suf.map maskRank).Pairwise (· ≤ ·))
    (hrun : ∀ (acc_comp : Nat × Nat × Nat × Nat) (acc_e : Nat),
      acc_comp = comp → acc_e = edges →
      ∃ final_comp final_e,
        (suf.foldl (fun st m => st.bind fun (c, e) =>
          (mergeComp c m).map fun nc => (nc, e + (pop4 m - 1))) (some (acc_comp, acc_e))) =
          some (final_comp, final_e) ∧ final_e ≤ 3)
    (hmax0 : mc0 + (suf.filter (fun m => bit 0 m)).length ≤ max0)
    (hmax1 : mc1 + (suf.filter (fun m => bit 1 m)).length ≤ max1)
    (hmax2 : mc2 + (suf.filter (fun m => bit 2 m)).length ≤ max2)
    (hmax3 : mc3 + (suf.filter (fun m => bit 3 m)).length ≤ max3)
    (hlen_tot : pref.length + suf.length ≤ 3)
    {p : Nat × List Nat}
    (hp : p ∈ emitSingles mBot min0 min1 min2 min3 max0 max1 max2 max3
      (pref ++ suf)
      (mc0 + (suf.filter (fun m => bit 0 m)).length)
      (mc1 + (suf.filter (fun m => bit 1 m)).length)
      (mc2 + (suf.filter (fun m => bit 2 m)).length)
      (mc3 + (suf.filter (fun m => bit 3 m)).length)) :
    p ∈ dfsMulti mBot min0 min1 min2 min3 max0 max1 max2 max3
      fuel lastRk pref comp mc0 mc1 mc2 mc3 edges := by
  induction suf generalizing fuel lastRk pref comp mc0 mc1 mc2 mc3 edges with
  | nil =>
    cases fuel with
    | zero => simpa [dfsMulti] using hp
    | succ fuel' =>
      simp only [dfsMulti]
      split_ifs
      · simpa using hp
      · exact List.mem_append_left _ (by simpa using hp)
  | cons m rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      have hm_lt : m < 16 := (hsuf_lt m (List.mem_cons_self ..)).1
      have hm_rk_ge : lastRk ≤ maskRank m := (hsuf_lt m (List.mem_cons_self ..)).2.1
      have hm_rk_le : maskRank m ≤ 15 := Nat.le_of_lt_succ (maskRank_lt ⟨m, hm_lt⟩)
      have hm_pop : 2 ≤ pop4 m := (hsuf_lt m (List.mem_cons_self ..)).2.2
      rcases hrun comp edges rfl rfl with ⟨fcomp, fe, hfold, hfe⟩
      simp only [List.foldl_cons, Option.bind_some] at hfold
      cases hmc : mergeComp comp m with
      | none =>
        simp only [hmc, Option.map_none] at hfold
        have hnone : ∀ l : List Nat,
            l.foldl (fun st x => st.bind fun (c, e) => (mergeComp c x).map fun nc => (nc, e + (pop4 x - 1))) none = none := by
          intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
        rw [hnone] at hfold
        cases hfold
      | some ncomp =>
        simp only [hmc, Option.map_some] at hfold
        have hne_le : edges + (pop4 m - 1) ≤ 3 := by
          have hmono : ∀ (l : List Nat) (c : Nat × Nat × Nat × Nat) (e : Nat) (fc : Nat × Nat × Nat × Nat) (fe' : Nat),
              l.foldl (fun st x => st.bind fun (c, e) => (mergeComp c x).map fun nc => (nc, e + (pop4 x - 1)))
                (some (c, e)) = some (fc, fe') → e ≤ fe' := by
            intro l
            induction l with
            | nil => intro c e fc fe' h; simp at h; omega
            | cons x xs ihx =>
              intro c e fc fe' h
              simp only [List.foldl_cons, Option.bind_some] at h
              cases hx : mergeComp c x with
              | none =>
                simp only [hx, Option.map_none] at h
                have hnone : ∀ ls : List Nat,
                    ls.foldl (fun st y => st.bind fun (c, e) => (mergeComp c y).map fun nc => (nc, e + (pop4 y - 1))) none = none := by
                  intro ls; induction ls with | nil => rfl | cons _ _ ih => exact ih
                rw [hnone] at h
                cases h
              | some nc =>
                simp only [hx, Option.map_some] at h
                have := ihx nc (e + (pop4 x - 1)) fc fe' h
                omega
          exact le_trans (hmono rest ncomp (edges + (pop4 m - 1)) fcomp fe hfold) hfe
        have hedges_lt : edges < 3 := by omega
        have hpref_lt : pref.length < 3 := by simp at hlen_tot; omega
        simp only [dfsMulti]
        have hcond_false : (decide (edges ≥ 3) || decide (pref.length ≥ 3)) = false := by
          simp [Nat.not_le.mpr hedges_lt, Nat.not_le.mpr hpref_lt]
        rw [hcond_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨maskRank m, mem_rangeFromTo.mpr ⟨hm_rk_ge, hm_rk_le⟩, ?_⟩
        have hord : maskOrder (maskRank m) = m := maskOrder_maskRank ⟨m, hm_lt⟩
        simp only [hord]
        have hnmc0 : mc0 + (if bit 0 m then 1 else 0) ≤ max0 := by
          simp only [List.filter_cons] at hmax0; cases hb : bit 0 m <;> simp [hb] at hmax0 ⊢ <;> omega
        have hnmc1 : mc1 + (if bit 1 m then 1 else 0) ≤ max1 := by
          simp only [List.filter_cons] at hmax1; cases hb : bit 1 m <;> simp [hb] at hmax1 ⊢ <;> omega
        have hnmc2 : mc2 + (if bit 2 m then 1 else 0) ≤ max2 := by
          simp only [List.filter_cons] at hmax2; cases hb : bit 2 m <;> simp [hb] at hmax2 ⊢ <;> omega
        have hnmc3 : mc3 + (if bit 3 m then 1 else 0) ≤ max3 := by
          simp only [List.filter_cons] at hmax3; cases hb : bit 3 m <;> simp [hb] at hmax3 ⊢ <;> omega
        have hif : (decide (edges + (pop4 m - 1) ≤ 3) &&
            decide (mc0 + (if bit 0 m then 1 else 0) ≤ max0) &&
            decide (mc1 + (if bit 1 m then 1 else 0) ≤ max1) &&
            decide (mc2 + (if bit 2 m then 1 else 0) ≤ max2) &&
            decide (mc3 + (if bit 3 m then 1 else 0) ≤ max3)) = true := by
          simp [hne_le, hnmc0, hnmc1, hnmc2, hnmc3]
        rw [hif]
        simp only [↓reduceIte, hmc]
        rcases List.pairwise_cons.mp hsuf_pw with ⟨hm_le_rest, hrest_pw⟩
        apply ih fuel' (maskRank m) (pref ++ [m]) ncomp
          (mc0 + (if bit 0 m then 1 else 0)) (mc1 + (if bit 1 m then 1 else 0))
          (mc2 + (if bit 2 m then 1 else 0)) (mc3 + (if bit 3 m then 1 else 0))
          (edges + (pop4 m - 1))
        · simp at hfuel; omega
        · intro x hx
          have h1 := hsuf_lt x (List.mem_cons_of_mem m hx)
          exact ⟨h1.1, hm_le_rest (maskRank x) (List.mem_map_of_mem hx), h1.2.2⟩
        · exact hrest_pw
        · intro ac ae hac hae; subst hac hae; exact ⟨fcomp, fe, hfold, hfe⟩
        · simp only [List.filter_cons] at hmax0; split_ifs at hmax0 ⊢ <;> simp at hmax0 ⊢ <;> omega
        · simp only [List.filter_cons] at hmax1; split_ifs at hmax1 ⊢ <;> simp at hmax1 ⊢ <;> omega
        · simp only [List.filter_cons] at hmax2; split_ifs at hmax2 ⊢ <;> simp at hmax2 ⊢ <;> omega
        · simp only [List.filter_cons] at hmax3; split_ifs at hmax3 ⊢ <;> simp at hmax3 ⊢ <;> omega
        · simp at hlen_tot ⊢; omega
        · have hcat : pref ++ [m] ++ rest = pref ++ (m :: rest) := by simp
          rw [hcat]
          have hc0 : mc0 + (if bit 0 m = true then 1 else 0) + (rest.filter (fun x => bit 0 x)).length =
              mc0 + ((m :: rest).filter (fun x => bit 0 x)).length := by
            simp only [List.filter_cons]; split_ifs <;> simp <;> omega
          have hc1 : mc1 + (if bit 1 m = true then 1 else 0) + (rest.filter (fun x => bit 1 x)).length =
              mc1 + ((m :: rest).filter (fun x => bit 1 x)).length := by
            simp only [List.filter_cons]; split_ifs <;> simp <;> omega
          have hc2 : mc2 + (if bit 2 m = true then 1 else 0) + (rest.filter (fun x => bit 2 x)).length =
              mc2 + ((m :: rest).filter (fun x => bit 2 x)).length := by
            simp only [List.filter_cons]; split_ifs <;> simp <;> omega
          have hc3 : mc3 + (if bit 3 m = true then 1 else 0) + (rest.filter (fun x => bit 3 x)).length =
              mc3 + ((m :: rest).filter (fun x => bit 3 x)).length := by
            simp only [List.filter_cons]; split_ifs <;> simp <;> omega
          rw [hc0, hc1, hc2, hc3]
          exact hp

lemma canon_profile_mem_genProfiles {W : Fin 9 → Word} (hW : ResolvesW W)
    {k : Nat} (hk : k ≤ 4) (hmBot : mBot W = pow2 k - 1)
    (hpw : ((List.ofFn (rowMask W)).map maskRank).Pairwise (· ≤ ·))
    (hcanon : isCanonRank (mBot W) (List.ofFn (rowMask W)) = true) :
    (mBot W, List.ofFn (rowMask W)) ∈ genProfilesUltra := by
  have hkmem : (mBot W, List.ofFn (rowMask W)) ∈ genProfilesK k := by
    -- Split List.ofFn (rowMask W) into singles (maskRank < 5) and multi (5 ≤ maskRank)
    let ms := List.ofFn (rowMask W)
    let singles := ms.filter (fun m => decide (maskRank m < 5))
    let multi := ms.filter (fun m => decide (5 ≤ maskRank m))
    have hms_split : ms = singles ++ multi := by
      have haux : ∀ (l : List Nat), (l.map maskRank).Pairwise (· ≤ ·) →
          l = l.filter (fun m => decide (maskRank m < 5)) ++
              l.filter (fun m => decide (5 ≤ maskRank m)) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          intro hpwl
          rcases List.pairwise_cons.mp hpwl with ⟨hx, hxs⟩
          by_cases h5 : maskRank x < 5
          · rw [List.filter_cons, List.filter_cons]
            simp only [decide_eq_true_eq.mpr h5, decide_eq_false (Nat.not_le.mpr h5), ↓reduceIte,
              Bool.false_eq_true, List.cons_append]
            exact congrArg (x :: ·) (ih hxs)
          · have h5' : 5 ≤ maskRank x := by omega
            have hnone : xs.filter (fun m => decide (maskRank m < 5)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy
              have := hx (maskRank y) (List.mem_map_of_mem hy)
              simp; omega
            have hall : xs.filter (fun m => decide (5 ≤ maskRank m)) = xs := by
              rw [List.filter_eq_self]
              intro y hy
              have := hx (maskRank y) (List.mem_map_of_mem hy)
              simp; omega
            rw [List.filter_cons, List.filter_cons]
            simp only [decide_eq_false h5, decide_eq_true_eq.mpr h5', ↓reduceIte,
              Bool.false_eq_true, hnone, hall, List.nil_append]
      exact haux ms hpw
    have hpw_ms : (ms.map maskRank).Pairwise (· ≤ ·) := hpw
    have hsingles_pw : (singles.map maskRank).Pairwise (· ≤ ·) := by
      rw [hms_split, List.map_append] at hpw_ms
      exact (List.pairwise_append.mp hpw_ms).1
    have hmulti_pw : (multi.map maskRank).Pairwise (· ≤ ·) := by
      rw [hms_split, List.map_append] at hpw_ms
      exact (List.pairwise_append.mp hpw_ms).2.1
    have hsingles_lt : ∀ m ∈ singles, m < 16 ∧ maskRank m < 5 := by
      intro m hm
      rw [List.mem_filter] at hm
      have ⟨r, hr⟩ := List.mem_ofFn.mp hm.1
      exact ⟨hr ▸ rowMask_lt W r, of_decide_eq_true hm.2⟩
    rcases sorted_lt5_decomp hsingles_lt hsingles_pw with ⟨z, s0, s1, s2, s3, hsing_eq⟩
    -- Acyclicity on mBot :: multi using distinct rows!
    -- Extract the Fin 9 indices of multi
    let multiIdx : List (Fin 9) := (List.finRange 9).filter (fun r => decide (5 ≤ maskRank (rowMask W r)))
    have hmulti_eq : multi = multiIdx.map (rowMask W) := by
      simp only [multi, ms, multiIdx, List.ofFn_eq_map, List.filter_map]
      rfl
    have hmultiIdx_nodup : multiIdx.Nodup := List.Nodup.filter _ (List.nodup_finRange 9)
    -- Step 0: mergeComp on mBot (special row none)
    have hbot_step := compInv_step hW (compInv_init W) (by simp : (none : Option (Fin 9)) ∉ ([] : List (Option (Fin 9))))
      (mBot_lt W) (fun c => bit_mBot W c)
    rcases hbot_step with ⟨initComp, hinit_mc, hinit_inv, hinit_num⟩
    have hpop_bot : (if 2 ≤ pop4 (mBot W) then pop4 (mBot W) - 1 else 0) = if k ≥ 1 then k - 1 else 0 := by
      have hdec : ∀ k : Fin 5,
          (if 2 ≤ pop4 (pow2 k.val - 1) then pop4 (pow2 k.val - 1) - 1 else 0) =
          (if k.val ≥ 1 then k.val - 1 else 0) := by decide
      rw [hmBot]
      exact hdec ⟨k, by omega⟩
    rw [hpop_bot] at hinit_num
    -- Fold compInv_step along multiIdx
    have hfold_aux : ∀ (idxs : List (Fin 9)) (used : List (Option (Fin 9)))
        (comp : Nat × Nat × Nat × Nat) (edges : Nat),
        idxs.Nodup →
        (∀ r ∈ idxs, some r ∉ used) →
        (∀ r ∈ idxs, 2 ≤ pop4 (rowMask W r)) →
        CompInv W used comp →
        numComps comp + edges = 4 →
        ∃ fc fe,
          (idxs.map (rowMask W)).foldl
            (fun st m => st.bind fun (c, e) => (mergeComp c m).map fun nc => (nc, e + (pop4 m - 1)))
            (some (comp, edges)) = some (fc, fe) ∧
          fe ≤ 3 ∧ edges + idxs.length ≤ fe := by
      intro idxs
      induction idxs with
      | nil =>
        intro used comp edges _ _ _ _ hnum
        have h1 : 1 ≤ numComps comp := by rcases comp with ⟨_,_,_,_⟩; simp only [numComps]; omega
        exact ⟨comp, edges, rfl, by omega, by simp⟩
      | cons r rs ihr =>
        intro used comp edges hnd hfresh hpop hinv hnum
        rcases List.nodup_cons.mp hnd with ⟨hr_not, hrs_nd⟩
        have hr_pop : 2 ≤ pop4 (rowMask W r) := hpop r (List.mem_cons_self ..)
        have hstep := compInv_step hW hinv (hfresh r (List.mem_cons_self ..))
          (rowMask_lt W r) (fun c => bit_rowMask W r c)
        rcases hstep with ⟨nc, hmc, hinv', hnum'⟩
        simp only [hr_pop, ↓reduceIte] at hnum'
        have hnum_next : numComps nc + (edges + (pop4 (rowMask W r) - 1)) = 4 := by omega
        have hfresh' : ∀ r' ∈ rs, some r' ∉ some r :: used := by
          intro r' hr' hmem
          simp only [List.mem_cons, Option.some.injEq] at hmem
          rcases hmem with rfl | hold
          · exact hr_not hr'
          · exact hfresh r' (List.mem_cons_of_mem r hr') hold
        rcases ihr (some r :: used) nc (edges + (pop4 (rowMask W r) - 1)) hrs_nd hfresh'
          (fun r' hr' => hpop r' (List.mem_cons_of_mem r hr')) hinv' hnum_next with ⟨fc, fe, hfold, hfe, hlen⟩
        refine ⟨fc, fe, ?_, hfe, by simp; omega⟩
        simp only [List.map_cons, List.foldl_cons, Option.bind_some, hmc, Option.map_some]
        exact hfold
    have hinit_num' : numComps initComp + (if k ≥ 1 then k - 1 else 0) = 4 := by
      have : numComps (0, 1, 2, 3) = 4 := by decide
      omega
    rcases hfold_aux multiIdx [none] initComp (if k ≥ 1 then k - 1 else 0) hmultiIdx_nodup
      (by intro r _; simp)
      (by intro r hr; rw [List.mem_filter] at hr; exact (maskRank_ge5_iff ⟨rowMask W r, rowMask_lt W r⟩).mp (of_decide_eq_true hr.2))
      hinit_inv hinit_num' with ⟨fc, fe, hfold_res, hfe_le, hlen_bound⟩
    rw [← hmulti_eq] at hfold_res
    have hmulti_len : multi.length ≤ 3 := by
      rw [hmulti_eq, List.length_map]; omega
    -- Compute column counts from col_deg_bounds
    have hcol_cnt : ∀ c : Fin 4,
        (ms.filter (fun m => bit c.val m)).length =
        (Finset.univ.filter fun r : Fin 9 => isSingleton W r c = true).card := by
      intro c
      have h1 : (ms.filter (fun m => bit c.val m)).length =
          ((List.finRange 9).filter (fun r : Fin 9 => isSingleton W r c)).length := by
        simp only [ms, List.ofFn_eq_map, List.filter_map, List.length_map]
        congr 1; apply List.filter_congr; intro r _; exact bit_rowMask W r c
      rw [h1]
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange 9))]
      congr 1
      ext r
      simp [List.mem_finRange]
    have hcnt_split : ∀ c : Fin 4,
        (ms.filter (fun m => bit c.val m)).length =
        (singles.filter (fun m => bit c.val m)).length +
        (multi.filter (fun m => bit c.val m)).length := by
      intro c; rw [hms_split, List.filter_append, List.length_append]
    have hsing_c0 : (singles.filter (fun m => bit 0 m)).length = s0 := by
      rw [hsing_eq]; simp [List.filter_append, List.filter_replicate, bit, pow2]
    have hsing_c1 : (singles.filter (fun m => bit 1 m)).length = s1 := by
      rw [hsing_eq]; simp [List.filter_append, List.filter_replicate, bit, pow2]
    have hsing_c2 : (singles.filter (fun m => bit 2 m)).length = s2 := by
      rw [hsing_eq]; simp [List.filter_append, List.filter_replicate, bit, pow2]
    have hsing_c3 : (singles.filter (fun m => bit 3 m)).length = s3 := by
      rw [hsing_eq]; simp [List.filter_append, List.filter_replicate, bit, pow2]
    have hdeg0 := col_deg_bounds hW ⟨0, by decide⟩; have hdeg1 := col_deg_bounds hW ⟨1, by decide⟩
    have hdeg2 := col_deg_bounds hW ⟨2, by decide⟩; have hdeg3 := col_deg_bounds hW ⟨3, by decide⟩
    rw [← bit_mBot W ⟨0, by decide⟩] at hdeg0; rw [← bit_mBot W ⟨1, by decide⟩] at hdeg1
    rw [← bit_mBot W ⟨2, by decide⟩] at hdeg2; rw [← bit_mBot W ⟨3, by decide⟩] at hdeg3
    rw [← hcol_cnt ⟨0, by decide⟩, hcnt_split ⟨0, by decide⟩] at hdeg0
    rw [← hcol_cnt ⟨1, by decide⟩, hcnt_split ⟨1, by decide⟩] at hdeg1
    rw [← hcol_cnt ⟨2, by decide⟩, hcnt_split ⟨2, by decide⟩] at hdeg2
    rw [← hcol_cnt ⟨3, by decide⟩, hcnt_split ⟨3, by decide⟩] at hdeg3
    dsimp only at hdeg0 hdeg1 hdeg2 hdeg3
    rw [hsing_c0] at hdeg0; rw [hsing_c1] at hdeg1; rw [hsing_c2] at hdeg2; rw [hsing_c3] at hdeg3
    have hlen9 : z + s0 + s1 + s2 + s3 + multi.length = 9 := by
      have : ms.length = 9 := by simp [ms]
      rw [hms_split, hsing_eq] at this
      simp at this; omega
    -- Now apply dfsMulti_mem_suffix inside genProfilesK k
    simp only [genProfilesK, ← hmBot, hinit_mc]
    let min0 := if bit 0 (mBot W) then 1 else 3; let max0 := if bit 0 (mBot W) then 4 else 5
    let min1 := if bit 1 (mBot W) then 1 else 3; let max1 := if bit 1 (mBot W) then 4 else 5
    let min2 := if bit 2 (mBot W) then 1 else 3; let max2 := if bit 2 (mBot W) then 4 else 5
    let min3 := if bit 3 (mBot W) then 1 else 3; let max3 := if bit 3 (mBot W) then 4 else 5
    have hb0 : min0 ≤ s0 + (multi.filter (fun m => bit 0 m)).length ∧ s0 + (multi.filter (fun m => bit 0 m)).length ≤ max0 := by
      dsimp only [min0, max0]; cases h : bit 0 (mBot W) <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hdeg0 ⊢ <;> exact hdeg0
    have hb1 : min1 ≤ s1 + (multi.filter (fun m => bit 1 m)).length ∧ s1 + (multi.filter (fun m => bit 1 m)).length ≤ max1 := by
      dsimp only [min1, max1]; cases h : bit 1 (mBot W) <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hdeg1 ⊢ <;> exact hdeg1
    have hb2 : min2 ≤ s2 + (multi.filter (fun m => bit 2 m)).length ∧ s2 + (multi.filter (fun m => bit 2 m)).length ≤ max2 := by
      dsimp only [min2, max2]; cases h : bit 2 (mBot W) <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hdeg2 ⊢ <;> exact hdeg2
    have hb3 : min3 ≤ s3 + (multi.filter (fun m => bit 3 m)).length ∧ s3 + (multi.filter (fun m => bit 3 m)).length ≤ max3 := by
      dsimp only [min3, max3]; cases h : bit 3 (mBot W) <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hdeg3 ⊢ <;> exact hdeg3
    apply dfsMulti_mem_suffix 4 5 [] multi initComp 0 0 0 0 (if k ≥ 1 then k - 1 else 0)
    · omega
    · intro m hm
      rw [List.mem_filter] at hm
      have ⟨r, hr⟩ := List.mem_ofFn.mp hm.1
      have hlt := hr ▸ rowMask_lt W r
      have hrk := of_decide_eq_true hm.2
      exact ⟨hlt, hrk, (maskRank_ge5_iff ⟨m, hlt⟩).mp hrk⟩
    · exact hmulti_pw
    · intro ac ae hac hae; subst hac hae; exact ⟨fc, fe, hfold_res, hfe_le⟩
    · omega
    · omega
    · omega
    · omega
    · simp; omega
    · -- Membership in emitSingles!
      simp only [List.nil_append, Nat.zero_add, emitSingles]
      have hguard : (decide ((multi.filter (fun m => bit 0 m)).length ≤ max0) &&
          decide ((multi.filter (fun m => bit 1 m)).length ≤ max1) &&
          decide ((multi.filter (fun m => bit 2 m)).length ≤ max2) &&
          decide ((multi.filter (fun m => bit 3 m)).length ≤ max3) &&
          decide (min0 - (multi.filter (fun m => bit 0 m)).length ≤ max0 - (multi.filter (fun m => bit 0 m)).length) &&
          decide (min1 - (multi.filter (fun m => bit 1 m)).length ≤ max1 - (multi.filter (fun m => bit 1 m)).length) &&
          decide (min2 - (multi.filter (fun m => bit 2 m)).length ≤ max2 - (multi.filter (fun m => bit 2 m)).length) &&
          decide (min3 - (multi.filter (fun m => bit 3 m)).length ≤ max3 - (multi.filter (fun m => bit 3 m)).length) &&
          decide (min0 - (multi.filter (fun m => bit 0 m)).length +
            (min1 - (multi.filter (fun m => bit 1 m)).length) +
            (min2 - (multi.filter (fun m => bit 2 m)).length) +
            (min3 - (multi.filter (fun m => bit 3 m)).length) ≤ 9 - multi.length)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      rw [hguard]; simp only [↓reduceIte]
      rw [List.mem_flatMap]; refine ⟨s0, mem_rangeFromTo.mpr ⟨by omega, Nat.le_min.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      have hr1 : min1 - (multi.filter (fun m => bit 1 m)).length +
          (min2 - (multi.filter (fun m => bit 2 m)).length) +
          (min3 - (multi.filter (fun m => bit 3 m)).length) ≤ 9 - multi.length - s0 := by omega
      rw [if_pos hr1]
      rw [List.mem_flatMap]; refine ⟨s1, mem_rangeFromTo.mpr ⟨by omega, Nat.le_min.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      rw [List.mem_flatMap]; refine ⟨s2, mem_rangeFromTo.mpr ⟨by omega, Nat.le_min.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      rw [List.mem_flatMap]; refine ⟨s3, mem_rangeFromTo.mpr ⟨by omega, Nat.le_min.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      have hz : 9 - multi.length - s0 - s1 - s2 - s3 = z := by omega
      have ht : List.replicate z 0 ++ List.replicate s0 1 ++ List.replicate s1 2 ++
          List.replicate s2 4 ++ List.replicate s3 8 ++ multi = ms := by
        rw [hms_split, hsing_eq]
      rw [hz, ht, hcanon]
      simp only [↓reduceIte, List.mem_singleton]
      rfl
  simp only [genProfilesUltra, List.mem_append]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inl hkmem)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hkmem)))
  · exact Or.inl (Or.inl (Or.inr hkmem))
  · exact Or.inl (Or.inr hkmem)
  · exact Or.inr hkmem

/-! ### Part 5: Refutation Verifier, Soundness, and Kernel-Checked Certificate -/

structure VState where
  k0 : List (Nat × Nat)
  k1 : List (Nat × Nat)
  k2 : List (Nat × Nat)
  k3 : List (Nat × Nat)
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat

def VState.getK (st : VState) : Nat → List (Nat × Nat)
  | 0 => st.k0 | 1 => st.k1 | 2 => st.k2 | _ => st.k3
def VState.getR (st : VState) : Nat → Nat
  | 0 => st.r0 | 1 => st.r1 | 2 => st.r2 | _ => st.r3
def VState.getN (st : VState) : Nat → Nat
  | 0 => st.n0 | 1 => st.n1 | 2 => st.n2 | _ => st.n3

def VState.push (st : VState) (c b : Nat) : VState :=
  let entry := (b, maskToB5 b)
  match c with
  | 0 => { st with k0 := entry :: st.k0, r0 := st.r0 - b, n0 := st.n0 - 1 }
  | 1 => { st with k1 := entry :: st.k1, r1 := st.r1 - b, n1 := st.n1 - 1 }
  | 2 => { st with k2 := entry :: st.k2, r2 := st.r2 - b, n2 := st.n2 - 1 }
  | _ => { st with k3 := entry :: st.k3, r3 := st.r3 - b, n3 := st.n3 - 1 }

def colSig : List (Nat × Nat) → Nat → Nat
  | [], _ => 1
  | (m, _) :: rest, r => if bit r m then (if m == pow2 r then 0 else rest.length + 2) else colSig rest r

def rowSig (st : VState) (r : Nat) : Nat :=
  colSig st.k0 r + 16 * (colSig st.k1 r + 16 * (colSig st.k2 r + 16 * colSig st.k3 r))

structure Sigs9 where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat
  s8 : Nat

def Sigs9.get (s : Sigs9) : Nat → Nat
  | 0 => s.s0 | 1 => s.s1 | 2 => s.s2 | 3 => s.s3 | 4 => s.s4 | 5 => s.s5 | 6 => s.s6 | 7 => s.s7 | _ => s.s8

def mkSigs9 (st : VState) : Sigs9 :=
  ⟨rowSig st 0, rowSig st 1, rowSig st 2, rowSig st 3, rowSig st 4, rowSig st 5, rowSig st 6, rowSig st 7, rowSig st 8⟩

lemma mkSigs9_get (st : VState) (r : Fin 9) : (mkSigs9 st).get r.val = rowSig st r.val := by
  fin_cases r <;> rfl

def allSmallerIn (sigs : Sigs9) (rem r0 b r : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    let ok := if u != r0 && bit u rem && sigs.get u == sigs.get r then bit u b else true
    ok && allSmallerIn sigs rem r0 b r u

lemma allSmallerIn_true_iff (sigs : Sigs9) (rem r0 b r : Nat) :
    ∀ n : Nat, allSmallerIn sigs rem r0 b r n = true ↔
      ∀ u < n, u ≠ r0 → bit u rem = true → sigs.get u = sigs.get r → bit u b = true := by
  intro n
  induction n with
  | zero => simp [allSmallerIn]
  | succ n ih =>
    simp only [allSmallerIn, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ u hu hne hrem hsig
      by_cases hun : u = n
      · subst hun
        have hc : (decide (u ≠ r0) && bit u rem && (sigs.get u == sigs.get r)) = true := by
          simp [hne, hrem, hsig]
        simpa [bne_iff_ne, hne, hrem, hsig] using h1
      · exact h2 u (by omega) hne hrem hsig
    · intro hall
      refine ⟨?_, fun u hu => hall u (by omega)⟩
      split_ifs with hc
      · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
        exact hall n (Nat.lt_succ_self n) hc.1.1 hc.1.2 hc.2
      · rfl

def genBlocksAux (sigs : Sigs9) (rem r0 maxExtra : Nat) : Nat → Nat → Nat → List Nat
  | 0, b, cnt => if cnt ≥ 1 then [b] else []
  | k + 1, b, cnt =>
    let r := 8 - k
    if r == r0 || !bit r rem then
      genBlocksAux sigs rem r0 maxExtra k b cnt
    else
      let without := genBlocksAux sigs rem r0 maxExtra k b cnt
      if cnt < maxExtra && allSmallerIn sigs rem r0 b r r then
        genBlocksAux sigs rem r0 maxExtra k (b + pow2 r) (cnt + 1) ++ without
      else
        without

def genCanonBlocks (st : VState) (c r0 : Nat) : List Nat :=
  let rem := st.getR c
  let kn := st.getN c
  let maxExtra := pop9 rem - 1 - 2 * (kn - 1)
  genBlocksAux (mkSigs9 st) rem r0 maxExtra 9 (pow2 r0) 0

def getElemOpt : List (Nat × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => getElemOpt xs n

lemma getElemOpt_mem {ks : List (Nat × Nat)} {n : Nat} {x : Nat × Nat}
    (h : getElemOpt ks n = some x) : x ∈ ks := by
  induction ks generalizing n with
  | nil => simp [getElemOpt] at h
  | cons y ys ih =>
    cases n with
    | zero => simp [getElemOpt] at h; subst h; exact List.mem_cons_self ..
    | succ n' => exact List.mem_cons_of_mem y (ih h)

def checkCol (ks : List (Nat × Nat)) (ai bi : Nat) : Option (Bool × Nat × Nat) :=
  if ai == 7 && bi == 7 then some (false, 0, 0)
  else match getElemOpt ks ai, getElemOpt ks bi with
    | some (ma, va), some (mb, vb) => some (ma != mb, va, vb)
    | _, _ => none

def checkLeaf (st : VState) (w : Nat) : Bool :=
  let a0 := w % 8; let w := w / 8
  let a1 := w % 8; let w := w / 8
  let a2 := w % 8; let w := w / 8
  let a3 := w % 8; let w := w / 8
  let b0 := w % 8; let w := w / 8
  let b1 := w % 8; let w := w / 8
  let b2 := w % 8; let w := w / 8
  let b3 := w % 8
  match checkCol st.k0 a0 b0, checkCol st.k1 a1 b1, checkCol st.k2 a2 b2, checkCol st.k3 a3 b3 with
  | some (d0, va0, vb0), some (d1, va1, vb1), some (d2, va2, vb2), some (d3, va3, vb3) =>
    (d0 || d1 || d2 || d3) && (va0 + va1 + va2 + va3 == vb0 + vb1 + vb2 + vb3)
  | _, _, _, _ => false

def verifyList (step : VState → List Nat → Option (List Nat)) (st : VState) (c : Nat) : List Nat → List Nat → Option (List Nat)
  | [], toks => some toks
  | b :: bs, toks =>
    match step (st.push c b) toks with
    | some rest => verifyList step st c bs rest
    | none => none

def verifyStep : Nat → VState → List Nat → Option (List Nat)
  | 0, _, _ => none
  | depth + 1, st, toks =>
    match toks with
    | [] => none
    | tok :: rest =>
      if tok < 4 then
        if st.getN tok == 1 then verifyStep depth (st.push tok (st.getR tok)) rest else none
      else if tok < 40 then
        let c := (tok - 4) / 9
        let r0 := (tok - 4) % 9
        if st.getN c ≥ 2 && bit r0 (st.getR c) then
          verifyList (verifyStep depth) st c (genCanonBlocks st c r0) rest
        else none
      else
        if checkLeaf st (tok - 40) then some rest else none

def initCol (mBot : Nat) (rm : List Nat) (c : Nat) : List (Nat × Nat) × Nat × Nat :=
  let k0 : List (Nat × Nat) := if bit c mBot then [(0, 0)] else []
  let n0 : Nat := if bit c mBot then 5 else 6
  let rec go (r : Nat) (ks : List (Nat × Nat)) (rem kn : Nat) : List Nat → List (Nat × Nat) × Nat × Nat
    | [] => (ks, rem, kn)
    | m :: ms =>
      let p2 := pow2 r
      if bit c m then go (r + 1) ((p2, maskToB5 p2) :: ks) rem (kn - 1) ms
      else go (r + 1) ks (rem + p2) kn ms
  go 0 k0 0 n0 rm

def initState (mBot : Nat) (rm : List Nat) : VState :=
  let (k0, r0, n0) := initCol mBot rm 0
  let (k1, r1, n1) := initCol mBot rm 1
  let (k2, r2, n2) := initCol mBot rm 2
  let (k3, r3, n3) := initCol mBot rm 3
  ⟨k0, k1, k2, k3, r0, r1, r2, r3, n0, n1, n2, n3⟩

def verifyProfile (p : Nat × List Nat) (toks : List Nat) : Bool :=
  match verifyStep 25 (initState p.1 p.2) toks with
  | some [] => true
  | _ => false

def verifyChunk : List (Nat × List Nat) → List (List Nat) → Bool
  | [], [] => true
  | p :: ps, t :: ts => verifyProfile p t && verifyChunk ps ts
  | _, _ => false

/-! #### Verifier Invariant `StateOk` and Soundness Proof -/

structure StateOk (W : Fin 9 → Word) (st : VState) : Prop where
  hfiber : ∀ c : Fin 4, ∀ p ∈ st.getK c.val, p.2 = maskToB5 p.1 ∧ ∃ a : Fin 6, fiberMask W c a = p.1
  hnodup : ∀ c : Fin 4, ((st.getK c.val).map Prod.fst).Nodup
  hcard : ∀ c : Fin 4, (st.getK c.val).length + st.getN c.val = 6
  hrem_lt : ∀ c : Fin 4, st.getR c.val < 512
  hrem_bit : ∀ c : Fin 4, ∀ r : Fin 9,
    bit r.val (st.getR c.val) = true ↔ ∀ p ∈ st.getK c.val, bit r.val p.1 = false
  hbig : ∀ c : Fin 4, ∀ a : Fin 6,
    fiberMask W c a ∉ (st.getK c.val).map Prod.fst → 2 ≤ pop9 (fiberMask W c a)

lemma checkCol_witness {W : Fin 9 → Word} {st : VState} (hst : StateOk W st)
    {c : Fin 4} {ai bi : Nat} {d : Bool} {va vb : Nat}
    (h : checkCol (st.getK c.val) ai bi = some (d, va, vb)) :
    ∃ xa xb : Fin 6,
      (d = true → xa ≠ xb) ∧
      (va + maskToB5 (fiberMask W c xb) = vb + maskToB5 (fiberMask W c xa)) := by
  simp only [checkCol] at h
  split_ifs at h with h7
  · cases h
    exact ⟨0, 0, fun hd => by simp at hd, by omega⟩
  · cases ha : getElemOpt (st.getK c.val) ai with
    | none => simp [ha] at h
    | some pa =>
      cases hb : getElemOpt (st.getK c.val) bi with
      | none => simp [ha, hb] at h
      | some pb =>
        simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hd, hva, hvb⟩
        have hpa := hst.hfiber c pa (getElemOpt_mem ha)
        have hpb := hst.hfiber c pb (getElemOpt_mem hb)
        rcases hpa.2 with ⟨xa, hxa⟩
        rcases hpb.2 with ⟨xb, hxb⟩
        refine ⟨xa, xb, ?_, ?_⟩
        · intro hdt heq
          rw [heq, hxb] at hxa
          rw [← hd, bne_iff_ne] at hdt
          exact hdt hxa.symm
        · rw [← hva, ← hvb, hpa.1, hpb.1, hxa, hxb]
          omega

lemma checkLeaf_contra {W : Fin 9 → Word} (hW : ResolvesW W) {st : VState} (hst : StateOk W st)
    {w : Nat} (h : checkLeaf st w = true) : False := by
  simp only [checkLeaf] at h
  cases hc0 : checkCol st.k0 (w % 8) (w / 8 / 8 / 8 / 8 % 8) with
  | none => simp [hc0] at h
  | some r0 =>
    rcases r0 with ⟨d0, va0, vb0⟩
    cases hc1 : checkCol st.k1 (w / 8 % 8) (w / 8 / 8 / 8 / 8 / 8 % 8) with
    | none => simp [hc0, hc1] at h
    | some r1 =>
      rcases r1 with ⟨d1, va1, vb1⟩
      cases hc2 : checkCol st.k2 (w / 8 / 8 % 8) (w / 8 / 8 / 8 / 8 / 8 / 8 % 8) with
      | none => simp [hc0, hc1, hc2] at h
      | some r2 =>
        rcases r2 with ⟨d2, va2, vb2⟩
        cases hc3 : checkCol st.k3 (w / 8 / 8 / 8 % 8) (w / 8 / 8 / 8 / 8 / 8 / 8 / 8 % 8) with
        | none => simp [hc0, hc1, hc2, hc3] at h
        | some r3 =>
          rcases r3 with ⟨d3, va3, vb3⟩
          simp only [hc0, hc1, hc2, hc3, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with ⟨hdiff, hsum⟩
          rcases checkCol_witness hst (c := 0) hc0 with ⟨xa0, xb0, hd0, hs0⟩
          rcases checkCol_witness hst (c := 1) hc1 with ⟨xa1, xb1, hd1, hs1⟩
          rcases checkCol_witness hst (c := 2) hc2 with ⟨xa2, xb2, hd2, hs2⟩
          rcases checkCol_witness hst (c := 3) hc3 with ⟨xa3, xb3, hd3, hs3⟩
          let x : Word := mkWord xa0 xa1 xa2 xa3
          let y : Word := mkWord xb0 xb1 xb2 xb3
          have hxy : x ≠ y := by
            intro heq
            rcases hdiff with ((h0 | h1) | h2) | h3
            · exact hd0 h0 (congrFun heq 0)
            · exact hd1 h1 (congrFun heq 1)
            · exact hd2 h2 (congrFun heq 2)
            · exact hd3 h3 (congrFun heq 3)
          apply base5_collision hW hxy
          simp only [Fin.sum_univ_four, x, y, mkWord]
          omega

lemma stateOk_push {W : Fin 9 → Word} {st : VState} (hst : StateOk W st)
    {c : Fin 4} {a : Fin 6}
    (hnot : fiberMask W c a ∉ (st.getK c.val).map Prod.fst)
    (hpos : 1 ≤ st.getN c.val) :
    StateOk W (st.push c.val (fiberMask W c a)) := by
  let b := fiberMask W c a
  have hb_lt : b < 512 := fiberMask_lt W c a
  have hb_sub : ∀ r : Fin 9, bit r.val b = true → bit r.val (st.getR c.val) = true := by
    intro r hr
    rw [hst.hrem_bit c r]
    intro p hp
    rcases (hst.hfiber c p hp).2 with ⟨a', ha'⟩
    by_contra htrue
    have htr : bit r.val p.1 = true := by cases h : bit r.val p.1 <;> simp_all
    rw [← ha'] at htr
    have haeq : a' = a := fiberMask_disjoint W c htr hr
    subst haeq
    exact hnot (ha' ▸ List.mem_map_of_mem hp)
  rcases bit_sub (hst.hrem_lt c) hb_lt hb_sub with ⟨_, hsub_lt, hsub_bit, _⟩
  have hgetK : ∀ c' : Fin 4, (st.push c.val b).getK c'.val =
      if c' = c then (b, maskToB5 b) :: st.getK c.val else st.getK c'.val := by
    intro c'; fin_cases c <;> fin_cases c' <;> rfl
  have hgetR : ∀ c' : Fin 4, (st.push c.val b).getR c'.val =
      if c' = c then st.getR c.val - b else st.getR c'.val := by
    intro c'; fin_cases c <;> fin_cases c' <;> rfl
  have hgetN : ∀ c' : Fin 4, (st.push c.val b).getN c'.val =
      if c' = c then st.getN c.val - 1 else st.getN c'.val := by
    intro c'; fin_cases c <;> fin_cases c' <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' p hp
    rw [hgetK c'] at hp
    split_ifs at hp with heq
    · subst heq
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hold
      · exact ⟨rfl, a, rfl⟩
      · exact hst.hfiber c' p hold
    · exact hst.hfiber c' p hp
  · intro c'
    rw [hgetK c']
    split_ifs with heq
    · subst heq
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨hnot, hst.hnodup c'⟩
    · exact hst.hnodup c'
  · intro c'
    rw [hgetK c', hgetN c']
    split_ifs with heq
    · subst heq; have := hst.hcard c'; simp; omega
    · exact hst.hcard c'
  · intro c'
    rw [hgetR c']
    split_ifs with heq
    · subst heq; exact hsub_lt
    · exact hst.hrem_lt c'
  · intro c' r
    rw [hgetR c', hgetK c']
    split_ifs with heq
    · subst heq
      rw [hsub_bit r, Bool.and_eq_true, Bool.not_eq_true', hst.hrem_bit c' r]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto
    · exact hst.hrem_bit c' r
  · intro c' a' ha'
    rw [hgetK c'] at ha'
    split_ifs at ha' with heq
    · subst heq
      apply hst.hbig c' a'
      intro hm; exact ha' (by simp [hm])
    · exact hst.hbig c' a' ha'

lemma remaining_fibers_card {W : Fin 9 → Word} (hW : ResolvesW W) {st : VState} (hst : StateOk W st)
    (c : Fin 4) :
    let U := Finset.univ.filter fun a : Fin 6 => fiberMask W c a ∉ (st.getK c.val).map Prod.fst
    U.card = st.getN c.val ∧
    (∑ a ∈ U, pop9 (fiberMask W c a)) = pop9 (st.getR c.val) := by
  intro U
  let K := Finset.univ.filter fun a : Fin 6 => fiberMask W c a ∈ (st.getK c.val).map Prod.fst
  have hKU : K.card + U.card = 6 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
      (p := fun a : Fin 6 => fiberMask W c a ∈ (st.getK c.val).map Prod.fst)
    simpa [K, U] using h1
  have hKcard : K.card = (st.getK c.val).length := by
    have hbij : K.card = ((st.getK c.val).map Prod.fst).toFinset.card := by
      apply Finset.card_bij (fun a _ => fiberMask W c a)
      · intro a ha; simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact List.mem_toFinset.mpr ha
      · intro a1 _ a2 _ heq; exact fiberMask_injective hW c heq
      · intro m hm
        rw [List.mem_toFinset, List.mem_map] at hm
        rcases hm with ⟨p, hp, rfl⟩
        rcases (hst.hfiber c p hp).2 with ⟨a, ha⟩
        refine ⟨a, ?_, ha⟩
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, ha]
        exact List.mem_map_of_mem hp
    rw [hbij, List.toFinset_card_of_nodup (hst.hnodup c), List.length_map]
  have hcardU : U.card = st.getN c.val := by have := hst.hcard c; omega
  refine ⟨hcardU, ?_⟩
  -- Sum of pop9 over U equals pop9 (st.getR c.val)
  have h1 : ∀ a : Fin 6, pop9 (fiberMask W c a) = ∑ r : Fin 9, if W r c = a then 1 else 0 := by
    intro a; simp only [fiberMask, pop9_maskOf, decide_eq_true_eq]
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [mask_eq_maskOf (hst.hrem_lt c), pop9_maskOf]
  apply Finset.sum_congr rfl
  intro r _
  have hWr_mem : W r c ∈ U ↔ bit r.val (st.getR c.val) = true := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hst.hrem_bit c r, List.mem_map]
    constructor
    · intro hnot p hp
      by_contra htr
      have hbt : bit r.val p.1 = true := by cases h : bit r.val p.1 <;> simp_all
      rcases (hst.hfiber c p hp).2 with ⟨a, ha⟩
      rw [← ha, bit_fiberMask, decide_eq_true_eq] at hbt
      subst hbt
      exact hnot ⟨p, hp, ha.symm⟩
    · rintro hall ⟨p, hp, hpeq⟩
      have hbf := hall p hp
      rw [hpeq, bit_fiberMask] at hbf
      simp at hbf
  by_cases hr : bit r.val (st.getR c.val) = true
  · simp only [hr, ↓reduceIte]
    have hmem : W r c ∈ U := hWr_mem.mpr hr
    simp [Finset.sum_ite_eq', hmem]
  · simp only [hr, ↓reduceIte]
    have hmem : W r c ∉ U := fun h => hr (hWr_mem.mp h)
    simp [Finset.sum_ite_eq', hmem]

lemma forced_ok {W : Fin 9 → Word} (hW : ResolvesW W) {st : VState} (hst : StateOk W st)
    (c : Fin 4) (hn : st.getN c.val = 1) :
    StateOk W (st.push c.val (st.getR c.val)) := by
  let U := Finset.univ.filter fun a : Fin 6 => fiberMask W c a ∉ (st.getK c.val).map Prod.fst
  rcases remaining_fibers_card hW hst c with ⟨hcard, _⟩
  rw [hn] at hcard
  rcases Finset.card_eq_one.mp hcard with ⟨a0, hU⟩
  have ha0_not : fiberMask W c a0 ∉ (st.getK c.val).map Prod.fst := by
    have hmem : a0 ∈ Finset.univ.filter (fun a : Fin 6 => fiberMask W c a ∉ (st.getK c.val).map Prod.fst) := by
      rw [hU]; exact Finset.mem_singleton_self a0
    simpa using hmem
  have hEq : st.getR c.val = fiberMask W c a0 := by
    apply mask_ext (hst.hrem_lt c) (fiberMask_lt W c a0)
    intro r
    rw [bit_fiberMask]
    by_cases hr : W r c = a0
    · simp only [hr, decide_true]
      rw [hst.hrem_bit c r]
      intro p hp
      apply bool_eq_false_of_ne_true
      intro hbt
      rcases (hst.hfiber c p hp).2 with ⟨a, ha⟩
      rw [← ha, bit_fiberMask, decide_eq_true_eq] at hbt
      rw [hr] at hbt; subst hbt
      exact ha0_not (ha ▸ List.mem_map_of_mem hp)
    · simp only [hr, decide_false]
      apply bool_eq_false_of_ne_true
      intro hbt
      have hmemU : W r c ∈ Finset.univ.filter (fun a : Fin 6 => fiberMask W c a ∉ (st.getK c.val).map Prod.fst) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
        rintro ⟨p, hp, hpeq⟩
        have := (hst.hrem_bit c r).mp hbt p hp
        rw [hpeq, bit_fiberMask] at this
        simp at this
      rw [hU, Finset.mem_singleton] at hmemU
      exact hr hmemU
  rw [hEq]
  exact stateOk_push hst ha0_not (by omega)

/-! #### Row-Symmetry Breaking (`Equiv.swap`) and `genCanonBlocks` Completeness -/

lemma colSig_lt_16 {ks : List (Nat × Nat)} (hlen : ks.length ≤ 6) (r : Nat) : colSig ks r < 16 := by
  induction ks with
  | nil => simp [colSig]
  | cons p rest ih =>
    rcases p with ⟨m, v⟩
    simp only [colSig]
    split_ifs
    · omega
    · simp at hlen; omega
    · exact ih (by simp at hlen; omega)

lemma rowSig_eq_imp_colSig_eq {st : VState} (hst : StateOk W st) {u v : Nat}
    (h : rowSig st u = rowSig st v) (c : Fin 4) :
    colSig (st.getK c.val) u = colSig (st.getK c.val) v := by
  have h0 : colSig st.k0 u < 16 := colSig_lt_16 (by have := hst.hcard 0; simp [VState.getK] at this; omega) u
  have h1 : colSig st.k1 u < 16 := colSig_lt_16 (by have := hst.hcard 1; simp [VState.getK] at this; omega) u
  have h2 : colSig st.k2 u < 16 := colSig_lt_16 (by have := hst.hcard 2; simp [VState.getK] at this; omega) u
  have h3 : colSig st.k3 u < 16 := colSig_lt_16 (by have := hst.hcard 3; simp [VState.getK] at this; omega) u
  have g0 : colSig st.k0 v < 16 := colSig_lt_16 (by have := hst.hcard 0; simp [VState.getK] at this; omega) v
  have g1 : colSig st.k1 v < 16 := colSig_lt_16 (by have := hst.hcard 1; simp [VState.getK] at this; omega) v
  have g2 : colSig st.k2 v < 16 := colSig_lt_16 (by have := hst.hcard 2; simp [VState.getK] at this; omega) v
  have g3 : colSig st.k3 v < 16 := colSig_lt_16 (by have := hst.hcard 3; simp [VState.getK] at this; omega) v
  simp only [rowSig] at h
  fin_cases c <;> simp only [VState.getK] <;> omega

lemma colSig_spec (ks : List (Nat × Nat)) (r : Fin 9) :
    (colSig ks r.val = 0 → ∃ v, (pow2 r.val, v) ∈ ks) ∧
    (colSig ks r.val = 1 → ∀ p ∈ ks, bit r.val p.1 = false) ∧
    (∀ d, colSig ks r.val = d + 2 →
      ∃ h : ks.length - 1 - d < ks.length,
        d < ks.length ∧ bit r.val (ks[ks.length - 1 - d]'h).1 = true) := by
  induction ks with
  | nil =>
    refine ⟨by simp [colSig], by simp, fun d h => by simp [colSig] at h⟩
  | cons p rest ih =>
    rcases p with ⟨m, v⟩
    simp only [colSig]
    by_cases hb : bit r.val m = true
    · simp only [hb, ↓reduceIte]
      by_cases hm : (m == pow2 r.val) = true
      · simp only [hm, ↓reduceIte]
        have hmeq : m = pow2 r.val := beq_iff_eq.mp hm
        subst hmeq
        refine ⟨fun _ => ⟨v, List.mem_cons_self ..⟩, fun h => by omega, fun d h => by omega⟩
      · have hmf : (m == pow2 r.val) = false := bool_eq_false_of_ne_true hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => by omega, fun h => by omega, fun d h => ?_⟩
        have hd : d = rest.length := by omega
        subst hd
        have hidx : ((m, v) :: rest).length - 1 - rest.length = 0 := by simp only [List.length_cons]; omega
        refine ⟨by simp, by simp, ?_⟩
        simpa [hidx] using hb
    · have hbf : bit r.val m = false := bool_eq_false_of_ne_true hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => ?_, fun h q hq => ?_, fun d h => ?_⟩
      · rcases ih.1 h with ⟨v', hv'⟩; exact ⟨v', List.mem_cons_of_mem _ hv'⟩
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hbf
        · exact ih.2.1 h q hq'
      · rcases ih.2.2 d h with ⟨h1, h2, h3⟩
        have hidx : ((m, v) :: rest).length - 1 - d = (rest.length - 1 - d) + 1 := by
          simp only [List.length_cons]; omega
        refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, ?_⟩
        simp only [hidx, List.getElem_cons_succ]
        exact h3

lemma swap_preserves_stateOk {W : Fin 9 → Word} (hW : ResolvesW W) {st : VState} (hst : StateOk W st)
    {u v : Fin 9} (hsig : rowSig st u.val = rowSig st v.val) :
    ResolvesW (W ∘ Equiv.swap u v) ∧ StateOk (W ∘ Equiv.swap u v) st := by
  let σ := Equiv.swap u v
  refine ⟨resolvesW_permRows hW σ, ?_⟩
  have hcol_perm : ∀ c : Fin 4, ∀ p ∈ st.getK c.val,
      ∃ q ∈ st.getK c.val, permMask9 σ p.1 = q.1 := by
    intro c
    have hcsig := rowSig_eq_imp_colSig_eq hst hsig c
    have hdisj : ∀ p1 ∈ st.getK c.val, ∀ p2 ∈ st.getK c.val, ∀ r : Fin 9,
        bit r.val p1.1 = true → bit r.val p2.1 = true → p1.1 = p2.1 := by
      intro p1 hp1 p2 hp2 r hr1 hr2
      rcases (hst.hfiber c p1 hp1).2 with ⟨a1, ha1⟩
      rcases (hst.hfiber c p2 hp2).2 with ⟨a2, ha2⟩
      rw [← ha1] at hr1; rw [← ha2] at hr2
      have := fiberMask_disjoint W c hr1 hr2
      rw [← ha1, ← ha2, this]
    have hlt512 : ∀ p ∈ st.getK c.val, p.1 < 512 := by
      intro p hp; rcases (hst.hfiber c p hp).2 with ⟨a, ha⟩; exact ha ▸ fiberMask_lt W c a
    have hfix_if : ∀ p ∈ st.getK c.val,
        bit u.val p.1 = bit v.val p.1 → permMask9 σ p.1 = p.1 := by
      intro p hp huv
      apply mask_ext (permMask9_lt _ _) (hlt512 p hp)
      intro r
      rw [bit_permMask9]
      by_cases hru : r = u
      · subst hru; simp [σ, huv]
      · by_cases hrv : r = v
        · subst hrv; simp [σ, huv]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hru hrv]
    have hspec_u := colSig_spec (st.getK c.val) u
    have hspec_v := colSig_spec (st.getK c.val) v
    match hval : colSig (st.getK c.val) u.val with
    | 0 =>
      rcases hspec_u.1 hval with ⟨vu, hpu⟩
      rcases hspec_v.1 (hcsig.symm.trans hval) with ⟨vv, hpv⟩
      intro p hp
      by_cases h1 : p.1 = pow2 u.val
      · refine ⟨(pow2 v.val, vv), hpv, ?_⟩
        apply mask_ext (permMask9_lt _ _) (pow2_lt_512 v)
        intro r
        rw [bit_permMask9, h1, bit_pow2, bit_pow2]
        have : σ r = u ↔ r = v := by simp [σ, Equiv.swap_apply_eq_iff]
        simp [this]
      · by_cases h2 : p.1 = pow2 v.val
        · refine ⟨(pow2 u.val, vu), hpu, ?_⟩
          apply mask_ext (permMask9_lt _ _) (pow2_lt_512 u)
          intro r
          rw [bit_permMask9, h2, bit_pow2, bit_pow2]
          have : σ r = v ↔ r = u := by simp [σ, Equiv.swap_apply_eq_iff]
          simp [this]
        · refine ⟨p, hp, hfix_if p hp ?_⟩
          have hu_f : bit u.val p.1 = false :=
            bool_eq_false_of_ne_true fun hbt =>
              h1 (hdisj p hp (pow2 u.val, vu) hpu u hbt (by rw [bit_pow2]; simp))
          have hv_f : bit v.val p.1 = false :=
            bool_eq_false_of_ne_true fun hbt =>
              h2 (hdisj p hp (pow2 v.val, vv) hpv v hbt (by rw [bit_pow2]; simp))
          rw [hu_f, hv_f]
    | 1 =>
      have hu_f := hspec_u.2.1 hval
      have hv_f := hspec_v.2.1 (hcsig.symm.trans hval)
      intro p hp
      exact ⟨p, hp, hfix_if p hp (by rw [hu_f p hp, hv_f p hp])⟩
    | d + 2 =>
      rcases hspec_u.2.2 d hval with ⟨hu1, _, hu3⟩
      rcases hspec_v.2.2 d (hcsig.symm.trans hval) with ⟨hv1, _, hv3⟩
      let p0 := (st.getK c.val)[(st.getK c.val).length - 1 - d]'hu1
      have hp0_mem : p0 ∈ st.getK c.val := List.getElem_mem hu1
      intro p hp
      refine ⟨p, hp, hfix_if p hp ?_⟩
      by_cases hpeq : p.1 = p0.1
      · rw [hpeq, hu3, hv3]
      · have hu_f : bit u.val p.1 = false :=
          bool_eq_false_of_ne_true fun hbt => hpeq (hdisj p hp p0 hp0_mem u hbt hu3)
        have hv_f : bit v.val p.1 = false :=
          bool_eq_false_of_ne_true fun hbt => hpeq (hdisj p hp p0 hp0_mem v hbt hv3)
        rw [hu_f, hv_f]
  have hperm_invol : ∀ m < 512, permMask9 σ (permMask9 σ m) = m := by
    intro m hm
    apply mask_ext (permMask9_lt _ _) hm
    intro r
    rw [bit_permMask9, bit_permMask9]
    have hsw : σ (σ r) = r := Equiv.swap_apply_self u v r
    rw [hsw]
  refine ⟨?_, hst.hnodup, hst.hcard, hst.hrem_lt, hst.hrem_bit, ?_⟩
  · intro c p hp
    refine ⟨(hst.hfiber c p hp).1, ?_⟩
    rcases hcol_perm c p hp with ⟨q, hq, hpq⟩
    rcases (hst.hfiber c q hq).2 with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [fiberMask_permRows, ha, ← hpq]
    have hplt : p.1 < 512 := by rcases (hst.hfiber c p hp).2 with ⟨a', ha'⟩; exact ha' ▸ fiberMask_lt W c a'
    exact hperm_invol p.1 hplt
  · intro c a ha_not
    rw [fiberMask_permRows, pop9_permMask9 σ (fiberMask_lt W c a)]
    apply hst.hbig c a
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨p, hp, hpeq⟩
    rcases hcol_perm c p hp with ⟨q, hq, hpq⟩
    apply ha_not
    rw [fiberMask_permRows, ← hpeq, hpq]
    exact List.mem_map_of_mem hq

def blockWeight (b : Nat) : Nat :=
  ∑ r : Fin 9, if bit r.val b then r.val else 0

def isCanonBlock (st : VState) (rem r0 b : Nat) : Prop :=
  ∀ u v : Fin 9, u.val < v.val → u.val ≠ r0 → v.val ≠ r0 →
    bit u.val rem = true → bit v.val rem = true →
    rowSig st u.val = rowSig st v.val → bit v.val b = true → bit u.val b = true

lemma genBlocksAux_mem {st : VState} {rem r0 maxExtra target : Nat}
    (ht_lt : target < 512) (hr0_lt : r0 < 9)
    (ht_r0 : bit r0 target = true)
    (ht_sub : ∀ r : Fin 9, bit r.val target = true → bit r.val rem = true)
    (ht_pop_lo : 2 ≤ pop9 target)
    (ht_pop_hi : pop9 target ≤ maxExtra + 1)
    (hcanon : isCanonBlock st rem r0 target) :
    target ∈ genBlocksAux (mkSigs9 st) rem r0 maxExtra 9 (pow2 r0) 0 := by
  let sigs := mkSigs9 st
  have haux : ∀ k ≤ 9, ∀ (b cnt : Nat),
      b < 512 →
      (∀ r : Fin 9, bit r.val b = (bit r.val target && (decide (r.val < 9 - k) || decide (r.val = r0)))) →
      cnt + 1 = pop9 b →
      target ∈ genBlocksAux sigs rem r0 maxExtra k b cnt := by
    intro k
    induction k with
    | zero =>
      intro _ b cnt hb hbit hcnt
      have hbt : b = target := by
        apply mask_ext hb ht_lt
        intro r
        rw [hbit r]
        have : r.val < 9 - 0 := r.isLt
        simp [this]
      subst hbt
      simp only [genBlocksAux]
      have : cnt ≥ 1 := by omega
      simp [this]
    | succ k ih =>
      intro hk b cnt hb hbit hcnt
      let r : Fin 9 := ⟨8 - k, by omega⟩
      have hr_eq : 8 - k = r.val := rfl
      have h9k : 9 - (k + 1) = r.val := by omega
      have h9k' : 9 - k = r.val + 1 := by omega
      simp only [genBlocksAux]
      split_ifs with hskip hcan
      · apply ih (by omega) b cnt hb _ hcnt
        intro s
        rw [hbit s]
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hskip
        by_cases hsr : s.val = r.val
        · rcases hskip with hr0eq | hremf
          · have hsr0 : s.val = r0 := hsr.trans (hr_eq.symm.trans hr0eq)
            simp [hsr0, hsr, h9k, h9k']
          · have htf : bit s.val target = false := by
              by_contra htr
              have hbt : bit s.val target = true := by cases h : bit s.val target <;> simp_all
              have := ht_sub s hbt
              rw [hsr, ← hr_eq, hremf] at this
              exact Bool.noConfusion this
            simp [htf]
        · have : (s.val < 9 - k) ↔ (s.val < 9 - (k + 1)) := by omega
          simp [this]
      · -- Both branches included! Pick whichever matches `bit r.val target`
        by_cases htr : bit r.val target = true
        · apply List.mem_append_left
          have hbr_f : bit r.val b = false := by
            rw [hbit r]
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hskip
            push_neg at hskip
            have hne : r.val ≠ r0 := by omega
            simp [h9k, hne]
          rcases bit_add_disjoint hb hbr_f with ⟨hadd_lt, hadd_bit, hadd_pop⟩
          apply ih (by omega) (b + pow2 r.val) (cnt + 1) hadd_lt _ (by omega)
          intro s
          rw [hadd_bit s, hbit s]
          by_cases hsr : s = r
          · subst hsr; simp [htr, h9k']
          · have hne : s.val ≠ r.val := fun h => hsr (Fin.ext h)
            have : (s.val < 9 - k) ↔ (s.val < 9 - (k + 1)) := by omega
            simp [hsr, this]
        · apply List.mem_append_right
          have htrf : bit r.val target = false := by cases h : bit r.val target <;> simp_all
          apply ih (by omega) b cnt hb _ hcnt
          intro s
          rw [hbit s]
          by_cases hsr : s = r
          · subst hsr; simp [htrf]
          · have hne : s.val ≠ r.val := fun h => hsr (Fin.ext h)
            have : (s.val < 9 - k) ↔ (s.val < 9 - (k + 1)) := by omega
            simp [hsr, this]
      · -- `canAdd` was false; prove `bit r.val target = false`!
        have htrf : bit r.val target = false := by
          by_contra htr
          have htrt : bit r.val target = true := by cases h : bit r.val target <;> simp_all
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hskip
          push_neg at hskip
          have hne_r0 : r.val ≠ r0 := by omega
          have hrem_r : bit r.val rem = true := ht_sub r htrt
          have hbr_f : bit r.val b = false := by rw [hbit r]; simp [h9k, hne_r0]
          have hsub_bt : ∀ s : Fin 9, bit s.val b = true → bit s.val target = true := by
            intro s hs; rw [hbit s, Bool.and_eq_true] at hs; exact hs.1
          have hsub_add : ∀ s : Fin 9, bit s.val (b + pow2 r.val) = true → bit s.val target = true := by
            intro s hs
            rcases bit_add_disjoint hb hbr_f with ⟨_, hadd_bit, _⟩
            rw [hadd_bit s, Bool.or_eq_true, decide_eq_true_eq] at hs
            rcases hs with h1 | rfl
            · exact hsub_bt s h1
            · exact htrt
          rcases bit_add_disjoint hb hbr_f with ⟨hadd_lt, _, hadd_pop⟩
          rcases bit_sub ht_lt hadd_lt hsub_add with ⟨_, _, _, hpop_add⟩
          have hcnt_lt : cnt < maxExtra := by omega
          have hall : allSmallerIn sigs rem r0 b r.val r.val = true := by
            rw [allSmallerIn_true_iff]
            intro u hu hu_r0 hu_rem hu_sig
            have hu_lt9 : u < 9 := by omega
            have hsig_eq : rowSig st u = rowSig st r.val := by
              have h1 := mkSigs9_get st ⟨u, hu_lt9⟩
              have h2 := mkSigs9_get st r
              simpa [sigs, h1, h2] using hu_sig
            have hut : bit u target = true := hcanon ⟨u, hu_lt9⟩ r hu hu_r0 hne_r0 hu_rem hrem_r hsig_eq htrt
            rw [hbit ⟨u, hu_lt9⟩]
            simp [hut, h9k, hu]
          have : (decide (cnt < maxExtra) && allSmallerIn sigs rem r0 b (8 - k) (8 - k)) = true := by
            simp [hcnt_lt, hr_eq, hall]
          exact hcan this
        apply ih (by omega) b cnt hb _ hcnt
        intro s
        rw [hbit s]
        by_cases hsr : s = r
        · subst hsr; simp [htrf]
        · have hne : s.val ≠ r.val := fun h => hsr (Fin.ext h)
          have : (s.val < 9 - k) ↔ (s.val < 9 - (k + 1)) := by omega
          simp [hsr, this]
  apply haux 9 (le_refl 9) (pow2 r0) 0 (pow2_lt_512 ⟨r0, hr0_lt⟩)
  · intro r
    rw [bit_pow2 r ⟨r0, hr0_lt⟩]
    by_cases h : r.val = r0
    · have hr : r = ⟨r0, hr0_lt⟩ := Fin.ext h
      subst hr; simp [ht_r0]
    · have hr : r ≠ ⟨r0, hr0_lt⟩ := fun heq => h (congrArg Fin.val heq)
      simp [h, hr]
  · rw [pop9_pow2 ⟨r0, hr0_lt⟩]

lemma exists_canon_branch {W : Fin 9 → Word} (hW : ResolvesW W) {st : VState} (hst : StateOk W st)
    (c : Fin 4) (r0 : Fin 9) (hn : 2 ≤ st.getN c.val) (hr0 : bit r0.val (st.getR c.val) = true) :
    ∃ W' : Fin 9 → Word, ∃ b ∈ genCanonBlocks st c.val r0.val,
      ResolvesW W' ∧ StateOk W' (st.push c.val b) := by
  -- Strong induction on blockWeight (fiberMask W c (W r0 c))
  have hind : ∀ N : Nat, ∀ W : Fin 9 → Word,
      ResolvesW W → StateOk W st →
      blockWeight (fiberMask W c (W r0 c)) ≤ N →
      ∃ W' : Fin 9 → Word, ∃ b ∈ genCanonBlocks st c.val r0.val,
        ResolvesW W' ∧ StateOk W' (st.push c.val b) := by
    intro N
    induction N with
    | zero =>
      intro W hW hst hwt
      -- If weight = 0, then all bits > 0 are false, so pop9 <= 1, impossible since fiber >= 2!
      have ha_not : fiberMask W c (W r0 c) ∉ (st.getK c.val).map Prod.fst := by
        rw [List.mem_map]
        rintro ⟨p, hp, hpeq⟩
        have hf := (hst.hrem_bit c r0).mp hr0 p hp
        rw [hpeq, bit_fiberMask] at hf
        simp at hf
      have hpop2 := hst.hbig c (W r0 c) ha_not
      have hle1 : pop9 (fiberMask W c (W r0 c)) ≤ 1 := by
        have hzero : ∀ r : Fin 9, r.val ≥ 1 → bit r.val (fiberMask W c (W r0 c)) = false := by
          intro r hr
          by_contra htr
          have hbt : bit r.val (fiberMask W c (W r0 c)) = true := by cases h : bit r.val _ <;> simp_all
          have hle : r.val ≤ blockWeight (fiberMask W c (W r0 c)) := by
            have := Finset.single_le_sum (f := fun s : Fin 9 => if bit s.val (fiberMask W c (W r0 c)) then s.val else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            simpa [blockWeight, hbt] using this
          omega
        rw [mask_eq_maskOf (fiberMask_lt W c (W r0 c)), pop9_maskOf, sum_fin9]
        have h1 := hzero ⟨1, by decide⟩ (by decide); have h2 := hzero ⟨2, by decide⟩ (by decide)
        have h3 := hzero ⟨3, by decide⟩ (by decide); have h4 := hzero ⟨4, by decide⟩ (by decide)
        have h5 := hzero ⟨5, by decide⟩ (by decide); have h6 := hzero ⟨6, by decide⟩ (by decide)
        have h7 := hzero ⟨7, by decide⟩ (by decide); have h8 := hzero ⟨8, by decide⟩ (by decide)
        simp only [h1, h2, h3, h4, h5, h6, h7, h8]
        cases bit 0 (fiberMask W c (W r0 c)) <;> simp
      omega
    | succ N ih =>
      intro W hW hst hwt
      let a0 := W r0 c
      let b0 := fiberMask W c a0
      have ha0_not : b0 ∉ (st.getK c.val).map Prod.fst := by
        rw [List.mem_map]
        rintro ⟨p, hp, hpeq⟩
        have hf := (hst.hrem_bit c r0).mp hr0 p hp
        rw [hpeq] at hf
        dsimp only [b0, a0] at hf
        rw [bit_fiberMask] at hf
        simp at hf
      by_cases hcan : isCanonBlock st (st.getR c.val) r0.val b0
      · -- Canonical! Push b0 directly!
        have hb0_sub : ∀ r : Fin 9, bit r.val b0 = true → bit r.val (st.getR c.val) = true := by
          intro r hr
          rw [hst.hrem_bit c r]
          intro p hp
          rcases (hst.hfiber c p hp).2 with ⟨a', ha'⟩
          by_contra htr
          have hbt : bit r.val p.1 = true := by cases h : bit r.val p.1 <;> simp_all
          rw [← ha'] at hbt
          have := fiberMask_disjoint W c hbt hr
          subst this
          exact ha0_not (List.mem_map.mpr ⟨p, hp, ha'.symm⟩)
        have hpop_lo : 2 ≤ pop9 b0 := hst.hbig c a0 ha0_not
        have hpop_hi : pop9 b0 ≤ pop9 (st.getR c.val) - 1 - 2 * (st.getN c.val - 1) + 1 := by
          let U := Finset.univ.filter fun a : Fin 6 => fiberMask W c a ∉ (st.getK c.val).map Prod.fst
          rcases remaining_fibers_card hW hst c with ⟨hcardU, hsumU⟩
          have ha0_mem : a0 ∈ U := by
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ha0_not
          have hsplit := Finset.add_sum_erase U (fun a => pop9 (fiberMask W c a)) ha0_mem
          rw [hsumU] at hsplit
          have hrest_ge : 2 * (U.erase a0).card ≤ ∑ a ∈ U.erase a0, pop9 (fiberMask W c a) := by
            have := Finset.sum_le_sum (s := U.erase a0) (f := fun _ => 2) (g := fun a => pop9 (fiberMask W c a))
              (fun a ha => hst.hbig c a (by have := Finset.mem_of_mem_erase ha; simpa [U] using this))
            simpa [mul_comm] using this
          have hcard_er : (U.erase a0).card = st.getN c.val - 1 := by
            rw [Finset.card_erase_of_mem ha0_mem, hcardU]
          rw [hcard_er] at hrest_ge
          change pop9 b0 + ∑ a ∈ U.erase a0, pop9 (fiberMask W c a) = pop9 (st.getR c.val) at hsplit
          omega
        have hmem : b0 ∈ genCanonBlocks st c.val r0.val :=
          genBlocksAux_mem (fiberMask_lt W c a0) r0.isLt (by rw [bit_fiberMask]; simp [a0])
            hb0_sub hpop_lo hpop_hi hcan
        exact ⟨W, b0, hmem, hW, stateOk_push hst ha0_not (by omega)⟩
      · -- Not canonical: pick violating (u, v) with u < v and swap!
        simp only [isCanonBlock, not_forall] at hcan
        rcases hcan with ⟨u, v, huv, hur0, hvr0, _, _, hsig, hvb, hub_not⟩
        have hub_f : bit u.val b0 = false := by cases h : bit u.val b0 <;> simp_all
        rcases swap_preserves_stateOk hW hst hsig with ⟨hW', hst'⟩
        let σ := Equiv.swap u v
        have hWr0 : (W ∘ σ) r0 c = a0 := by
          have hr0_ne_u : r0 ≠ u := fun h => hur0 (congrArg Fin.val h).symm
          have hr0_ne_v : r0 ≠ v := fun h => hvr0 (congrArg Fin.val h).symm
          simp [Function.comp_apply, σ, Equiv.swap_apply_of_ne_of_ne hr0_ne_u hr0_ne_v, a0]
        have hwt_lt : blockWeight (fiberMask (W ∘ σ) c ((W ∘ σ) r0 c)) < blockWeight b0 := by
          rw [hWr0, fiberMask_permRows]
          have hbit_sw : ∀ r : Fin 9, bit r.val (permMask9 σ b0) = bit (σ r).val b0 :=
            fun r => bit_permMask9 σ b0 r
          have hsum_eq : blockWeight (permMask9 σ b0) + v.val = blockWeight b0 + u.val := by
            simp only [blockWeight]
            simp_rw [hbit_sw]
            have h1 : ∀ r : Fin 9, ((if bit (σ r).val b0 = true then r.val else 0) +
                (if r = v then v.val else 0)) =
                ((if bit r.val b0 = true then r.val else 0) + (if r = u then u.val else 0)) := by
              intro r
              have huv_ne : u ≠ v := fun h => by subst h; omega
              by_cases hru : r = u
              · rw [hru]; simp [σ, huv_ne, hvb, hub_f]
              · by_cases hrv : r = v
                · rw [hrv]; simp [σ, huv_ne.symm, hvb, hub_f]
                · simp [σ, Equiv.swap_apply_of_ne_of_ne hru hrv, hru, hrv]
            have hsum : (∑ r : Fin 9, ((if bit (σ r).val b0 = true then r.val else 0) +
                (if r = v then v.val else 0))) =
                ∑ r : Fin 9, ((if bit r.val b0 = true then r.val else 0) + (if r = u then u.val else 0)) :=
              Finset.sum_congr rfl (fun r _ => h1 r)
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
            exact hsum
          change blockWeight (permMask9 σ b0) < blockWeight b0
          omega
        change blockWeight b0 ≤ N + 1 at hwt
        exact ih (W ∘ σ) hW' hst' (by omega)
  exact hind (blockWeight (fiberMask W c (W r0 c))) W hW hst (le_refl _)

lemma verifyList_sound {step : VState → List Nat → Option (List Nat)}
    (hstep : ∀ st toks rest, step st toks = some rest → ¬ (∃ W, ResolvesW W ∧ StateOk W st))
    {st : VState} {c : Nat} :
    ∀ {bs toks rest : List Nat},
      verifyList step st c bs toks = some rest →
      ∀ b ∈ bs, ¬ (∃ W, ResolvesW W ∧ StateOk W (st.push c b)) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ b hb; simp at hb
  | cons b0 bs ih =>
    intro toks rest h b hb
    simp only [verifyList] at h
    cases hs : step (st.push c b0) toks with
    | none => simp [hs] at h
    | some rest1 =>
      simp only [hs] at h
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact hstep _ _ _ hs
      · exact ih h b hb'

lemma verifyStep_sound (depth : Nat) :
    ∀ st toks rest, verifyStep depth st toks = some rest →
      ¬ (∃ W, ResolvesW W ∧ StateOk W st) := by
  induction depth with
  | zero => intro st toks rest h; simp [verifyStep] at h
  | succ d ih =>
    intro st toks rest h
    cases toks with
    | nil => simp [verifyStep] at h
    | cons tok tail =>
      simp only [verifyStep] at h
      by_cases h4 : tok < 4
      · simp only [h4, ↓reduceIte] at h
        by_cases hn1 : (st.getN tok == 1) = true
        · simp only [hn1, ↓reduceIte] at h
          rintro ⟨W, hW, hst⟩
          have hok := forced_ok hW hst ⟨tok, h4⟩ (beq_iff_eq.mp hn1)
          exact ih _ _ _ h ⟨W, hW, hok⟩
        · have hnf : (st.getN tok == 1) = false := bool_eq_false_of_ne_true hn1
          simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h4, ↓reduceIte] at h
        by_cases h40 : tok < 40
        · simp only [h40, ↓reduceIte] at h
          by_cases hcond : (decide (st.getN ((tok - 4) / 9) ≥ 2) && bit ((tok - 4) % 9) (st.getR ((tok - 4) / 9))) = true
          · simp only [hcond, ↓reduceIte] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hc_lt : (tok - 4) / 9 < 4 := by omega
            have hr_lt : (tok - 4) % 9 < 9 := Nat.mod_lt _ (by decide)
            rintro ⟨W, hW, hst⟩
            rcases exists_canon_branch hW hst ⟨(tok - 4) / 9, hc_lt⟩ ⟨(tok - 4) % 9, hr_lt⟩
              hcond.1 hcond.2 with ⟨W', b, hb_mem, hW', hst'⟩
            exact verifyList_sound ih h b hb_mem ⟨W', hW', hst'⟩
          · have hcf : (decide (st.getN ((tok - 4) / 9) ≥ 2) && bit ((tok - 4) % 9) (st.getR ((tok - 4) / 9))) = false :=
              bool_eq_false_of_ne_true hcond
            simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h40, ↓reduceIte] at h
          by_cases hleaf : checkLeaf st (tok - 40) = true
          · rintro ⟨W, hW, hst⟩
            exact checkLeaf_contra hW hst hleaf
          · have hlf : checkLeaf st (tok - 40) = false := bool_eq_false_of_ne_true hleaf
            simp only [hlf, Bool.false_eq_true, ↓reduceIte] at h; cases h

lemma initCol_spec {W : Fin 9 → Word} (hW : ResolvesW W) (c : Fin 4) :
    let (ks, rem, kn) := initCol (mBot W) (List.ofFn (rowMask W)) c.val
    (∀ p ∈ ks, p.2 = maskToB5 p.1 ∧ ∃ a : Fin 6, fiberMask W c a = p.1) ∧
    (ks.map Prod.fst).Nodup ∧
    ks.length + kn = 6 ∧
    rem < 512 ∧
    (∀ r : Fin 9, bit r.val rem = true ↔ ∀ p ∈ ks, bit r.val p.1 = false) ∧
    (∀ a : Fin 6, fiberMask W c a ∉ ks.map Prod.fst → 2 ≤ pop9 (fiberMask W c a)) := by
  -- Prove invariant of initCol.go for prefix length idx = 0..9
  have hgo : ∀ (idx : Nat) (hidx : idx ≤ 9) (ks : List (Nat × Nat)) (rem kn : Nat),
      (∀ p ∈ ks, p.2 = maskToB5 p.1 ∧ (p.1 = 0 ∨ ∃ r : Fin 9, r.val < idx ∧ p.1 = pow2 r.val)) →
      (∀ p ∈ ks, ∃ a : Fin 6, fiberMask W c a = p.1) →
      (ks.map Prod.fst).Nodup →
      (0 ∈ ks.map Prod.fst ↔ hasEmpty W c = true) →
      (∀ r : Fin 9, r.val < idx → (pow2 r.val ∈ ks.map Prod.fst ↔ isSingleton W r c = true)) →
      ks.length + kn = 6 →
      (Finset.univ.filter fun r : Fin 9 => idx ≤ r.val ∧ isSingleton W r c = true).card ≤ kn →
      rem < 512 →
      (∀ r : Fin 9, bit r.val rem = true ↔ r.val < idx ∧ isSingleton W r c = false) →
      let (ks', rem', kn') := initCol.go c.val idx ks rem kn ((List.finRange 9).drop idx |>.map (rowMask W))
      (∀ p ∈ ks', p.2 = maskToB5 p.1 ∧ ∃ a : Fin 6, fiberMask W c a = p.1) ∧
      (ks'.map Prod.fst).Nodup ∧
      ks'.length + kn' = 6 ∧
      rem' < 512 ∧
      (∀ r : Fin 9, bit r.val rem' = true ↔ ∀ p ∈ ks', bit r.val p.1 = false) ∧
      (∀ a : Fin 6, fiberMask W c a ∉ ks'.map Prod.fst → 2 ≤ pop9 (fiberMask W c a)) := by
    intro idx
    -- Induct on 9 - idx
    suffices h : ∀ d, ∀ idx, idx + d = 9 → ∀ (ks : List (Nat × Nat)) (rem kn : Nat),
        (∀ p ∈ ks, p.2 = maskToB5 p.1 ∧ (p.1 = 0 ∨ ∃ r : Fin 9, r.val < idx ∧ p.1 = pow2 r.val)) →
        (∀ p ∈ ks, ∃ a : Fin 6, fiberMask W c a = p.1) →
        (ks.map Prod.fst).Nodup →
        (0 ∈ ks.map Prod.fst ↔ hasEmpty W c = true) →
        (∀ r : Fin 9, r.val < idx → (pow2 r.val ∈ ks.map Prod.fst ↔ isSingleton W r c = true)) →
        ks.length + kn = 6 →
        (Finset.univ.filter fun r : Fin 9 => idx ≤ r.val ∧ isSingleton W r c = true).card ≤ kn →
        rem < 512 →
        (∀ r : Fin 9, bit r.val rem = true ↔ r.val < idx ∧ isSingleton W r c = false) →
        let (ks', rem', kn') := initCol.go c.val idx ks rem kn ((List.finRange 9).drop idx |>.map (rowMask W))
        (∀ p ∈ ks', p.2 = maskToB5 p.1 ∧ ∃ a : Fin 6, fiberMask W c a = p.1) ∧
        (ks'.map Prod.fst).Nodup ∧
        ks'.length + kn' = 6 ∧
        rem' < 512 ∧
        (∀ r : Fin 9, bit r.val rem' = true ↔ ∀ p ∈ ks', bit r.val p.1 = false) ∧
        (∀ a : Fin 6, fiberMask W c a ∉ ks'.map Prod.fst → 2 ≤ pop9 (fiberMask W c a)) by
      intro hidx; exact h (9 - idx) idx (by omega)
    intro d
    induction d with
    | zero =>
      intro idx hidx ks rem kn hshape hfib hnd h0 hsing hcard _ hrem_lt hrem_bit
      have hidx9 : idx = 9 := by omega
      subst hidx9
      have hdrop : (List.finRange 9).drop 9 = [] := by decide
      simp only [hdrop, List.map_nil, initCol.go]
      refine ⟨fun p hp => ⟨(hshape p hp).1, hfib p hp⟩, hnd, hcard, hrem_lt, ?_, ?_⟩
      · intro r
        rw [hrem_bit r]
        constructor
        · rintro ⟨_, hns⟩ p hp
          rcases (hshape p hp).2 with h0p | ⟨r', _, hr'⟩
          · rw [h0p, bit_zero]
          · rw [hr', bit_pow2]
            by_cases hrr' : r = r'
            · subst hrr'
              have hmem : pow2 r.val ∈ ks.map Prod.fst := hr' ▸ List.mem_map_of_mem hp
              have hst := (hsing r r.isLt).mp hmem
              rw [hns] at hst; exact Bool.noConfusion hst
            · simp [hrr']
        · intro hall
          refine ⟨r.isLt, ?_⟩
          by_contra htr
          have hst : isSingleton W r c = true := by cases h : isSingleton W r c <;> simp_all
          have hmem := (hsing r r.isLt).mpr hst
          rw [List.mem_map] at hmem
          rcases hmem with ⟨p, hp, hpeq⟩
          have hf := hall p hp
          rw [hpeq, bit_pow2] at hf
          simp at hf
      · intro a ha
        by_contra hlt2
        have hlt := fiberMask_lt W c a
        have h01 : pop9 (fiberMask W c a) = 0 ∨ pop9 (fiberMask W c a) = 1 := by omega
        rcases h01 with hpop0 | hpop1
        · rw [pop9_eq_zero_iff hlt] at hpop0
          have he : hasEmpty W c = true := by rw [hasEmpty, decide_eq_true_eq]; exact ⟨a, hpop0⟩
          exact ha (hpop0 ▸ h0.mpr he)
        · rw [pop9_eq_one_iff hlt] at hpop1
          rcases hpop1 with ⟨r, hr⟩
          have hs : isSingleton W r c = true := (isSingleton_iff W r c).mpr ⟨a, hr⟩
          exact ha (hr ▸ (hsing r r.isLt).mpr hs)
    | succ d ih =>
      intro idx hidx ks rem kn hshape hfib hnd h0 hsing hcard hkn_ge hrem_lt hrem_bit
      have hidx_lt : idx < 9 := by omega
      let r0 : Fin 9 := ⟨idx, hidx_lt⟩
      have hdrop : (List.finRange 9).drop idx = r0 :: (List.finRange 9).drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [r0]
      simp only [hdrop, List.map_cons, initCol.go, bit_rowMask]
      split_ifs with hsing_r0
      · have hnot_mem : pow2 idx ∉ ks.map Prod.fst := by
          rw [List.mem_map]
          rintro ⟨p, hp, hpeq⟩
          rcases (hshape p hp).2 with h0p | ⟨r', hr', hp2⟩
          · exact pow2_ne_zero r0 (hpeq.symm.trans h0p)
          · have hreq : r0 = r' := pow2_inj (hpeq.symm.trans hp2)
            have hval : idx = r'.val := congrArg Fin.val hreq
            omega
        have hkn_pos : 1 ≤ kn := by
          have hmem : r0 ∈ Finset.univ.filter fun r : Fin 9 => idx ≤ r.val ∧ isSingleton W r c = true := by
            simp [r0, hsing_r0]
          have := Finset.card_pos.mpr ⟨r0, hmem⟩
          omega
        apply ih (idx + 1) (by omega) ((pow2 idx, maskToB5 (pow2 idx)) :: ks) rem (kn - 1)
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨rfl, Or.inr ⟨r0, by simp [r0], rfl⟩⟩
          · rcases hshape p hp' with ⟨h1, h0p | ⟨r', hr', hp2⟩⟩
            · exact ⟨h1, Or.inl h0p⟩
            · exact ⟨h1, Or.inr ⟨r', by omega, hp2⟩⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact (isSingleton_iff W r0 c).mp hsing_r0
          · exact hfib p hp'
        · simp only [List.map_cons, List.nodup_cons]; exact ⟨hnot_mem, hnd⟩
        · simp only [List.map_cons, List.mem_cons]
          constructor
          · rintro (heq | hm)
            · exact False.elim (pow2_ne_zero r0 heq.symm)
            · exact h0.mp hm
          · intro he; exact Or.inr (h0.mpr he)
        · intro r hr
          simp only [List.map_cons, List.mem_cons]
          by_cases hrr0 : r = r0
          · subst hrr0; simp [r0, hsing_r0]
          · have hlt : r.val < idx := by have : r.val ≠ idx := fun h => hrr0 (Fin.ext h); omega
            have hne : pow2 r.val ≠ pow2 idx := fun h => hrr0 (pow2_inj h)
            simp [hne, hsing r hlt]
        · simp; omega
        · have hsub : (Finset.univ.filter fun r : Fin 9 => idx + 1 ≤ r.val ∧ isSingleton W r c = true) =
              (Finset.univ.filter fun r : Fin 9 => idx ≤ r.val ∧ isSingleton W r c = true).erase r0 := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨fun heq => by subst heq; simp [r0] at h1, by omega, h2⟩
            · rintro ⟨hne, h1, h2⟩; have : r.val ≠ idx := fun h => hne (Fin.ext h); exact ⟨by omega, h2⟩
          rw [hsub, Finset.card_erase_of_mem (by simp [r0, hsing_r0])]
          omega
        · exact hrem_lt
        · intro r
          rw [hrem_bit r]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            have hne : r.val ≠ idx := by
              intro heq
              have hr0eq : r = r0 := Fin.ext heq
              subst hr0eq; rw [hsing_r0] at h2; exact Bool.noConfusion h2
            exact ⟨by omega, h2⟩
      · have hns : isSingleton W r0 c = false := bool_eq_false_of_ne_true hsing_r0
        have hrem_r0 : bit r0.val rem = false :=
          bool_eq_false_of_ne_true fun hbt => by
            have := (hrem_bit r0).mp hbt
            simp [r0] at this
        rcases bit_add_disjoint hrem_lt hrem_r0 with ⟨hadd_lt, hadd_bit, _⟩
        apply ih (idx + 1) (by omega) ks (rem + pow2 idx) kn
        · intro p hp
          rcases hshape p hp with ⟨h1, h0p | ⟨r', hr', hp2⟩⟩
          · exact ⟨h1, Or.inl h0p⟩
          · exact ⟨h1, Or.inr ⟨r', by omega, hp2⟩⟩
        · exact hfib
        · exact hnd
        · exact h0
        · intro r hr
          by_cases hrr0 : r = r0
          · subst hrr0
            simp only [hns, Bool.false_eq_true, iff_false]
            rw [List.mem_map]
            rintro ⟨p, hp, hpeq⟩
            rcases (hshape p hp).2 with h0p | ⟨r', hr', hp2⟩
            · exact pow2_ne_zero r0 (hpeq.symm.trans h0p)
            · have hreq : r0 = r' := pow2_inj (hpeq.symm.trans hp2)
              have hval : idx = r'.val := congrArg Fin.val hreq
              omega
          · have hlt : r.val < idx := by have : r.val ≠ idx := fun h => hrr0 (Fin.ext h); omega
            exact hsing r hlt
        · exact hcard
        · have hsub : (Finset.univ.filter fun r : Fin 9 => idx + 1 ≤ r.val ∧ isSingleton W r c = true) ⊆
              (Finset.univ.filter fun r : Fin 9 => idx ≤ r.val ∧ isSingleton W r c = true) := by
            intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact ⟨by omega, hr.2⟩
          exact le_trans (Finset.card_le_card hsub) hkn_ge
        · exact hadd_lt
        · intro r
          rw [hadd_bit r, Bool.or_eq_true, decide_eq_true_eq, hrem_bit r]
          constructor
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨by omega, h2⟩
            · exact ⟨by simp [r0], hns⟩
          · rintro ⟨h1, h2⟩
            by_cases hrr0 : r = r0
            · exact Or.inr hrr0
            · have : r.val ≠ idx := fun h => hrr0 (Fin.ext h)
              exact Or.inl ⟨by omega, h2⟩
  -- Apply hgo at idx = 0
  have hdeg := col_deg_bounds hW c
  have hrm_eq : List.ofFn (rowMask W) = ((List.finRange 9).drop 0).map (rowMask W) := by
    rw [List.drop_zero, List.ofFn_eq_map]
  simp only [initCol, bit_mBot, hrm_eq]
  apply hgo 0 (by omega)
  · intro p hp
    split_ifs at hp with he
    · simp only [List.mem_singleton] at hp; subst hp; exact ⟨by decide, Or.inl rfl⟩
    · simp at hp
  · intro p hp
    split_ifs at hp with he
    · simp only [List.mem_singleton] at hp; subst hp
      rw [hasEmpty, decide_eq_true_eq] at he; exact he
    · simp at hp
  · split_ifs <;> simp
  · split_ifs with he <;> simp [he]
  · intro r hr; omega
  · split_ifs <;> simp
  · have hfilt : (Finset.univ.filter fun r : Fin 9 => 0 ≤ r.val ∧ isSingleton W r c = true) =
        (Finset.univ.filter fun r : Fin 9 => isSingleton W r c = true) := by ext r; simp
    rw [hfilt]
    split_ifs at hdeg ⊢ <;> omega
  · omega
  · intro r; simp [bit_zero]

lemma initState_ok {W : Fin 9 → Word} (hW : ResolvesW W) :
    StateOk W (initState (mBot W) (List.ofFn (rowMask W))) := by
  have h0 := initCol_spec hW 0
  have h1 := initCol_spec hW 1
  have h2 := initCol_spec hW 2
  have h3 := initCol_spec hW 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; fin_cases c
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
  · intro c; fin_cases c
    · exact h0.2.1
    · exact h1.2.1
    · exact h2.2.1
    · exact h3.2.1
  · intro c; fin_cases c
    · exact h0.2.2.1
    · exact h1.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.1
  · intro c; fin_cases c
    · exact h0.2.2.2.1
    · exact h1.2.2.2.1
    · exact h2.2.2.2.1
    · exact h3.2.2.2.1
  · intro c; fin_cases c
    · exact h0.2.2.2.2.1
    · exact h1.2.2.2.2.1
    · exact h2.2.2.2.2.1
    · exact h3.2.2.2.2.1
  · intro c; fin_cases c
    · exact h0.2.2.2.2.2
    · exact h1.2.2.2.2.2
    · exact h2.2.2.2.2.2
    · exact h3.2.2.2.2.2

lemma verifyProfile_sound {p : Nat × List Nat} {toks : List Nat}
    (h : verifyProfile p toks = true) :
    ¬ (∃ W : Fin 9 → Word, ResolvesW W ∧ (mBot W, List.ofFn (rowMask W)) = p) := by
  simp only [verifyProfile] at h
  cases hs : verifyStep 25 (initState p.1 p.2) toks with
  | none => simp [hs] at h
  | some rest =>
    cases rest with
    | cons _ _ => simp [hs] at h
    | nil =>
      rintro ⟨W, hW, hWp⟩
      have hst := initState_ok hW
      rw [← hWp] at hs
      exact verifyStep_sound 25 _ _ _ hs ⟨W, hW, hst⟩

lemma verifyChunk_sound : ∀ {ps : List (Nat × List Nat)} {cs : List (List Nat)},
    verifyChunk ps cs = true →
    ∀ p ∈ ps, ¬ (∃ W : Fin 9 → Word, ResolvesW W ∧ (mBot W, List.ofFn (rowMask W)) = p)
  | [], [], _, p, hp => by simp at hp
  | p0 :: ps, t0 :: ts, h, p, hp => by
    simp only [verifyChunk, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact verifyProfile_sound h.1
    · exact verifyChunk_sound h.2 p hp'
  | [], _ :: _, h, _, _ => by simp [verifyChunk] at h
  | _ :: _, [], h, _, _ => by simp [verifyChunk] at h

/-! #### Verified 275 Canonical Profiles and 7,066-Token Refutation Certificate -/

def profs_0 : List (Nat × List Nat) := [(0, [1, 1, 2, 2, 4, 8, 5, 10, 12]), (0, [1, 1, 2, 2, 4, 4, 9, 10, 12]), (0, [1, 1, 2, 2, 4, 4, 8, 9, 14]), (0, [1, 1, 2, 2, 4, 4, 8, 8, 15]), (1, [2, 2, 4, 4, 8, 8, 3, 5, 9]), (1, [2, 2, 4, 4, 8, 8, 3, 5, 10]), (1, [2, 2, 4, 4, 8, 8, 3, 6, 10]), (1, [2, 2, 4, 4, 8, 8, 3, 6, 12]), (1, [0, 2, 2, 4, 4, 8, 3, 9, 12]), (1, [2, 2, 2, 4, 4, 8, 3, 9, 12]), (1, [1, 2, 2, 4, 4, 8, 3, 9, 12]), (1, [0, 2, 2, 4, 4, 8, 3, 10, 12]), (1, [2, 2, 2, 4, 4, 8, 3, 10, 12]), (1, [1, 2, 2, 4, 4, 8, 3, 10, 12]), (1, [0, 2, 2, 4, 4, 8, 8, 3, 12]), (1, [2, 2, 2, 4, 4, 8, 8, 3, 12]), (1, [1, 2, 2, 4, 4, 8, 8, 3, 12]), (1, [0, 2, 2, 4, 4, 8, 8, 3, 13]), (1, [2, 2, 2, 4, 4, 8, 8, 3, 13]), (1, [1, 2, 2, 4, 4, 8, 8, 3, 13]), (1, [0, 2, 2, 4, 4, 8, 8, 3, 14]), (1, [2, 2, 2, 4, 4, 8, 8, 3, 14]), (1, [1, 2, 2, 4, 4, 8, 8, 3, 14]), (1, [2, 2, 2, 4, 4, 8, 8, 5, 9]), (1, [2, 2, 2, 4, 4, 8, 5, 9, 10]), (1, [2, 2, 2, 4, 4, 8, 8, 5, 10]), (1, [0, 0, 2, 2, 4, 8, 5, 10, 12]), (1, [0, 2, 2, 2, 4, 8, 5, 10, 12]), (1, [2, 2, 2, 4, 4, 8, 5, 10, 12]), (1, [2, 2, 2, 2, 4, 8, 5, 10, 12]), (1, [0, 1, 2, 2, 4, 8, 5, 10, 12]), (1, [1, 2, 2, 2, 4, 8, 5, 10, 12]), (1, [1, 1, 2, 2, 4, 8, 5, 10, 12]), (1, [2, 2, 2, 4, 4, 8, 8, 5, 11]), (1, [2, 2, 2, 4, 4, 8, 8, 5, 12]), (1, [2, 2, 2, 4, 4, 8, 8, 5, 14]), (1, [0, 2, 2, 4, 4, 8, 6, 9, 10]), (1, [2, 2, 2, 4, 4, 8, 6, 9, 10]), (1, [1, 2, 2, 4, 4, 8, 6, 9, 10]), (1, [2, 2, 2, 4, 4, 8, 6, 9, 12]), (1, [1, 2, 2, 4, 4, 8, 8, 6, 10]), (1, [0, 2, 2, 4, 4, 8, 8, 6, 11]), (1, [2, 2, 2, 4, 4, 8, 8, 6, 11]), (1, [1, 2, 2, 4, 4, 8, 8, 6, 11]), (1, [2, 2, 2, 4, 4, 8, 8, 6, 13]), (1, [2, 2, 2, 4, 4, 8, 8, 7, 12]), (1, [2, 2, 2, 4, 4, 4, 8, 8, 9]), (1, [2, 2, 2, 4, 4, 4, 8, 9, 10]), (1, [0, 0, 2, 2, 4, 4, 9, 10, 12]), (1, [0, 2, 2, 4, 4, 8, 9, 10, 12]), (1, [0, 2, 2, 2, 4, 4, 9, 10, 12]), (1, [2, 2, 2, 4, 4, 8, 9, 10, 12]), (1, [2, 2, 2, 4, 4, 4, 9, 10, 12]), (1, [2, 2, 2, 2, 4, 4, 9, 10, 12]), (1, [0, 1, 2, 2, 4, 4, 9, 10, 12]), (1, [1, 2, 2, 4, 4, 8, 9, 10, 12]), (1, [1, 2, 2, 2, 4, 4, 9, 10, 12])]
def profs_1 : List (Nat × List Nat) := [(1, [1, 1, 2, 2, 4, 4, 9, 10, 12]), (1, [0, 2, 2, 2, 4, 4, 8, 9, 12]), (1, [2, 2, 2, 2, 4, 4, 8, 9, 12]), (1, [1, 2, 2, 2, 4, 4, 8, 9, 12]), (1, [0, 0, 2, 2, 4, 4, 8, 9, 14]), (1, [0, 2, 2, 2, 4, 4, 8, 9, 14]), (1, [2, 2, 2, 4, 4, 4, 8, 9, 14]), (1, [2, 2, 2, 2, 4, 4, 8, 9, 14]), (1, [0, 1, 2, 2, 4, 4, 8, 9, 14]), (1, [1, 2, 2, 2, 4, 4, 8, 9, 14]), (1, [1, 1, 2, 2, 4, 4, 8, 9, 14]), (1, [0, 1, 2, 2, 4, 4, 8, 10, 12]), (1, [1, 2, 2, 2, 4, 4, 8, 10, 12]), (1, [1, 1, 2, 2, 4, 4, 8, 10, 12]), (1, [0, 0, 2, 2, 4, 4, 8, 10, 13]), (1, [0, 2, 2, 2, 4, 4, 8, 10, 13]), (1, [2, 2, 2, 4, 4, 4, 8, 10, 13]), (1, [2, 2, 2, 2, 4, 4, 8, 10, 13]), (1, [0, 1, 2, 2, 4, 4, 8, 10, 13]), (1, [1, 2, 2, 2, 4, 4, 8, 10, 13]), (1, [1, 1, 2, 2, 4, 4, 8, 10, 13]), (1, [2, 2, 2, 4, 4, 4, 8, 8, 11]), (1, [0, 2, 2, 2, 4, 4, 8, 11, 12]), (1, [2, 2, 2, 2, 4, 4, 8, 11, 12]), (1, [1, 2, 2, 2, 4, 4, 8, 11, 12]), (1, [1, 2, 2, 2, 4, 4, 8, 8, 12]), (1, [0, 2, 2, 2, 4, 4, 8, 8, 13]), (1, [2, 2, 2, 2, 4, 4, 8, 8, 13]), (1, [1, 2, 2, 2, 4, 4, 8, 8, 13]), (1, [0, 1, 2, 2, 4, 4, 8, 8, 14]), (1, [1, 2, 2, 2, 4, 4, 8, 8, 14]), (1, [1, 1, 2, 2, 4, 4, 8, 8, 14]), (1, [0, 0, 2, 2, 4, 4, 8, 8, 15]), (1, [0, 2, 2, 2, 4, 4, 8, 8, 15]), (1, [2, 2, 2, 4, 4, 4, 8, 8, 15]), (1, [2, 2, 2, 2, 4, 4, 8, 8, 15]), (1, [0, 1, 2, 2, 4, 4, 8, 8, 15]), (1, [1, 2, 2, 2, 4, 4, 8, 8, 15]), (1, [1, 1, 2, 2, 4, 4, 8, 8, 15]), (3, [0, 1, 2, 4, 4, 4, 8, 8, 8])]
def profs_2 : List (Nat × List Nat) := [(3, [1, 2, 4, 4, 4, 4, 8, 8, 8]), (3, [1, 1, 2, 4, 4, 4, 8, 8, 8]), (3, [1, 2, 4, 4, 4, 8, 8, 8, 5]), (3, [0, 1, 2, 4, 4, 8, 8, 5, 9]), (3, [1, 2, 4, 4, 4, 8, 8, 5, 9]), (3, [1, 1, 2, 4, 4, 8, 8, 5, 9]), (3, [0, 0, 0, 4, 4, 8, 8, 5, 10]), (3, [0, 0, 4, 4, 4, 8, 8, 5, 10]), (3, [0, 4, 4, 4, 8, 8, 8, 5, 10]), (3, [0, 4, 4, 4, 4, 8, 8, 5, 10]), (3, [4, 4, 4, 4, 8, 8, 8, 5, 10]), (3, [0, 0, 1, 4, 4, 8, 8, 5, 10]), (3, [0, 1, 4, 4, 4, 8, 8, 5, 10]), (3, [1, 4, 4, 4, 8, 8, 8, 5, 10]), (3, [1, 4, 4, 4, 4, 8, 8, 5, 10]), (3, [0, 1, 2, 4, 4, 8, 8, 5, 10]), (3, [1, 2, 4, 4, 4, 8, 8, 5, 10]), (3, [0, 1, 1, 4, 4, 8, 8, 5, 10]), (3, [1, 1, 4, 4, 4, 8, 8, 5, 10]), (3, [1, 1, 2, 4, 4, 8, 8, 5, 10]), (3, [1, 1, 1, 4, 4, 8, 8, 5, 10]), (3, [0, 1, 2, 4, 4, 8, 8, 5, 12]), (3, [1, 2, 4, 4, 4, 8, 8, 5, 12]), (3, [1, 1, 2, 4, 4, 8, 8, 5, 12]), (3, [0, 1, 4, 4, 4, 8, 8, 8, 6]), (3, [1, 4, 4, 4, 4, 8, 8, 8, 6]), (3, [1, 1, 4, 4, 4, 8, 8, 8, 6]), (3, [0, 1, 4, 4, 4, 8, 8, 6, 9]), (3, [1, 4, 4, 4, 4, 8, 8, 6, 9]), (3, [1, 1, 4, 4, 4, 8, 8, 6, 9]), (3, [0, 0, 1, 4, 4, 8, 8, 6, 10]), (3, [0, 1, 4, 4, 4, 8, 8, 6, 10]), (3, [1, 4, 4, 4, 8, 8, 8, 6, 10]), (3, [1, 4, 4, 4, 4, 8, 8, 6, 10])]
def profs_3 : List (Nat × List Nat) := [(3, [0, 1, 1, 4, 4, 8, 8, 6, 10]), (3, [1, 1, 4, 4, 4, 8, 8, 6, 10]), (3, [1, 1, 2, 4, 4, 8, 8, 6, 10]), (3, [1, 1, 1, 4, 4, 8, 8, 6, 10]), (3, [0, 0, 1, 4, 4, 8, 8, 6, 12]), (3, [0, 1, 4, 4, 4, 8, 8, 6, 12]), (3, [1, 4, 4, 4, 8, 8, 8, 6, 12]), (3, [0, 1, 1, 4, 4, 8, 8, 6, 12]), (3, [1, 1, 4, 4, 4, 8, 8, 6, 12]), (3, [1, 1, 2, 4, 4, 8, 8, 6, 12]), (3, [1, 1, 1, 4, 4, 8, 8, 6, 12]), (3, [0, 1, 2, 4, 4, 4, 8, 8, 9]), (3, [1, 2, 4, 4, 4, 4, 8, 8, 9]), (3, [1, 1, 2, 4, 4, 4, 8, 8, 9]), (3, [0, 0, 1, 2, 4, 4, 8, 9, 12]), (3, [0, 1, 2, 4, 4, 4, 8, 9, 12]), (3, [1, 2, 4, 4, 4, 8, 8, 9, 12]), (3, [1, 2, 4, 4, 4, 4, 8, 9, 12]), (3, [0, 1, 1, 2, 4, 4, 8, 9, 12]), (3, [1, 1, 2, 4, 4, 4, 8, 9, 12]), (3, [1, 1, 2, 2, 4, 4, 8, 9, 12]), (3, [1, 1, 1, 2, 4, 4, 8, 9, 12]), (3, [0, 0, 1, 4, 4, 4, 8, 8, 10]), (3, [0, 1, 4, 4, 4, 4, 8, 8, 10]), (3, [1, 4, 4, 4, 4, 8, 8, 8, 10]), (3, [1, 4, 4, 4, 4, 4, 8, 8, 10]), (3, [0, 1, 1, 4, 4, 4, 8, 8, 10]), (3, [1, 1, 4, 4, 4, 4, 8, 8, 10]), (3, [1, 1, 2, 4, 4, 4, 8, 8, 10]), (3, [1, 1, 1, 4, 4, 4, 8, 8, 10]), (3, [0, 0, 0, 1, 4, 4, 8, 10, 12]), (3, [0, 0, 1, 4, 4, 4, 8, 10, 12]), (3, [0, 1, 4, 4, 4, 8, 8, 10, 12]), (3, [0, 1, 4, 4, 4, 4, 8, 10, 12]), (3, [1, 4, 4, 4, 4, 8, 8, 10, 12]), (3, [0, 0, 1, 1, 4, 4, 8, 10, 12]), (3, [0, 1, 1, 4, 4, 4, 8, 10, 12]), (3, [1, 1, 4, 4, 4, 8, 8, 10, 12]), (3, [1, 1, 4, 4, 4, 4, 8, 10, 12]), (3, [0, 1, 1, 2, 4, 4, 8, 10, 12]), (3, [1, 1, 2, 4, 4, 4, 8, 10, 12]), (3, [0, 1, 1, 1, 4, 4, 8, 10, 12]), (3, [1, 1, 1, 4, 4, 4, 8, 10, 12]), (3, [1, 1, 1, 2, 4, 4, 8, 10, 12]), (3, [1, 1, 1, 1, 4, 4, 8, 10, 12]), (3, [0, 0, 1, 2, 4, 4, 8, 8, 12])]
def profs_4 : List (Nat × List Nat) := [(3, [0, 1, 2, 4, 4, 4, 8, 8, 12]), (3, [1, 2, 4, 4, 4, 8, 8, 8, 12]), (3, [1, 2, 4, 4, 4, 4, 8, 8, 12]), (3, [0, 1, 1, 2, 4, 4, 8, 8, 12]), (3, [1, 1, 2, 4, 4, 4, 8, 8, 12]), (3, [1, 1, 2, 2, 4, 4, 8, 8, 12]), (3, [1, 1, 1, 2, 4, 4, 8, 8, 12]), (3, [0, 0, 1, 2, 4, 4, 8, 8, 13]), (3, [0, 1, 2, 4, 4, 4, 8, 8, 13]), (3, [1, 2, 4, 4, 4, 8, 8, 8, 13]), (3, [1, 2, 4, 4, 4, 4, 8, 8, 13]), (3, [0, 1, 1, 2, 4, 4, 8, 8, 13]), (3, [1, 1, 2, 4, 4, 4, 8, 8, 13]), (3, [1, 1, 2, 2, 4, 4, 8, 8, 13]), (3, [1, 1, 1, 2, 4, 4, 8, 8, 13]), (3, [0, 0, 0, 1, 4, 4, 8, 8, 14]), (3, [0, 0, 1, 4, 4, 4, 8, 8, 14]), (3, [0, 1, 4, 4, 4, 8, 8, 8, 14]), (3, [0, 1, 4, 4, 4, 4, 8, 8, 14]), (3, [1, 4, 4, 4, 4, 8, 8, 8, 14]), (3, [0, 0, 1, 1, 4, 4, 8, 8, 14]), (3, [0, 1, 1, 4, 4, 4, 8, 8, 14]), (3, [1, 1, 4, 4, 4, 8, 8, 8, 14]), (3, [1, 1, 4, 4, 4, 4, 8, 8, 14]), (3, [0, 1, 1, 2, 4, 4, 8, 8, 14]), (3, [1, 1, 2, 4, 4, 4, 8, 8, 14]), (3, [0, 1, 1, 1, 4, 4, 8, 8, 14]), (3, [1, 1, 1, 4, 4, 4, 8, 8, 14]), (3, [1, 1, 1, 2, 4, 4, 8, 8, 14]), (3, [1, 1, 1, 1, 4, 4, 8, 8, 14]), (7, [0, 0, 0, 1, 2, 4, 8, 8, 8])]
def profs_5 : List (Nat × List Nat) := [(7, [0, 0, 1, 2, 4, 8, 8, 8, 8]), (7, [0, 1, 2, 4, 8, 8, 8, 8, 8]), (7, [0, 0, 1, 1, 2, 4, 8, 8, 8]), (7, [0, 1, 1, 2, 4, 8, 8, 8, 8]), (7, [1, 1, 2, 4, 8, 8, 8, 8, 8]), (7, [0, 1, 1, 2, 2, 4, 8, 8, 8]), (7, [1, 1, 2, 2, 4, 8, 8, 8, 8])]
def profs_6 : List (Nat × List Nat) := [(7, [1, 1, 2, 2, 4, 4, 8, 8, 8]), (7, [0, 1, 1, 1, 2, 4, 8, 8, 8]), (7, [1, 1, 1, 2, 4, 8, 8, 8, 8]), (7, [1, 1, 1, 2, 2, 4, 8, 8, 8]), (7, [1, 1, 1, 1, 2, 4, 8, 8, 8]), (7, [0, 0, 0, 1, 2, 4, 8, 8, 9]), (7, [0, 0, 1, 2, 4, 8, 8, 8, 9]), (7, [0, 1, 2, 4, 8, 8, 8, 8, 9]), (7, [0, 0, 1, 1, 2, 4, 8, 8, 9]), (7, [0, 1, 1, 2, 4, 8, 8, 8, 9]), (7, [1, 1, 2, 4, 8, 8, 8, 8, 9]), (7, [0, 1, 1, 2, 2, 4, 8, 8, 9]), (7, [1, 1, 2, 2, 4, 8, 8, 8, 9]), (7, [1, 1, 2, 2, 4, 4, 8, 8, 9]), (7, [0, 1, 1, 1, 2, 4, 8, 8, 9]), (7, [1, 1, 1, 2, 4, 8, 8, 8, 9]), (7, [1, 1, 1, 2, 2, 4, 8, 8, 9]), (7, [0, 0, 1, 1, 2, 4, 8, 8, 10]), (7, [0, 1, 1, 2, 4, 8, 8, 8, 10]), (7, [1, 1, 2, 4, 8, 8, 8, 8, 10]), (7, [0, 1, 1, 1, 2, 4, 8, 8, 10]), (7, [1, 1, 1, 2, 4, 8, 8, 8, 10]), (7, [1, 1, 1, 2, 2, 4, 8, 8, 10]), (7, [1, 1, 1, 1, 2, 4, 8, 8, 10])]
def profs_7 : List (Nat × List Nat) := [(7, [0, 0, 0, 0, 1, 2, 8, 8, 12]), (7, [0, 0, 0, 1, 2, 8, 8, 8, 12]), (7, [0, 0, 1, 2, 8, 8, 8, 8, 12]), (7, [0, 0, 0, 1, 1, 2, 8, 8, 12]), (7, [0, 0, 1, 1, 2, 8, 8, 8, 12]), (7, [0, 1, 1, 2, 8, 8, 8, 8, 12]), (7, [0, 0, 1, 1, 2, 2, 8, 8, 12]), (7, [0, 1, 1, 2, 2, 8, 8, 8, 12]), (7, [1, 1, 2, 2, 8, 8, 8, 8, 12]), (7, [0, 1, 1, 2, 2, 4, 8, 8, 12]), (7, [1, 1, 2, 2, 4, 8, 8, 8, 12]), (7, [0, 0, 1, 1, 1, 2, 8, 8, 12]), (7, [0, 1, 1, 1, 2, 8, 8, 8, 12]), (7, [1, 1, 1, 2, 8, 8, 8, 8, 12]), (7, [0, 1, 1, 1, 2, 2, 8, 8, 12]), (7, [1, 1, 1, 2, 2, 8, 8, 8, 12]), (7, [1, 1, 1, 2, 2, 4, 8, 8, 12]), (7, [1, 1, 1, 2, 2, 2, 8, 8, 12]), (7, [0, 1, 1, 1, 1, 2, 8, 8, 12]), (7, [1, 1, 1, 1, 2, 8, 8, 8, 12]), (7, [1, 1, 1, 1, 2, 2, 8, 8, 12]), (15, [0, 0, 0, 0, 0, 1, 2, 4, 8]), (15, [0, 0, 0, 0, 1, 1, 2, 4, 8])]
def profs_8 : List (Nat × List Nat) := [(15, [0, 0, 0, 1, 1, 2, 2, 4, 8]), (15, [0, 0, 1, 1, 2, 2, 4, 4, 8])]
def profs_9 : List (Nat × List Nat) := [(15, [0, 1, 1, 2, 2, 4, 4, 8, 8]), (15, [0, 0, 0, 1, 1, 1, 2, 4, 8]), (15, [0, 0, 1, 1, 1, 2, 2, 4, 8]), (15, [0, 1, 1, 1, 2, 2, 4, 4, 8])]
def profs_10 : List (Nat × List Nat) := [(15, [1, 1, 1, 2, 2, 4, 4, 8, 8]), (15, [0, 1, 1, 1, 2, 2, 2, 4, 8]), (15, [1, 1, 1, 2, 2, 2, 4, 4, 8]), (15, [0, 0, 1, 1, 1, 1, 2, 4, 8]), (15, [0, 1, 1, 1, 1, 2, 2, 4, 8]), (15, [1, 1, 1, 1, 2, 2, 4, 4, 8]), (15, [1, 1, 1, 1, 2, 2, 2, 4, 8])]

def certs_0 : List (List Nat) := [[27, 18, 2388023, 2367537, 21, 4980914, 4980913, 5009591, 2367536, 2629680, 6, 4719153, 7, 15273522, 4784690, 15535729, 15437409, 4948577, 4948065, 9, 15207993, 6, 0, 5210786, 4719162, 4981369, 15437409, 2850913], [11, 7, 2162865, 3998193, 6, 0, 2850978, 15208057, 15207993, 6, 0, 33, 24, 2355367, 2347172, 2340513, 2347171, 2143849, 2078753, 14010, 14683833], [10, 7, 4260017, 6095345, 6, 0, 4948130, 4718713, 4718649, 6, 0, 33, 24, 2355367, 2347172, 2340001, 2110586, 2347171, 2078241, 275512, 4194489], [6, 24, 23, 14761586, 78954, 14917280, 37992, 7, 15273585, 590897, 7, 4260017, 6095857], [20, 16, 529520, 15212144, 15, 1, 6034424, 4223671, 4223159, 15, 1, 26, 23, 4387471, 4358282, 4386959, 14786154, 2175082, 2199658, 29879], [31, 37, 9392, 1844720, 8896, 1844225, 1844224], [1, 28, 14753424, 70768, 14753392], [31, 33, 3, 235168, 234784, 38120, 37632, 4736, 37504], [27, 28, 13, 2, 14786168, 14691969, 4722800, 4202625, 238305, 9337, 238753, 238752], [27, 9345, 238753, 238752], [27, 242850, 13433, 242849, 242848], [27, 23, 2, 234272, 4800, 37568, 38016, 234656, 37992], [1, 22, 24, 70848, 37568, 70336, 70800, 37520, 70288], [22, 8833, 238753, 8817, 238241], [29, 23, 2, 31, 815807, 32, 1045671, 791864, 849007, 1045223, 5304, 24, 2, 31, 848511, 1045159, 18, 5505073, 4485183, 4, 3440897, 3440889, 5, 819897, 7111339, 15765163, 7373995, 7373483, 7144042, 15797866, 7831650, 7406186, 15212096, 4723264, 848495, 5296, 234656], [27, 5248, 29, 2, 31, 848455, 791424, 1045159, 234656], [27, 238753, 9336, 34, 500513, 271096, 13, 2621553, 4457009, 16, 3936754, 4718650, 500512, 238752], [29, 23, 2, 31, 815807, 13, 3936752, 3412272, 5509170, 3412208, 1045223, 9401, 24, 2, 31, 848511, 1045159, 13, 3936752, 3412272, 5509170, 3412208, 848495, 70768, 238753], [27, 9345, 29, 2, 31, 848455, 795521, 1045159, 238753], [27, 242850, 13433, 18, 2363442, 13, 4980914, 4981362, 4980850, 14949936, 2363440, 242849], [29, 23, 2, 31, 848583, 4, 3473514, 3965417, 3440937, 5734498, 3440873, 1045223, 38080, 14687872, 234656], [1, 22, 24, 70848, 14720704, 70800, 14720656], [22, 14691969, 238753, 14691953], [30, 23, 2, 18, 17, 5534519, 5505329, 5534007, 15216192, 2629697, 2629696, 95351, 28, 2, 32, 787001, 1016417, 16, 2105648, 2126007, 17, 5535543, 5505841, 5534519, 6291633, 6320311, 271417], [31, 22, 4427936, 4264048, 23, 4296880, 6419583, 6419071, 2166888, 4264040, 8897, 1844225], [31, 33, 5296, 1840624, 4800, 1840128], [17, 18, 1, 3936768, 3937784, 2364472, 2364592, 2101424, 2363568], [35, 32, 3, 1841648, 1841152, 267456, 234208], [31, 4, 2588769, 2424881, 4522217, 5, 2457650, 6390521, 8226297, 8225785, 2424873, 4522025, 267520, 1840640], [1, 31, 4, 2588769, 2490433, 4587697, 5, 2523202, 6456009, 8291849, 8291337, 2490417, 4587569, 300240, 1873424], [14, 17, 2368696, 2105528, 2367672, 2105521, 3941873, 2105457, 3940849], [22, 8833, 238753, 238241], [13, 17, 2372792, 2109624, 2371768, 2109618, 3945970, 2109554, 3944946], [31, 22, 2330784, 2166896, 23, 2199728, 6419583, 6419071, 2166888, 8897, 1844225], [38, 32, 3, 16, 6033920, 5, 6586945, 6783585, 12354538, 11305642, 7111210, 4, 6619714, 8455937, 8455873, 10292225, 10291201, 11305514, 4722816, 4722752, 357111, 234272], [31, 4, 2588769, 2424881, 2425065, 5, 2457650, 6390521, 8226297, 8225785, 2424873, 267008, 1840128], [27, 23, 2, 14720744, 14720704, 2134208, 2135168, 37992, 2135144], [1, 22, 24, 2168000, 14753472, 2166976, 2167952, 14753424, 2166928], [22, 14724737, 42089, 41577, 14724713], [37, 4, 6029817, 4686113, 5, 7, 0, 8225771, 6390506, 6652650, 6390521, 6128122, 8225785, 6259233, 4685921, 7, 6029825, 4686049, 4, 6, 4980915, 4980851, 7078514, 4980930, 4980866, 7078529, 6259233, 4685921], [22, 14720640, 37992, 14720616], [30, 23, 2, 9, 787633, 853105, 5, 6, 5505338, 5538554, 5505274, 15470194, 5505345, 5538561, 5505281, 15470129, 4, 33473, 5, 15470195, 4981058, 6063106, 787122, 38080, 14720640, 37992], [1, 22, 24, 70848, 14753472, 70800, 14753424], [22, 14724737, 42089, 14724713], [38, 4, 3932665, 2588961, 5, 7, 0, 8226283, 6653162, 6390506, 6390521, 8226297, 4030970, 4162081, 7, 3932673, 2588897, 4, 6, 2883763, 7079026, 2883699, 2883778, 7079041, 2883714, 4162081], [31, 33, 5360, 5232, 4864, 4736], [21, 17, 1, 28, 23, 2, 4264296, 4387471, 4386959, 14753512, 2167016, 554103, 20, 1, 34, 7, 4162081, 4096521, 4882546, 4096506, 8, 2850978, 2785418, 16551913, 4949665, 71336], [31, 33, 4, 8356897, 8193009, 8159745, 6848641, 5, 8225778, 8159738, 6848634, 10323449, 8193001, 32, 5, 8159745, 8356385, 8225785, 6914681, 4, 8192514, 8356898, 7045794, 10290689, 8159721, 651903], [19, 28, 62063, 14, 1, 22, 4, 15896114, 4948065, 4882505, 15109681, 15371818, 4882497, 15633962, 4, 15830578, 4816977, 15044145, 15306282, 4948065, 15568426, 1, 22, 4, 15371826, 4948065, 4882505, 15633962, 4882497, 15109681, 4, 15306290, 4816977, 15568426, 4948065, 15044145, 37504, 234144, 2101424, 3936752], [19, 28, 62063, 37504, 235168, 234144, 2101424, 3938288, 3936752], [28, 29, 2, 32, 33, 1045607, 627576, 848455, 5, 7831778, 7111233, 8356385, 7831905, 7307937, 7831841, 4736, 234144], [28, 4736, 235168, 234144], [31, 28, 2330784, 2166896, 2166888, 2102400, 2, 2355431, 2102384, 2331808, 32, 4, 10256897, 10454049, 9405153, 5, 10453538, 10322938, 9274042, 8226297, 9405025, 914111], [1, 28, 37520, 234144], [14, 19, 2105528, 3940856, 2105521, 3941873, 3940849], [13, 2105521, 3942385, 3941873, 3940849], [22, 8833, 238753, 238241]]
def certs_1 : List (List Nat) := [[13, 19, 2109624, 3944952, 2109618, 3945970, 3944946], [31, 33, 3, 22, 6550695, 6386807, 4, 10454561, 10290673, 11239522, 8881761, 6, 10224634, 10454050, 4457209, 5, 10257403, 10782457, 23, 6320831, 5, 10454561, 10224633, 11501666, 9143905, 4, 10290674, 9404579, 6, 10454051, 15273778, 22, 4453031, 4289143, 4289135, 3, 848559, 70384, 36, 3, 29, 4, 9142882, 8978994, 10454561, 9405665, 5, 10224122, 9143074, 10454050, 9142946, 9405601, 4, 9405538, 9241650, 10454561, 9405665, 5, 10224122, 9143074, 10454050, 9142946, 9405601, 2101432, 6527648], [28, 23, 2, 4321967, 4321919, 234656], [22, 24, 2, 238880, 2167920, 14753392, 238753, 238241], [19, 20, 1, 28, 14810751, 2225271, 2200720, 234656, 14687928, 2102448, 1840624], [28, 23, 2, 14687984, 14687936, 2102400, 234656], [31, 4, 6259233, 6095345, 4260073, 5, 6128114, 6390521, 8225785, 6095337, 4, 4980793, 6259233, 5210337, 5, 7, 4292779, 6128107, 6128122, 6390457, 8225785, 5210209], [1, 22, 4, 2588769, 2490433, 5, 2523202, 15634121, 2524210, 15634057, 2491441, 2490417, 2135184, 14720656], [14, 17, 1, 1844736, 2106552, 14692024, 14692017, 1844721, 1844209], [22, 14691969, 238753, 238241], [13, 17, 1, 1848832, 2110648, 14696120, 14696114, 1848818, 1848306], [14, 23, 62063, 37504, 234656, 234144, 2101424, 3937776, 3936752], [22, 4736, 234656, 234144], [13, 22, 62063, 41601, 238753, 238241, 2105521, 3941873, 3940849], [19, 21, 1, 35, 22, 2126007, 2101456, 2225279, 2101440, 128183, 103632, 1963503, 2101432, 2102448, 3937776], [31, 4, 4162081, 4030969, 4292777, 22, 2355367, 2224255, 14917280, 6526112, 4030953, 32, 3, 6256, 5760], [31, 4, 4162081, 3998193, 4260073, 5, 4030962, 6390521, 8226297, 3998185, 5376], [1, 31, 4, 4162081, 4063745, 4325553, 5, 4096514, 6456009, 8291849, 4063729, 38096], [14, 17, 1, 3941888, 2106552, 2105528, 2105521, 3941873, 3940849], [22, 8833, 238753, 238241], [13, 17, 1, 3945984, 2110648, 2109624, 2109618, 3945970, 3944946], [30, 23, 2, 31, 4, 4162081, 3998193, 5, 4030962, 16092985, 4948066, 4784193, 4, 3506362, 4162081, 3637601, 5734498, 128127, 22, 2, 4223671, 4223623], [28, 23, 2, 4848, 4800, 5248, 234656], [1, 22, 24, 2, 234784, 38080, 37568, 38032, 37520], [22, 8833, 238753, 238241], [22, 31, 520807, 356919, 496416, 234656], [22, 31, 520807, 356919, 4, 15175265, 15011377, 4162081, 3113185, 17, 6295680, 2105537, 14692096, 6300928, 6300416, 29, 2, 32, 4, 4162081, 3998193, 5, 15470138, 6, 15699555, 5047923, 15535731, 5211810, 15699618, 15699681, 7308513, 815679, 5, 7831778, 15470137, 4162081, 3637601, 5211809, 15699617], [22, 31, 520807, 356919, 4, 15175265, 15011377, 4162081, 3113185, 5, 15044146, 4030970, 6652601, 8226297, 23, 5, 15240769, 15437409, 15240745, 4, 15273538, 6, 15798002, 15306355, 4817523, 15798017, 15437474, 4948642, 15306361, 4817529, 4321919], [22, 24, 2, 31, 1045223, 881335, 1024929, 70768, 238753], [14, 23, 14745199, 14720640, 234656, 14687920, 1840624], [22, 14687872, 234656], [13, 22, 14745199, 14724737, 238753, 14692017, 1844721], [17, 18, 1, 10, 623673, 361521, 8, 16617466, 15044274, 4358345, 11, 623163, 361011, 6194186, 4358849, 2195625, 2195561, 16617449, 5240, 35, 36, 8, 6259745, 4686049, 7, 4751930, 4489274, 15306361, 4819001, 16551913, 4491305, 38016, 37568, 1897455, 5296], [22, 4, 15175265, 15044153, 13, 14954160, 1844720, 16523248, 795824, 15474352, 1, 14692048, 791664, 361513, 4, 4456513, 13, 14954160, 1844720, 1844208, 16523248, 795824, 795312, 15474352, 270897, 14974519, 4485687, 15175265, 4686433], [31, 4, 4162081, 3998193, 2162921, 5, 4030962, 6390521, 8226297, 4864], [1, 22, 4, 15175265, 15076929, 5, 15109698, 15634121, 951433, 394289, 38032], [14, 17, 1, 22, 14810751, 23, 14790345, 238817, 103544, 9400, 14692017, 1844721], [22, 14691969, 238753], [13, 17, 1, 22, 14810751, 14794386, 242850, 13496, 14696114, 1848818], [4, 7, 9, 0, 18, 16, 17, 14704265, 4215433, 16539650, 14704321, 4215489, 16, 17, 14704265, 4215433, 16539650, 14704321, 4215489, 14966330, 16539641, 6050809, 8, 0, 16, 17, 18, 15228490, 4739658, 16539649, 15228546, 4739714, 17, 18, 15228490, 4739658, 16539649, 15228546, 4739714, 14704313, 16539642, 6050810, 4948641, 6, 9, 0, 29, 30, 13, 16, 18, 16539657, 6050825, 14962360, 4473649, 15228737, 4739905, 14962480, 16539643, 15752955, 15752891, 1066043, 1065531, 15748667, 2135208, 2139368, 13, 19, 14966529, 14966465, 16539649, 14962241, 3954176, 16539643, 15490747, 15490683, 2901051, 15486523, 2900027, 37992, 42152, 14724776, 8, 0, 31, 34, 13, 17, 14704321, 16539649, 22713, 22201, 16539643, 15228539, 1858035, 6046712, 43177, 16, 16539643, 17, 15228547, 16539649, 546427, 545915, 14704313, 1857523, 1857011, 1877995, 566891, 0, 2588769, 6, 8, 0, 22, 28, 13, 16, 15228737, 17, 16539657, 5272311, 21816, 14704435, 15224441, 16539643, 6050811, 42280, 19, 16539643, 16, 17, 16539657, 799920, 14966529, 4215547, 14704371, 14704307, 1857016, 14724843, 4236011, 0, 2588769, 12, 0, 35, 36, 13, 16, 14704320, 14966464, 6052353, 6051841, 16539649, 8405179, 8405115, 10240507, 16539643, 10246139, 10245627, 300200, 304808, 13, 16, 14704320, 14966464, 3954689, 3954177, 16539649, 6570171, 8143355, 6570043, 16539643, 8148475, 8147963, 37544, 42152, 1877480]]
def certs_2 : List (List Nat) := [[5, 7, 9, 0, 16, 15, 15228674, 17, 14704265, 4215433, 14704385, 4215553, 14966522, 16539642, 14966330, 14704313, 4215481, 8, 0, 17, 15, 18, 15228490, 4739658, 14966529, 15228674, 4739842, 14704377, 14704313, 16539641, 15228538, 4739706, 4948641, 6, 8, 0, 33, 20, 15, 16539650, 15228546, 16, 15490698, 7107255, 6046208, 3949048, 2900152, 2900088, 3954680, 16539640, 15, 16, 15490690, 1857530, 1857018, 16539642, 15228538, 546546, 546034, 1882090, 570986, 0, 2588769, 7, 0, 3113058, 3113185], [24, 23, 2, 33, 501472, 31, 13, 9728127, 3940848, 3416368, 3436663, 5533759, 305000, 22, 2, 31, 587375, 32, 567656, 567145, 4203121], [13, 21, 15474352, 16, 1, 31, 33, 398066, 22, 193343, 4358762, 14847625, 4360297, 194695, 14847593, 194183, 1910784, 861888, 861760, 4223671, 19, 4199152, 21, 1, 33, 32, 955082, 954954, 22, 2, 14847674, 2138233, 14847625, 2262649, 14847618, 14847609, 6456450, 370409, 1943537, 6034416, 15, 17, 1, 31, 33, 1971194, 660090, 660026, 566905, 32, 430858, 430666, 42624, 16, 1, 31, 33, 398066, 22, 193151, 4358762, 14847625, 4360297, 194887, 14847593, 194375, 32, 955082, 954954, 337649, 75520, 5010103], [24, 33, 492129, 1868778, 295657, 1868777, 14720618, 37992, 14720616], [32, 1868778, 33513, 1868777], [0, 24, 14724716, 42089, 14724713], [30, 23, 2, 9, 1017057, 10, 1016546, 4, 0, 15503148, 15699683, 820074, 5210210, 820585, 15699553, 3113057, 2, 18, 791736, 15474296, 2888760, 791920, 9, 1017057, 15699617, 3114081, 2916713, 16584682, 3998186, 1840624, 9, 10, 12, 0, 16, 14704371, 2118898, 21745, 16539640, 541808, 541296, 15228536, 14978795, 295658, 4686434, 296169, 492129, 15175265], [38, 32, 6, 4227818, 6062570, 8, 4227691, 5013611, 4229226, 14716522, 4229353, 14716649, 6, 13, 15, 2126015, 2107129, 3961343, 16527352, 15478456, 2889264, 15478328, 2130090, 2131689, 14716649], [12, 5, 7, 34411, 34538, 14716649, 17, 4, 6324458, 8193515, 9969, 1844728, 1845233], [2, 31, 5, 3965418, 7, 3440875, 13, 3961335, 3436855, 3436791, 4, 16584684, 8193516, 8193004, 3436663, 2393834, 14978794, 2393961, 14978921, 5, 2392426, 7, 2392299, 13, 2388343, 2388215, 4, 16584684, 8193516, 8193004, 3961335, 2393834, 14978794, 2393961, 14978921], [4, 6, 12, 0, 13, 16539643, 15490747, 804403, 803891, 15490619, 34474, 14716586, 34601, 14716713], [24, 23, 18, 529520, 15216184, 1844721, 533808, 2, 4260074, 1844720, 18, 529520, 533560, 1844721, 533808, 2, 14749418, 1844720, 33897, 14716521], [18, 19, 1844217, 8952, 1844216, 1844721, 9456, 13, 20, 1, 31, 1995775, 135928, 135864, 1971192, 31, 852521, 1930223, 881327, 881199, 14, 1, 31, 1967097, 160511, 160447, 1995775, 1844720], [17, 1845233, 9968, 19, 1844217, 8952, 1844216, 1845232], [18, 1844721, 9520, 2, 13, 15, 1, 15998648, 15998768, 14, 1, 31, 422783, 422655, 1995775, 1844720], [23, 33, 266800, 1844209, 271088, 1844208, 14749297, 66665, 14749289], [32, 1844209, 8944, 1844208], [30, 18, 275512, 1848818, 275696, 23, 2, 14749419, 2130090, 1848816, 14716522, 18, 19, 1848314, 275192, 1848312, 1848818, 275696, 275000, 1848816], [18, 1848818, 13552, 20, 14, 14692081, 13, 1, 31, 1995767, 1967098, 918202, 1971184, 15470258, 1848816], [22, 33, 1848306, 275184, 1848304, 14749298, 66666, 14749290], [0, 18, 1857012, 21681, 22, 24, 2134186, 14753458, 2134124, 14753396, 1857009], [32, 33, 62703, 62575, 33385, 238369, 238241], [2, 31, 295593, 500641, 500449], [31, 24, 2158703, 2143850, 14716586, 2, 2355431, 2160239, 33386, 242466, 242338], [14, 15, 17, 6, 7, 15601267, 15077035, 4588203, 15601203, 16650226, 15339122, 15077098, 4588266, 15339058, 16, 7, 6, 15339243, 16650227, 6161395, 8, 15601268, 5112436, 15077098, 16650218, 15601330, 5112498, 15076906, 5010103, 14687984, 13, 31, 16, 6, 16650226, 15077098, 1968113, 1967601, 7, 15601331, 16650219, 919218, 918706, 791728, 1873896, 825000, 824872, 20, 1, 7, 6, 15372011, 2000371, 1999859, 16682995, 590385, 15109866, 16682986, 951474, 950962, 15634098, 15109674], [13, 14688048, 2, 14, 32, 5, 16617450, 15830762, 1148777, 1148265, 15830634, 1873896, 1087208, 1087080, 9, 4031978, 3507498, 295994, 2393146, 3507306], [39, 32, 234272, 31, 3, 15, 14692081, 13, 4747831, 14691961, 4729393, 16, 14692025, 13, 1864695, 1845745, 11303095, 795313], [32, 15, 2101488, 14692081, 17, 2101368, 14691961, 2107000, 14691960, 2107120, 14692080, 33513, 1868777], [14, 14692145, 16, 14692025, 2, 31, 1114737, 590441, 1934329, 9400, 14692024, 9520, 14692144], [15, 14696178, 17, 14696058, 13432, 14696056, 13552, 14696176], [24, 33, 291383, 23, 2, 31, 4, 9928866, 6095338, 5570858, 3637409, 5734498, 7602226, 7831650, 4, 9404578, 5046634, 3113121, 5210210, 6095338, 7307362, 2, 31, 4, 5734562, 6095338, 5570858, 7831650, 5570794, 3637409, 4, 5210274, 5046634, 7307362, 6095338, 3113121, 266992, 1840112, 37992, 14720616], [32, 38, 3, 6, 11, 7144107, 7, 12354041, 10717409, 10716897, 7, 8192492, 6523617, 6619370, 7, 8, 11503778, 11273842, 11503266, 8192491, 11503841, 11273905, 11503329, 8193002, 7, 8, 7309986, 15470194, 8192491, 7310049, 15470257, 4848, 1840112], [22, 2, 10, 6, 8, 0, 3637475, 3639010, 3442346, 3639137, 3408177, 3637601, 591410, 5, 7, 2852642, 2851106, 2852769, 2851233, 15273522, 2, 31, 3, 9, 6, 9732409, 9931617, 9930593, 9700657, 9930081, 7045218, 6883890, 15273522, 7307362, 7110698, 3, 13, 4748087, 4719233, 6844999, 15212408, 6033904, 5009543, 7082048, 15212344, 4749439, 6036464, 15212088, 6035952, 529264, 1840112, 38504, 14720616], [2, 31, 267120, 1840112]]
def certs_3 : List (List Nat) := [[30, 23, 2, 32, 33, 796016, 1844720, 815735, 795505, 1844209, 42153, 14724713, 28, 2, 32, 33, 796016, 1844720, 815671, 795505, 1844209, 4203129], [31, 38, 3, 30, 2, 13, 6845063, 7106695, 8942655, 8156663, 7086449, 8921665, 15216505, 8135153, 9183297, 15216441, 15216185, 8137713, 2, 10492024, 14724713, 9, 8, 11272252, 7406252, 0, 7047329, 6783587, 8651315, 8880739, 8651323, 8650803, 7045219, 8912947, 9142371, 8912955, 7570019, 15011379, 14945843, 9667171, 9437755, 9470523, 2, 13, 8942151, 9203783, 8944191, 15236671, 8156663, 7086449, 6824577, 6816306, 15216505, 8135153, 7086209, 7077938, 15216441, 6826105, 8137713, 15207994, 8945, 1844209], [22, 31, 291383, 1844217, 271089, 1844209, 14724729, 42089, 14724713], [22, 24, 46248, 14728872, 46186, 14728810], [15, 31, 33, 234784, 234656, 62063, 66281, 66153, 14950128, 267312, 14949936], [14, 2, 31, 324271, 328553, 328361, 14950192, 267312, 14949936], [13, 14950192, 267824, 14949936], [38, 14, 2367545, 32, 62575, 238881, 14954225, 2369073, 14954033, 238241, 62191], [13, 2, 31, 324271, 500641, 500449, 14954289, 271409, 14954033], [31, 24, 2191479, 2172529, 14692017, 2, 2355431, 2193015, 8817, 238369, 238241], [13, 15, 14958328, 275512, 14958136, 14958322, 275506, 14958130], [32, 33, 23, 62191, 22, 13, 6038520, 8659001, 4465392, 14954033, 8660529, 8660017, 37672, 43241, 42217, 1868777, 33, 24, 2335009, 3, 22, 13, 11564095, 10777655, 11038783, 14954033, 10758193, 11539512, 13, 7369791, 6583351, 6844479, 6564401, 14954033, 2140393, 2139369, 561770], [31, 1868777, 32, 823978], [33, 1868778, 30, 45802, 22, 2, 19, 4731442, 4730936, 13, 15220344, 7340914, 7340786, 7345267, 7344755, 15220272, 4731440, 2111090, 46824], [24, 25, 2, 238880, 62639, 62127, 33385, 238753, 238241], [32, 24, 2158703, 2, 2335969, 2134120, 2134122, 2139753, 2139241, 2131049, 2139752, 2160239, 2159727, 1869289, 238369], [23, 42601, 41577, 33385, 2, 238305, 42600, 63087, 62063], [2, 31, 1869289, 500641], [25, 23, 2, 242976, 242914, 242402, 33386, 62575, 62063], [24, 2, 242912, 46186, 45674, 33386, 46184, 62575, 62063], [22, 24, 2, 242976, 95415, 94903, 66162, 242850, 242338], [0, 22, 24, 37546, 251106, 250594, 37484, 251044, 250532], [33, 32, 3, 5, 7, 6324395, 8, 8159724, 11241633, 11241121, 8, 8159724, 7047841, 8160234, 6849130, 14, 12326392, 24, 2168042, 4, 10716449, 10716385, 7, 6619380, 0, 8192501, 12322289, 2194159, 2193647, 2193135, 8156151, 6845047, 16527352, 12331512, 14, 8132088, 24, 2168042, 4, 6522145, 6522081, 7, 6619380, 0, 8192501, 2194159, 2193135, 8156151, 6845047, 8137720, 15, 22, 30, 2, 31, 1540833, 357679, 71472, 37608, 95983, 94959, 3961335, 2650231, 3938288], [31, 14, 3961335, 33, 3, 16, 6, 15306474, 8225786, 6914682, 4819689, 4818665, 7107199, 6, 7, 7176827, 16617451, 12421611, 12421099, 8225786, 6914682, 15306474, 11110634, 11110122, 3938288, 32, 4, 6063082, 5014186, 5014122, 13, 12, 8913137, 10224113, 8913009, 20, 4727040, 6038016, 4726912, 6044160, 6058999, 10228216, 5010039, 16527352, 10233848, 819881], [13, 15, 17, 5, 15077106, 6, 16650227, 14814891, 6423723, 6422699, 14814954, 6423786, 6422762, 16, 5, 7, 16650219, 15339123, 6947955, 6946931, 14814954, 15339250, 6948082, 6947058, 6845559, 1841136], [13, 2, 31, 1897455, 1372975, 1840624], [31, 33, 14, 6058999, 23, 238368, 42216, 96495, 95471, 6029809, 4718705, 6040049, 32, 3, 13, 15, 17, 8155655, 2632305, 4198576, 8137720, 8156663, 6845559, 28, 14, 8156159, 14692081, 14692017, 8137209, 4260586, 4290799, 4290287, 3, 496224], [31, 13, 3961335, 14, 15474352, 3942392, 3942385, 13, 32, 1020640, 3961335, 2912439, 3942385], [33, 1844209, 31, 22, 2191607, 23, 4233320, 14720616, 2173169, 2172145, 565881], [30, 23, 2, 19, 1848818, 1848817, 20, 1848314, 1848313, 5534519, 15220274, 238753, 22, 2, 4207280, 4207218], [16, 22, 25, 2, 95479, 234720, 234208, 62063, 66665, 66153, 2101424, 3937776, 3936752], [15, 31, 33, 234784, 1897967, 66281, 2101488, 3937776, 3936752], [14, 23, 95855, 94831, 62063, 2, 66217, 71280, 235168, 234144, 2101488, 3938288, 3936752], [14, 2, 31, 1897967, 328553, 2101552, 3937776, 3936752], [13, 2101552, 3938288, 3936752], [28, 29, 15, 4726905, 2629689, 2, 62191, 2629937, 3941873, 3940849, 238305, 238753, 62575], [31, 14, 6058487, 23, 2334880, 2, 2335968, 2191479, 2355367, 2193007, 2192495, 2159727, 2172529, 2336417, 2335905, 4203249, 6039537, 6038513, 13, 2891833, 6058487, 5009591, 14, 28, 2172017, 2225271, 2192503, 2225775, 2205305, 2336417, 2225791, 4203257, 4203193, 6038521, 5009463], [13, 22, 95855, 94831, 62063, 2, 238304, 75377, 239265, 238241, 2105585, 3942385, 3940849], [13, 2, 31, 1897967, 500641, 2105649, 3941873, 3940849], [25, 23, 2, 95471, 238817, 238305, 8817, 95351, 94839], [31, 22, 2191479, 2, 2192567, 2191471, 2355367, 2172529, 2172017, 2162802, 2172521, 2336417, 2335905, 1844721, 238369], [28, 14, 4468794, 16, 4468800, 2371832, 3945976, 3944952, 2371826, 3945970, 3944946, 242850, 62575], [13, 15, 2109688, 3945976, 3944952, 2109682, 3945970, 3944946], [22, 24, 12976, 242912, 242400, 12914, 242850, 242338], [0, 13, 15, 22, 94839, 78450, 251044, 250532, 2117818, 3954170, 3953146, 2117812, 3954164, 3953140], [24, 25, 2, 33, 1045223, 791152, 31, 3, 5, 6063081, 6849257, 5472417, 9142881, 4, 8, 6062571, 9666660, 5275819, 8684075, 4, 3637409, 5538026, 3965417, 3440937, 7831650, 3440873, 1020832, 62639, 33, 34, 3, 22, 2, 5, 15240809, 6849257, 5472417, 9142881, 4, 8, 6848747, 9666660, 3178603, 8946731, 4, 10977889, 11044394, 11501666, 14978601, 10782761, 10782249, 324847, 520807, 496416, 234656]]
def certs_4 : List (List Nat) := [[32, 33, 62703, 31, 4, 5013546, 3965417, 2916521, 13, 4988985, 3940849, 8398008, 16527352, 10233848, 10233336, 2916393, 234272], [22, 38504, 2, 31, 562024, 783015, 3, 586991, 758688, 2, 62127, 235168], [2, 31, 33, 6, 5275754, 3965417, 3178729, 7, 5537899, 3440874, 9930593, 9930081, 3178601, 496544], [25, 23, 2, 31, 795313, 1045223, 32, 1045671, 820330, 1025377, 238817, 24, 2, 31, 1016481, 1045159, 819818, 19, 5533759, 4989497, 4989496, 4464696, 13, 3416321, 15216249, 2629881, 7630919, 7340658, 15216177, 4727345, 238816, 62575], [33, 24, 2334880, 2139753, 2355367, 2139752, 2330784, 2, 2105520, 2160239, 62191], [28, 238753, 95351, 35, 500513, 357111, 22, 2, 31, 1045671, 853106, 2, 14720616], [25, 23, 2, 19, 2895930, 2895929, 20, 4993090, 5505651, 5534519, 5534455, 15220274, 2633778, 242913, 62575], [24, 25, 2, 33, 1045223, 795249, 1868777, 1024929, 62639, 14716521, 238753], [32, 33, 62703, 1868777, 238369], [22, 42601, 14716521, 18, 4485183, 13, 7340273, 6582343, 7340657, 7340145, 14949944, 4461112, 4460600, 239265], [2, 31, 1868777, 500641], [25, 23, 2, 31, 799410, 1045223, 13, 3420410, 3944952, 3420472, 5533759, 3420408, 242914, 14716522, 62575], [31, 24, 2158703, 2143850, 14716522, 2, 2355431, 2160239, 1868778, 242466], [22, 24, 2, 31, 1045223, 1901554, 1029026, 95415, 14749298, 242850], [0, 22, 24, 14720682, 251106, 14720620, 251044], [16, 22, 25, 2, 31, 1045223, 4, 15535794, 3998194, 2425201, 4685921, 2425073, 1897455, 852841, 234720, 14745199, 66665, 14687920, 1840624], [15, 31, 33, 234784, 1897455, 66281, 14687984, 1840624], [14, 22, 95855, 14745199, 9, 4685922, 10, 6783075, 7570721, 6554162, 7570593, 14945841, 4457009, 4456497, 67177, 14687984, 1841136], [14, 2, 31, 1897455, 328553, 14688048, 1840624], [13, 14688048, 1841136], [24, 25, 15, 15236727, 15207985, 2, 33, 1045223, 1016481, 1897455, 1024929, 15216433, 1844721, 238816, 15, 16, 22, 2, 19, 1, 5534519, 15498823, 103602, 14954232, 1844728, 14974519, 14954225, 1844721, 238753], [31, 14, 3961335, 33, 238880, 14692081, 3942385, 13, 2891833, 3961335, 2912439, 14, 28, 14757489, 2225271, 14777975, 2225775, 107825, 2336417, 128311, 14692089, 14692025, 3941881], [13, 22, 95855, 14745199, 18, 16, 1, 6558282, 7369975, 7369463, 14949946, 4461114, 239265, 14692081, 1845233], [13, 2, 31, 1897455, 500641, 14692145, 1844721], [25, 23, 2, 31, 828089, 1045223, 32, 1045671, 1844721, 1025377, 238817, 14691953, 95351], [31, 24, 2191479, 2172529, 14691953, 2, 2355431, 2193015, 1844209, 238369], [22, 14, 14974519, 16, 14954040, 14958328, 1848824, 14958322, 1848818, 13, 4468794, 14, 16, 14958272, 1848832, 1848320, 14958266, 1848826, 1848314, 14974519, 4485687], [13, 15, 14696184, 1848824, 14696178, 1848818], [22, 24, 14696112, 242912, 14696050, 242850], [0, 13, 15, 22, 14777975, 14761586, 251044, 14704314, 1857018, 14704308, 1857012], [8, 9, 6, 0, 15, 18, 16539650, 14966340, 16, 1, 16539664, 4215412, 16, 1, 3954192, 2118772, 2117748, 24, 14724715, 14778031, 14757484, 18, 19, 1, 16539664, 1857032, 15228548, 14704249, 4215417, 14933729, 4444897, 34, 1873899, 71274, 14, 18, 292415, 291903, 16539650, 22130, 21618, 18, 267827, 16539650, 284220, 283708, 333357, 36, 1873899, 71274, 19, 14, 1, 16539664, 21626, 22130, 1857524, 3954688, 1906668, 19, 284227, 1857530, 284220, 3954688, 16539641, 6050809, 5, 0, 35, 501347, 29, 19, 4748863, 4468794, 1857521, 4732468, 16539642, 14958130, 6051832, 2117808, 54441, 26, 14933795, 4440229, 19, 14, 16539649, 8139252, 14704313, 14700153, 4211321, 4212337, 1857521, 5011071, 16539642, 15224442, 6051832, 4245101, 4244077, 2139752, 2348768, 14933728, 304684, 19, 284219, 20, 283715, 16, 1, 8147986, 14966348, 283204, 283708, 8148482, 16539648, 284212, 16539642, 3954680, 0, 35, 501347, 20, 14, 18, 14966348, 16539658, 8147978, 6042100, 4468789, 6051841, 6050817, 16539641, 3954168, 19, 14, 1, 8147986, 6565941, 6050825, 6051841, 3954688, 16539650, 4211314, 8148474, 1857521, 1856497, 21, 15, 18, 14966348, 16539658, 8148490, 3944948, 2371637, 3954688, 3954176, 6050809, 16539640, 19, 15, 1, 8148498, 6565941, 3954184, 6051841, 3954688, 16539650, 2114674, 8147962, 1857520, 1857008, 304684, 19, 284219, 6051833, 3954680, 284212, 16539642, 1857010, 1856498, 14978602, 9, 5, 0, 36, 1882090, 20, 14, 16539649, 6038004, 4464693, 16, 1, 4470344, 14966348, 4465212, 4214912, 2117752, 283705, 18, 16539650, 6046197, 13, 1, 6051856, 4212346, 4211322, 4474421, 4473397, 2373168, 3954680, 16539640, 308780, 20, 1857010, 21, 1856506, 13, 1, 22, 4216514, 2119354, 14876343, 14700147, 14831283, 6440115, 6439603, 16539658, 1857538, 283196, 4470328, 6051840, 283700, 2373168, 3954680, 16539640, 0, 36, 1882090, 14, 15, 20, 1, 22, 14876359, 2266304, 23, 14732985, 14737097, 14823107, 14933793, 4444961, 6460611, 194183, 193671, 193159, 284233, 283209, 2373176, 3954688, 3954176, 16539648, 2117752, 13, 20, 1, 22, 4358841, 14876351, 54402, 6455995, 181954, 181442, 180930, 284233, 283209, 16539650, 1853426, 1852914, 1852402, 4470321, 6051833, 16539641, 6050809, 14, 15, 21, 1, 22, 14876359, 2266304, 53882, 6460611, 181946, 181434, 180922, 284232, 283720, 2373176, 3954688, 3954176, 16539648, 4214905, 15, 21, 1, 22, 4358841, 14876351, 23, 14732992, 6341315, 14831363, 14933793, 4444961, 6455995, 194175, 193663, 193151, 284232, 283720, 2373176, 3954688, 3954176, 16539648, 4470321, 6051833, 16539641, 6050809, 308780, 19, 1857522, 6051833, 3954680, 284212, 20, 1857018, 16539649, 3954176, 6313076, 26, 13, 4732489, 2635336, 14958140, 4249209, 2152056, 14802620, 14933731, 6542563, 6542051, 283707, 283195, 4457009]]
def certs_5 : List (List Nat) := [[7, 5, 9, 0, 17, 18, 15, 6562868, 6562356, 14, 6308978, 6308466, 16539649, 6050817, 16539642, 14966332, 25, 14933731, 24, 13, 15224386, 15498823, 6833205, 6832693, 14724716, 6333548, 6333036, 14769844, 4216433, 14704241, 4215409, 25, 14933731, 24, 13, 15224386, 15498823, 2639413, 2637877, 2139756, 14724716, 2138220, 14769844, 4215409, 21104, 14704240, 8, 0, 17, 14, 18, 1, 16539664, 1857544, 16539650, 8148482, 8147970, 25, 14933731, 6362226, 14769844, 14704242, 6313074, 70768, 14966332, 6051833, 16539641, 6050809, 14978602, 8, 5, 0, 14, 20, 17, 2377269, 2376757, 2375733, 276024, 1857536, 1857024, 16539648, 20, 21, 2373184, 3954696, 3954184, 276024, 1857536, 1857024, 16539648, 4470321, 6051833, 16539641, 6050809, 6554673], [3, 6, 7, 9, 0, 16, 14, 18, 16539657, 8148489, 6303873, 2109568, 14966332, 16539642, 12343802, 12342778, 14978602, 7, 9, 0, 16, 16539642, 14966332, 14, 18, 16539657, 8148489, 10508404, 10507380, 6568497, 2374192, 10750001], [18, 14, 16, 1, 36, 1878016, 300600, 28, 173761, 194175, 14847665, 14876343, 173705, 2291375, 28, 173760, 169592, 14847665, 14876343, 173704, 2291375, 304712, 15, 1, 23, 26, 14855945, 24, 14876471, 4334225, 24, 14876471, 2237585, 2236561, 25, 28, 10, 15765114, 15633987, 15863363, 1082474, 15601219, 4, 16683012, 5112388, 15896315, 5374523, 16683003, 15109697, 4883002, 15961699, 1213675, 15372026, 15863339, 2000363, 193839, 14855944, 26, 4, 15109689, 15765185, 15863355, 5374523, 15503041, 5, 16683004, 6194172, 15371834, 4883002, 15961699, 15765122, 5276290, 16683011, 1180715, 15502978, 15863339, 5014146, 4358794, 70760, 28, 24, 14876471, 2, 2330784, 25, 5, 15634115, 15863491, 15765050, 5276218, 15601347, 14847681, 4, 16683012, 5014146, 427178, 15961827, 15896315, 5407483, 15109882, 1180843, 16683003, 15863467, 6194171, 4428448, 193775, 14876351, 4387519, 1, 3936752, 14954041, 15, 16, 1, 33, 390719, 362033, 29, 173240, 173233, 2261162, 2265258, 22, 24, 4354263, 4335313, 4358442, 14876415, 14851832, 4331130, 4330106, 2291375, 14876335, 370249, 29, 193663, 164977, 2205289, 2205288, 173193, 2291375, 14876335, 4203128, 13, 1, 35, 32, 29, 4354735, 4362410, 4302953, 4302952, 11, 15339059, 6194155, 4850283, 657458, 656434, 6161387, 8716353, 4784233, 2787379, 2786355, 6095337, 4, 16682996, 2001395, 8258540, 15109699, 8815683, 15437411, 15339075, 15371883, 10389507, 6948907, 15076931, 16682987, 4389039, 14876335, 3, 391743, 370249, 24, 25, 9, 15634099, 6881409, 15535745, 7144577, 14847665, 6881346, 15535682, 7144514, 15109810, 4, 16682996, 6882434, 4096491, 15634123, 3049131, 16683011, 15634091, 8291843, 14855944, 173768, 2205352, 14876351, 14855881, 173705, 2205289, 1, 22, 33, 533073, 566353, 652927, 632457, 24, 14876415, 14855945, 165561, 165049, 164537, 2204785, 23, 107689, 193775, 193263, 14876399, 2290871, 14876343, 2289847, 4203121], [17, 14, 18, 1, 25, 27, 4, 9, 16682996, 6194164, 4359794, 14847602, 4358770, 15699619, 15535681, 7144513, 7144001, 16683011, 15601267, 5112435, 15273537, 7209587, 14814834, 15601259, 6881857, 14876407, 4387575, 14855881, 23, 4, 9, 16682996, 6194164, 15371907, 6980739, 6980227, 15535689, 15601283, 7210115, 7209603, 16683011, 15535665, 5046833, 15339139, 7143985, 6947971, 15535657, 6947459, 14876415, 6431889, 6431377, 23, 4, 9, 16682996, 6194164, 6193652, 2786947, 15371907, 2785411, 15535689, 3016323, 15601283, 3014787, 16683011, 15535665, 5046833, 5046321, 2754179, 15535657, 15339139, 2752643, 14876415, 2238097, 2236561, 15, 8132080, 14954041, 13, 15, 6300792, 14, 1, 22, 4302457, 29, 108201, 194287, 193775, 14876399, 4388543, 14876351, 4387519, 6300281], [16, 14954041, 13, 18, 1, 22, 14876351, 14855881, 23, 14855944, 8623776, 8622752, 4302961, 108649, 8398449], [22, 24, 14757616, 25, 2, 31, 763680, 34, 3, 1348394, 1016481, 852785, 595696, 32, 3, 764576, 13, 16002816, 9700033, 1321209, 5251649, 16023303, 9728711, 1321208, 5251648, 15998720, 1311417, 5534279, 1844217, 4, 8488043, 1344122, 6850665, 15240809, 7438907, 8422507, 1540770, 6883433, 15273577, 7438899, 1278626, 7177066, 15306537, 7832163, 1934330, 16617451, 8226283, 6916457, 10323435, 15306601, 7570019, 1341695, 1057337, 5272135, 4260466, 26, 14757609, 23, 2, 31, 567017, 620271, 32, 815735, 3, 1348408, 795441, 34, 4, 16060139, 9700019, 1378546, 5308979, 16224035, 9929443, 1378538, 5308971, 16027371, 1311410, 5735011, 1901554, 7, 8880354, 16060212, 6783074, 1542434, 1114674, 5472867, 3, 621167, 4203129, 23, 25, 2, 31, 33, 3, 1344298, 3, 1278626, 35, 3, 1315640, 3, 1077951, 32, 3, 783015, 4, 8978665, 1311346, 16060147, 9766643, 9142561, 1540770, 16060139, 9766635, 1278626, 7, 16223908, 4948066, 5735011, 1901554, 1378034, 16224035, 1114674, 9930531, 2, 2158703, 14757617, 24, 14757680, 2330784], [22, 24, 27, 2, 35, 13, 6, 15568555, 1411243, 1410219, 16223971, 7176315, 2981947, 16092987, 16092795, 7701627, 1345707, 16092731, 1344683, 7368839, 3174471, 16023303, 7602306, 3407938, 16002881, 16002689, 7611521, 7340162, 16002625, 3145794, 3, 1086312, 13, 6, 15568555, 886954, 885930, 16223971, 7176313, 2981945, 16092987, 16092795, 7701627, 1411386, 16092731, 1410362, 7348352, 3153984, 16023303, 7630983, 3436615, 16002881, 16002689, 7611521, 7368839, 16002625, 3174471, 6, 9, 16223908, 7832740, 7569571, 3375203, 16223971, 7602299, 3407931, 16060211, 16060019, 7668851, 7340155, 16059955, 3145787, 6, 9, 16223908, 7832740, 7405675, 3211307, 16223971, 7831715, 3637347, 16060211, 16060019, 7668851, 7569571, 16059955, 3375203, 25, 6354031, 14757553, 23, 14757616, 6526112]]
def certs_6 : List (List Nat) := [[31, 33, 3, 6, 9, 2591329, 8, 0, 17, 545921, 14, 3950090, 8144392, 2634882, 6829184, 15228548, 3953154, 8147456, 16539649, 6838912, 2117826, 15228544, 6312128, 0, 8881761, 8, 0, 17, 10507457, 12334593, 537729, 6829184, 15228548, 16539649, 12343809, 3953154, 6838912, 14704321, 15228544, 10508481, 4162081, 0, 2852450, 2853537, 7, 1870825, 7, 15273516, 10782889, 15273587, 7, 15273580, 0, 8126969, 7, 12354025, 11044969, 15273580, 0, 12354042, 12356073, 3, 324143, 32, 1872872, 561784, 32, 332464, 496224], [18, 14, 16, 1, 23, 24, 14855928, 14860041, 14847729, 4358897, 14876351, 14851768, 14859978, 14847666, 4358834, 15, 1, 23, 24, 14876407, 14860041, 14855929, 4367097, 14847666, 14859978, 14876351, 4387519, 6038513, 14958138, 13, 15, 1, 23, 14876351, 14847666, 14859978, 24, 14855929, 14876407, 14860041, 4432545, 111722, 4207225, 14, 1, 4206720, 4206714], [17, 14958138, 13, 15, 6304888, 6304882], [36, 25, 14761650, 14761649, 32, 3, 500835, 336561, 79474, 22, 24, 14761712, 14761704, 79536, 14761650, 14761642, 79474], [0, 18, 14966332, 13, 15, 1, 22, 14876351, 14859962, 14868172, 23, 14864122, 14868235, 4440739, 119916, 4215418, 4215412], [18, 34, 66153, 36, 1902058, 3, 26, 6529248, 6362288, 15, 267314, 263729, 293431, 292407, 14757553, 6367920, 14757552, 328754, 1901553, 492129, 14954041, 271416, 14954040], [17, 25, 14, 21, 1, 23, 14876415, 169720, 169208, 14851832, 23, 6389993, 14810863, 6419695, 6418671, 15, 1, 23, 14847737, 194303, 193791, 14876415, 33, 295465, 14, 21, 1, 22, 8519922, 2232562, 4329706, 8524018, 272433, 270897, 1901545, 328361, 754273, 22, 30, 14, 9175106, 2887746, 4, 15568563, 15797939, 2951345, 2950833, 2950321, 15535795, 3147441, 1149106, 1148594, 1148082, 2885297, 4033009, 4032497, 4031985, 16617459, 2983475, 2982963, 2984241, 5, 15961828, 15011507, 8227308, 2983729, 2983217, 9179202, 43113, 41577, 557625, 590449, 1901553, 754337, 14757553, 75440, 14757552, 14954041, 271928, 14954040], [16, 24, 3, 14, 18, 1, 12326392, 12327408, 17, 1, 4, 8, 16682996, 10389492, 2853473, 2852449, 15437411, 4099073, 4098049, 16683011, 15339059, 9045555, 2755153, 15339051, 2754129, 14757553, 75952, 14757552, 14954041, 272440, 14954040], [18, 36, 1901547, 31, 66666, 26, 4436192, 14, 263218, 292919, 291895, 14761650, 4274352, 14761648, 492130, 328243, 14958138, 275512, 14958136], [17, 25, 21, 15, 1845233, 14, 1, 23, 14876407, 14847738, 6456570, 14851824, 8127986, 14761650, 79536, 14761648, 14958138, 276024, 14958136], [16, 14958138, 276536, 14958136], [36, 32, 3, 25, 26, 14761706, 6372072, 14761704, 14761650, 6533344, 6372016, 14761648, 1902066, 492130, 328243], [24, 14761650, 30, 23, 239265, 22, 2, 31, 1376883, 13, 3944960, 3174599, 5271623, 16006784, 16023175, 3412163, 5509187, 9703619, 16006978, 5519426, 16006850, 15994562, 16006722, 9713346, 9701058, 15998592, 1540771, 1540898, 1377074, 1901554, 1540962, 6522018, 79536, 14761648], [31, 33, 3, 17, 6829184, 14, 1846257, 1845233, 14, 15220297, 10758321, 10757809, 14, 15220297, 6564529, 15220354, 28, 128239, 45802, 112874, 112362, 103659, 127727, 6, 12420076, 8749108, 10846260, 7308001, 15568436, 1934316, 11338308, 8356897, 8160233, 11501668, 12354540, 6783073, 8880228, 10977380, 15568572, 15699556, 8227833, 8227321, 45800, 62191, 112872, 129263, 128751, 13, 8140296, 1838066, 8139264, 6, 0, 15044269, 10322924, 7045793, 8749612, 7045729, 6652585, 8749740, 8356897, 8946220, 8225273, 8160233, 10257388, 15306364, 6586921, 8684076, 15306300, 6587049, 8227833, 13, 8140296, 15220298, 10750130, 6830720, 15220352, 590963, 1901554, 754338], [0, 18, 26, 31, 561724, 758373, 1905645, 14769844, 87217, 14769841, 14966332, 283705, 14966329], [0, 17, 14966332, 284217, 14966329], [0, 25, 14769844, 31, 33, 1906162, 758946, 1905652, 758436, 87217, 14769841], [35, 36, 3, 24, 6333609, 25, 6333672, 14757616, 6367976, 14757608, 6385839, 14757553, 6367913, 14757545, 271417, 1844209, 291383], [23, 24, 14757616, 75496, 14757608, 22, 30, 2, 34, 1319609, 4, 3998187, 3375267, 5472355, 16060075, 16223971, 3440763, 5537851, 9732219, 3965419, 7, 16060212, 9700468, 9699956, 3178603, 3442859, 3178539, 5275691, 5275707, 16027307, 1340095, 1340151, 1319729, 1844209, 1340215, 25, 2, 4256367, 2, 18, 16002753, 4, 9, 3638884, 1377908, 16092859, 7701691, 7700667, 7635131, 16617451, 8226283, 8225259, 8159723, 3178539, 16092851, 16223971, 7372843, 7701683, 7832803, 7831779, 1340599, 16023239, 1341175, 1320753, 3417665, 1845233, 9, 16092859, 6390443, 7372971, 1409715, 16092851, 16223971, 98923, 15765099, 5604923, 5275755, 1541795, 16617451, 6128619, 6128107, 6062571, 5275691, 15797867, 15830891, 5604915, 5736035, 5341547, 1341239, 1340983, 3438151, 25, 2, 34, 3, 1320248, 3, 1340671, 3, 7, 5571371, 5573299, 7832163, 16060083, 15994547, 5046379, 7143475, 11337835, 16060211, 7670323, 16060011, 16223907, 16059955, 11864171, 12028067, 12027043, 1340151, 1319729, 1844209, 1340215, 14757553, 75433, 14757545], [22, 3, 24, 27, 6, 2654315, 7045219, 8, 7572068, 15765100, 11042923, 15798003, 7408179, 3212395, 15797867, 15961763, 15797811, 7406643, 11602027, 11765923, 11601003, 11764899, 11764387, 10549359, 26, 2, 6, 9404579, 5210211, 2916523, 16060211, 16060019, 9766515, 9765491, 3640035, 16059955, 5571123, 3639011, 16223971, 14757553, 75945, 14757545], [35, 23, 2142378, 25, 2142440, 14761712, 2176744, 14761704, 14761650, 2176682, 14761642, 1848306, 291383], [22, 24, 14761712, 79592, 14761704, 14761650, 79530, 14761642], [22, 24, 14794488, 111848, 14794472, 14794426, 111786, 14794410], [0, 22, 24, 31, 815743, 799354, 1856500, 807612, 14769906, 87274, 14769898, 14769844, 87212, 14769836]]
def certs_7 : List (List Nat) := [[9, 27, 14921440, 36, 500448, 520807, 32, 3, 17, 6300273, 6816369, 13, 6845063, 14, 4725306, 4724282, 6036464, 6035440, 6844543, 6826617, 15216249, 3, 26, 6549735, 6300849, 7, 7308003, 13, 4206712, 6303928, 6038000, 7106751, 10, 558699, 1903083, 1902571, 4206768, 789041, 788017, 6531809, 271409, 303785, 14724777, 62575, 295978, 14978602], [8, 26, 14921440, 22, 25, 239393, 24, 6, 15, 15216240, 16531448, 7090234, 15760959, 7369791, 15220464, 15961699, 7570531, 7569507, 9904, 14724777, 63087, 296490, 14978602], [7, 25, 14921440, 22, 15, 15498815, 5, 34985, 14716585, 796857, 15478457, 10416, 14724777, 63599, 297002, 14978602], [27, 31, 36, 3, 25, 14, 7107775, 13, 2097265, 2125943, 2108017, 2106993, 15498815, 15474232, 797240, 796216, 6300337, 6549735, 6531809, 304297, 270897, 520807, 14724777, 62575], [26, 23, 25, 239392, 14, 15, 24, 14810927, 238881, 796353, 795841, 15478465, 6823993, 15498815, 7107647, 7106623, 14724777, 63087], [25, 23, 14, 15, 796864, 15478464, 15498815, 796857, 15478457, 239841, 14724777, 63599], [33, 34, 24, 4453031, 4423841, 26, 4264626, 4260018, 3, 783975, 4290743, 14757553, 4434081, 74864, 24, 25, 26, 2, 31, 3, 1308327, 1119474, 2193143, 14757616, 2336480, 2355367, 14757553, 2336417, 74353], [23, 24, 14757616, 239328, 22, 26, 95983, 25, 2, 32, 3, 1307815, 3, 1123688, 3, 1287328, 1143543, 1307431, 1286817, 1123185, 95479, 14757553, 239265], [22, 24, 26, 2, 3, 6, 9404579, 5210211, 8, 16223908, 9930404, 16223971, 16060019, 9766515, 9765491, 9503347, 16059955, 5571123, 5308979, 16060211, 96439, 14757553, 239777], [36, 32, 3, 23, 25, 6549735, 6388407, 24, 14757672, 6531808, 24, 14757680, 6531296, 24, 6529248, 6367920, 14757680, 2, 6549799, 6531808, 6386295, 25, 2, 6387951, 6549735, 6387895, 6550183, 6529185, 6367857, 14757617, 24, 2, 6549799, 14757680, 6531745, 74929, 238241, 94839], [35, 3, 24, 25, 4291247, 4432033, 4270705, 14757617, 22, 2, 6, 10978019, 16223971, 12028131, 12027107, 11502819, 328371, 6619699, 7, 16027324, 11831484, 16060211, 7670323, 1377459, 15994555, 16059955, 7668787, 11798715, 16060147, 4434145, 4452519, 22, 2, 4290287, 14757673, 4433633, 4291191, 74353, 238241, 3, 22, 4288631, 24, 2, 13, 10777287, 16023239, 11827399, 11826375, 11302087, 271041, 6562369, 6, 5735203, 1278691, 7570019, 8, 4688737, 6783588, 16223907, 1344195, 7635523, 1082217, 16092987, 7703099, 1410235, 5606139, 16092731, 7701563, 7373379, 16092923, 16002881, 7612993, 1320129, 15994562, 16002625, 7611457, 11798722, 16002817, 4290743, 4452519, 23, 4434656, 4270705, 14757617, 23, 14757680, 4433632, 4434593, 94839], [27, 31, 33, 15, 16, 4207225, 4726912, 4733057, 15220353, 4207218, 4747391, 4722808, 4733050, 15220346, 308394, 274994, 520807, 14728874, 62575], [26, 23, 14, 15, 15478336, 800449, 15482561, 15498815, 15474232, 800442, 15482554, 243426, 14728874, 63087], [13, 15, 276544, 14958144, 276538, 14958138], [31, 22, 2355367, 2334881, 2170995, 23, 25, 14761776, 2340128, 14761714, 2340066, 22, 2142330, 2355367, 2158703, 23, 25, 14761776, 14761768, 2340128, 14761714, 14761706, 2340066], [22, 24, 14761712, 243424, 14761650, 243362], [31, 33, 79024, 242848, 78514, 242338], [22, 24, 14794488, 242912, 14794426, 242850], [0, 27, 23, 14, 15, 15486530, 808131, 15490755, 15498815, 15482426, 808124, 15490748, 251108, 14737068, 62575], [0, 13, 15, 21, 1, 22, 14876359, 14859970, 14868172, 251556, 251044, 284226, 14966338, 284220, 14966332], [0, 22, 24, 26, 2, 31, 1307431, 1291042, 1135476, 95479, 14769906, 251106, 14769844, 251044], [10, 11, 12, 0, 20, 21, 2117762, 16539649, 28, 14933731, 14, 275001, 1, 22, 14831339, 152315, 14823091, 14823044, 2248979, 14958140, 119481, 53867, 2117816, 14802620, 2224319, 3953156, 16539642, 283193, 21, 37, 2086435, 119930, 15, 2109554, 1, 22, 14831275, 2257087, 23, 4341997, 14798504, 14876399, 4276971, 4375277, 4330163, 14823019, 14933731, 14876351, 3944948, 21107, 316472, 1955324, 390207, 2117762, 16539649, 28, 14933731, 25, 13, 524850, 1, 24, 2, 2347428, 172777, 14933857, 786996, 74353, 14933792, 14757492, 2170997, 119481, 2117816, 14737016, 14802620, 2224319, 3953156, 14966332, 2388031, 2588771, 14978602, 3965418], [20, 21, 15, 1, 30, 26, 172793, 27, 172856, 12, 1213115, 14847665, 15109810, 15896267, 4096515, 15961827, 15732345, 15732282, 4, 15470210, 15470147, 16683012, 15896315, 16683003, 4096499, 3145865, 2261233, 3145873, 3145802, 2523378, 3145810, 3309835, 4096523, 3375395, 14856008, 14876399, 14855945, 14876351, 26, 27, 172856, 2, 12, 15994553, 15896323, 3145858, 3408073, 4096515, 3309955, 1475323, 15994490, 3637347, 16158523, 16683003, 4096499, 16158475, 15372034, 16224035, 3408010, 4, 15863364, 1213188, 15994570, 3408018, 3572043, 4096523, 3637603, 14856008, 172793, 27, 2, 12, 15994490, 15896323, 3145921, 3408010, 4096515, 3309955, 1475323, 15994553, 3637347, 16158523, 16683003, 4096499, 16158475, 15109889, 16224035, 3408073, 4, 15863364, 1213188, 15994507, 3408081, 3572043, 4096523, 3637603, 172856, 14856008, 14876399, 14855945, 2334945, 2289871, 1, 30, 26, 172793, 14876407, 14847721, 35, 697601, 31, 70256, 94831, 698112, 856714, 2029575, 2029047, 2000361, 1045607, 2008585, 1025249, 14855945, 14876351, 2265266, 2261162, 2334945, 2334944, 2289871, 3940865, 14954041, 2388031]]
def certs_8 : List (List Nat) := [[30, 25, 26, 2, 36, 34, 1570535, 1541793, 37, 1382570, 1378410, 1407279, 1910761, 1550177, 1381554, 1377394, 1910257, 1910256, 1569895, 1406263, 14757680, 23, 2, 38, 34, 35, 4, 9667747, 6882033, 1541281, 9143073, 7045921, 6881522, 3638434, 9142562, 7045410, 9667683, 10290675, 16060147, 9504115, 5, 16223908, 8979314, 10454563, 16224035, 1911280, 1570535, 1910769, 34, 5, 7045281, 5309171, 5735203, 7570211, 5473059, 16060019, 4, 5572340, 16224036, 7832739, 16223907, 7570019, 8193011, 1114866, 7406451, 1540898, 8356899, 1278754, 35, 5, 9142434, 7406835, 7832867, 9667875, 7570723, 16060019, 4, 7670004, 16224036, 9930403, 16223907, 9667683, 10290675, 3475058, 9504115, 1541409, 10454563, 3638946, 1911280, 1570535, 1910769, 1549665, 1406263, 2, 34, 35, 1353336, 1320504, 1910768, 1910760, 1550176, 1352825, 1319993, 1570023, 1910257, 1910249, 1549665, 14757617, 2334945, 2191543], [33, 34, 35, 3, 15, 16, 15216264, 12331528, 12331008, 11040391, 14, 12350991, 11011210, 12351495, 12330497, 11011201, 13, 12326920, 11015818, 12322305, 20, 11015754, 11011146, 11040847, 13, 4, 12387307, 15339115, 12454379, 16650219, 6161385, 4784745, 5, 8225771, 6949483, 6095849, 6160873, 4851817, 4852329, 6162921, 11015818, 24, 5, 15470137, 10747969, 11274305, 15470145, 7307875, 6651963, 7178299, 12322298, 7307363, 4, 12322810, 11273858, 6783075, 7309411, 10725152, 10614527, 4, 9176123, 8, 12551204, 15568508, 12421628, 11273283, 9176131, 9175617, 11273913, 15470137, 12322809, 9175105, 10747969, 11273921, 15470145, 10745639, 10724641, 10585337, 22, 10721120, 10590010, 10716449, 10547951, 10615023, 14810863, 10724129, 10594553, 14790393, 10725665, 12329473, 11020417, 15216257, 12331521, 620663, 1910768, 763552, 35, 36, 3, 8, 9, 15273580, 12388844, 12387819, 11240611, 5, 12551204, 11010684, 12551715, 12387315, 11010675, 4, 12355052, 11043964, 12321779, 11, 11043900, 11010620, 11241572, 4, 0, 12550693, 11043964, 26, 4, 10780732, 11307068, 15502908, 2916396, 0, 4948069, 11306172, 2918444, 10728738, 10581231, 13, 9175618, 4, 16617452, 15306348, 11110636, 15306476, 9240644, 4000233, 4000745, 11075652, 11338884, 15535684, 11272771, 9175619, 9176627, 11273394, 15470130, 12322290, 9175091, 10747955, 11273395, 15470131, 10745127, 10498802, 10580727, 22, 10532154, 10548527, 10515191, 10581751, 10721056, 10565874, 14761714, 10729760, 14925600, 10582263, 12386803, 11077747, 15273587, 12388851, 620655, 31, 3, 8, 12387315, 10, 0, 11241573, 12550692, 11241636, 9, 0, 11241573, 15273516, 12388844, 9, 0, 12550693, 15273580, 13, 12334082, 11039367, 15, 12351503, 15220362, 12350471, 6043632, 4724336, 14, 12321793, 11010691, 6035440, 6042096, 4733040, 4733552, 6044144, 11240611, 4, 12551204, 0, 13, 12342276, 11039367, 11039303, 6050818, 12350471, 10770113, 12335105, 10761793, 14, 10503880, 14704264, 16539656, 10761921, 15228481, 12343809, 16539649, 10770497, 14966337, 10770625, 12551715, 12386803, 11077747, 15273587, 12388851, 3, 10, 8, 12551716, 15273524, 12388852, 12387315, 11240035, 5, 10551476, 12550692, 12551203, 10551411, 11239587, 4, 10814132, 10977892, 10715299, 11240611, 9, 10814124, 10551468, 12388844, 11077747, 15273587, 4, 0, 12551717, 10814132, 19, 4, 10781868, 10848428, 15044268, 361516, 0, 3999213, 10846908, 362540, 12334082, 11039303, 14, 10498250, 12349967, 12350471, 10498178, 11038855, 13, 10760906, 10777167, 10514567, 11040391, 12326912, 11024514, 15220354, 12335616, 16531456, 11040903, 11241635, 620151, 1910257, 763041]]
def certs_9 : List (List Nat) := [[4, 9, 0, 25, 24, 14769963, 4445027, 14933794, 4215546, 14704378, 22, 14737210, 2, 4288879, 24, 13, 15752772, 15, 15752907, 6050827, 5255748, 15744580, 15228481, 5272135, 15760967, 15744577, 4731457, 15220289, 15744576, 5255749, 4445027, 4281076, 14769908, 30, 2, 13, 4739650, 15, 16015115, 6050827, 6050315, 1331844, 16014980, 1332356, 1332353, 807553, 15490689, 808065, 5534343, 1340039, 16023175, 4444516, 34, 13, 6312179, 6320311, 2117872, 6320375, 6308019, 14, 15490764, 8147980, 6308083, 6308081, 6313154, 14704322, 6308080, 6313218, 2086946, 808634, 1857530, 31, 1890810, 252130, 1037924, 874164, 1923060, 513633, 1046119, 1923057, 882359, 14769904, 4289271, 4948644, 8, 15273516, 6095852, 8, 15273580, 6095340, 8, 0, 34, 22, 6344955, 6549799, 6353135, 2150648, 6353151, 6537507, 6340843, 23, 14769972, 14769964, 6542180, 6340859, 14769898, 6542626, 14933794, 6345962, 14737130, 6340856, 6345978, 1923050, 775842, 2086946, 31, 1890794, 579706, 31, 22, 8638756, 8466676, 8466668, 13, 10244612, 9187524, 15498823, 7107655, 10236420, 9203911, 15486531, 8147456, 10252807, 2884665, 4993216, 7090368, 9187525, 10236416, 15486533, 8139264, 8630564, 8483063, 8483055, 4444448, 8646951, 14769898, 8640290, 14933794, 8443626, 14737130, 8630560, 4436256, 579706, 611956, 1923060, 87729, 25, 13, 808499, 284225, 816183, 816695, 14, 15490700, 8148492, 803891, 804403, 804417, 808114, 808626, 804400, 1857010, 14769898, 6542626, 14933794, 22, 14737194, 6346042, 6541604, 6378740, 14769908, 2347296, 6549799, 14769904, 6386935, 1857521, 620151, 4784748, 15273580, 0, 25, 24, 14769963, 4445027, 14769898, 4444962, 14933794, 22, 14737194, 4248378, 22, 2, 14704505, 4248378, 4281076, 14769908, 87281, 34, 13, 6312179, 6320311, 2117889, 6320375, 6308019, 14, 15490764, 8147980, 6308083, 6308080, 6313138, 14704306, 6308097, 6313202, 1923050, 1038050, 2086946, 31, 1890794, 841914, 1037924, 874164, 1923060, 513632, 1046119, 1923056, 882359, 14704369, 4289271, 6095852, 7, 0, 18, 15, 15228491, 6050827, 16539650, 4215490, 14704322, 13, 14966474, 1, 4747351, 15, 1, 16539664, 6050827, 4739716, 15228548, 21, 1, 22, 4281066, 24, 14868291, 4445027, 4444515, 185076, 14868212, 185588, 185585, 119537, 14802673, 120049, 4387575, 193271, 14876407, 6050316, 36, 13, 6574283, 2379976, 6582479, 1, 8147988, 6570187, 6570184, 2375880, 120506, 2086946, 251618, 31, 1858042, 514274, 644732, 1955820, 775844, 775841, 1890281, 652927, 1964015, 15228544, 4747911, 6095860, 7, 0, 4948069, 15273524, 6095348, 10, 0, 36, 13, 6574275, 8155655, 6582343, 2379968, 6582471, 8143363, 6570051, 14, 15228556, 15228492, 8147980, 6570179, 15228482, 8148482, 16539650, 6575170, 14966338, 6570176, 6575298, 1923058, 775778, 2086946, 31, 350386, 514146, 611956, 31, 13, 10244612, 8925316, 8925252, 15, 15228555, 15228491, 10245643, 10236420, 8941703, 8941639, 6050304, 10252807, 15228482, 10246146, 16539650, 8672834, 14966338, 10236416, 6042112, 350386, 775844, 251553, 546425, 620151, 18, 15, 15228491, 8148491, 15228482, 8148482, 16539650, 13, 14966346, 6575306, 8147460, 6837380, 15228548, 3953152, 8155655, 15228544, 6845575, 4784692, 15273524, 0, 18, 15, 15228491, 6050827, 15228482, 6050818, 16539650, 13, 14966346, 4477642, 13, 1, 14704337, 4477642, 4739716, 15228548, 545921, 36, 22, 6312067, 6320255, 2117889, 6320263, 6307963, 13, 6836491, 15482444, 4993612, 6844687, 15498831, 5009999, 5011023, 7090765, 15482445, 6837002, 6307971, 6307968, 6313082, 14704250, 6308097, 6313090, 1955834, 775778, 2086946, 31, 383162, 514146, 644732, 1955820, 775844, 775840, 1890280, 652927, 1964015, 14704257, 4747911, 4948580, 7, 0, 20, 15, 15228555, 6050315, 545922, 16539650, 1857026, 13, 1, 4747351, 3954186, 4739716, 15, 1, 16539664, 15228555, 6050820, 6050816, 19, 1, 22, 14769834, 24, 14868291, 4445027, 177386, 14847668, 14847665, 185610, 14782129, 14933794, 251170, 15228492, 4747911, 29, 13, 2905163, 2380872, 2913359, 1, 15490708, 2901067, 2901064, 2376776, 120058, 14933794, 251170, 22, 14704442, 2348386, 4313852, 14802668, 4444964, 4444961, 14737129, 4322047, 14810863, 15273588, 12, 0, 29, 13, 2905155, 2380864, 15498823, 2912327, 2913351, 14, 15490700, 6050828, 6050316, 15486531, 2900035, 2901059, 2901056, 15490754, 2904258, 2905282, 6050306, 16539650, 3953154, 14769906, 4444450, 14933794, 22, 2184498, 2347362, 4281076, 22, 13, 15752772, 15, 15752907, 6050827, 6050315, 5255748, 5255236, 15744580, 15228480, 5272135, 5271623, 15760967, 15744576, 15752962, 4730944, 15220288, 6050306, 16539650, 3953154, 2184498, 4444964, 250657, 4215545, 4289271, 20, 15, 15490763, 6050315, 15490754, 6050306, 16539650, 13, 2905290, 3953162, 5001924, 15490628, 6050820, 6050816, 14966336, 5010119, 15498823, 4784244, 6095348, 0, 20, 15, 15228555, 6050315, 15228546, 6050306, 16539650, 13, 2643082, 3953162, 4739716, 13, 1, 1857041, 2643082, 6050820, 1856513, 4215489, 4747911, 29, 24, 14802747, 4444515, 14802682, 4444450, 14933794, 22, 2217274, 2347362, 4313852, 14802668, 4444964, 4444960, 14737128, 4322047, 14810863, 4948132], [20, 21, 15, 1, 25, 26, 176889, 14855921, 14876399, 14860041, 2339105, 176826, 14876343, 14847658, 14859978, 2339042, 3944962, 14958138, 2388031], [30, 23, 25, 2, 33, 32, 1550049, 1386163, 13, 7611075, 5255425, 5533959, 7368967, 5271815, 8139777, 7631687, 16006914, 8156167, 7611011, 7611201, 16006913, 8135681, 6828290, 7611203, 16023303, 1570023, 1541282, 1914354, 1553762, 14761777, 24, 2, 14761832, 14761770, 2339042, 2191543], [32, 33, 35, 3, 14, 12335105, 11040391, 15, 12350991, 15220361, 12351495, 12334594, 11011202, 13, 12331016, 11019915, 12322306, 12333570, 11024514, 15220354, 12335618, 620663, 1914865, 767649, 34, 35, 3, 16, 12334594, 11039879, 14, 12351503, 15220362, 12350983, 12335104, 11015808, 13, 12322313, 11011211, 12326912, 12333568, 11024512, 15220352, 12335616, 620663, 1914864, 767648, 1914354, 767138]]
def certs_10 : List (List Nat) := [[18, 15, 15220296, 6042632, 14, 1, 22, 14860018, 24, 14860096, 4436832, 4358898, 14847730, 23, 14876471, 4436833, 4371210, 14860042, 14860010, 4436770, 6042633, 4731522, 15220354, 13, 1, 6042128, 6042122, 20, 1, 6042128, 1, 22, 14860010, 24, 14860096, 4436832, 4358890, 14847722, 23, 14876463, 4436833, 4371210, 14860042, 14876407, 4436770, 6042634, 1, 29, 4358891, 4371210, 14860018, 4436770, 7, 3048508, 15109692, 2523196, 2524220, 5210212, 15699556, 3113060, 3114084, 15568444, 2981948, 2982972, 4554812, 15044156, 5144780, 15634124, 5079124, 15568468, 6193676, 22, 14847787, 14860098, 4387599, 14876407, 13, 1, 15220304, 15220298, 4747911], [30, 23, 25, 14794552, 14794490, 2339042, 2224319], [31, 33, 1947640, 767648, 1947130, 767138], [0, 20, 21, 15, 1, 23, 24, 14876407, 14860018, 14868236, 2347300, 185020, 185018, 119504, 14876351, 3953156, 14966332, 2388031], [0, 30, 23, 25, 21, 15752900, 15752898, 14, 15761039, 15744650, 15761095, 3174535, 3158146, 3166468, 3953156, 3174471, 3166466, 3953154, 3174663, 14769970, 14769908, 2347236, 2191543], [0, 31, 33, 35, 26, 8484087, 8467698, 8638756, 8476404, 14769908, 8483575, 8638754, 8476402, 14769906, 13, 10245634, 9204935, 816199, 10253831, 10245124, 9188546, 799810, 10237442, 8402176, 9197252, 15490756, 10246148, 8646951, 8484599, 620663, 1923058, 775842, 1922548, 775332], [0, 22, 24, 26, 2, 2224495, 2224447, 14802682, 2347298, 14802620, 2347236]]

theorem verify_0 : verifyChunk profs_0 certs_0 = true := by decide
theorem verify_1 : verifyChunk profs_1 certs_1 = true := by decide
theorem verify_2 : verifyChunk profs_2 certs_2 = true := by decide
theorem verify_3 : verifyChunk profs_3 certs_3 = true := by decide
theorem verify_4 : verifyChunk profs_4 certs_4 = true := by decide
theorem verify_5 : verifyChunk profs_5 certs_5 = true := by decide
theorem verify_6 : verifyChunk profs_6 certs_6 = true := by decide
theorem verify_7 : verifyChunk profs_7 certs_7 = true := by decide
theorem verify_8 : verifyChunk profs_8 certs_8 = true := by decide
theorem verify_9 : verifyChunk profs_9 certs_9 = true := by decide
theorem verify_10 : verifyChunk profs_10 certs_10 = true := by decide

def allProfsVerified : List (Nat × List Nat) :=
  profs_0 ++ profs_1 ++ profs_2 ++ profs_3 ++ profs_4 ++ profs_5 ++
  profs_6 ++ profs_7 ++ profs_8 ++ profs_9 ++ profs_10

theorem genProfiles_c0 : genProfilesUltra.take 70 = allProfsVerified.take 70 := by decide
theorem genProfiles_c1 : (genProfilesUltra.drop 70).take 70 = (allProfsVerified.drop 70).take 70 := by decide
theorem genProfiles_c2 : (genProfilesUltra.drop 140).take 70 = (allProfsVerified.drop 140).take 70 := by decide
theorem genProfiles_c3 : genProfilesUltra.drop 210 = allProfsVerified.drop 210 := by decide

lemma genProfiles_eq_verified : genProfilesUltra = allProfsVerified := by
  have h140 : genProfilesUltra.drop 140 = allProfsVerified.drop 140 := by
    rw [← List.take_append_drop 70 (genProfilesUltra.drop 140),
        ← List.take_append_drop 70 (allProfsVerified.drop 140),
        List.drop_drop, List.drop_drop]
    exact congrArg₂ (· ++ ·) genProfiles_c2 genProfiles_c3
  have h70 : genProfilesUltra.drop 70 = allProfsVerified.drop 70 := by
    rw [← List.take_append_drop 70 (genProfilesUltra.drop 70),
        ← List.take_append_drop 70 (allProfsVerified.drop 70),
        List.drop_drop, List.drop_drop]
    exact congrArg₂ (· ++ ·) genProfiles_c1 h140
  rw [← List.take_append_drop 70 genProfilesUltra, ← List.take_append_drop 70 allProfsVerified,
      genProfiles_c0, h70]

theorem no_nine_resolving (W : Fin 9 → Word) (hW : ResolvesW W) : False := by
  rcases exists_canon_resolvesW hW with ⟨W', hW', k, hk, hmBot, hpw, hcanon⟩
  have hmem := canon_profile_mem_genProfiles hW' hk hmBot hpw hcanon
  rw [genProfiles_eq_verified] at hmem
  simp only [allProfsVerified, List.mem_append] at hmem
  rcases hmem with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact verifyChunk_sound verify_0 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_1 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_2 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_3 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_4 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_5 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_6 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_7 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_8 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_9 _ h ⟨W', hW', rfl⟩
  · exact verifyChunk_sound verify_10 _ h ⟨W', hW', rfl⟩

theorem main_proof : IsLeast {k : ℕ | ∃ S : Finset Word, S.card = k ∧ Resolves S} 10 := by
  refine ⟨exists_ten_resolving, ?_⟩
  rintro k ⟨S, rfl, hres⟩
  by_contra hlt
  have hlt' : S.card < 10 := Nat.lt_of_not_ge hlt
  rcases resolves_imp_resolvesW hlt' hres with ⟨W, hW⟩
  exact no_nine_resolving W hW

end MO514640

theorem oma_root_main_mo_514640 : type_of% @OMA.S_mo_514640.main :=
  MO514640.main_proof

-- Step tail: nine probes whose Hamming-distance responses separate all words would, since
-- hammingDist x w + matchCount x w = 4 (MO514640.hammingDist_add_matchCount), also separate all
-- words by match counts, i.e. MO514640.ResolvesW, contradicting MO514640.no_nine_resolving (the
-- accepted root's lower bound). The alphabet-size hypothesis on the first two coordinates is unused.
theorem OMA.solution : OMA.R_mo_514640_R2.H2 := by
  intro Q _ hinj
  apply MO514640.no_nine_resolving Q
  intro x y hxy
  apply hinj
  funext r
  have h1 : hammingDist x (Q r) + MO514640.matchCount x (Q r) = 4 :=
    MO514640.hammingDist_add_matchCount x (Q r)
  have h2 : hammingDist y (Q r) + MO514640.matchCount y (Q r) = 4 :=
    MO514640.hammingDist_add_matchCount y (Q r)
  have h3 : MO514640.matchCount x (Q r) = MO514640.matchCount y (Q r) := congrFun hxy r
  show hammingDist x (Q r) = hammingDist y (Q r)
  first
    | omega
    | exact Nat.add_right_cancel
        ((h1.trans h2.symm).trans (congrArg (hammingDist y (Q r) + ·) h3.symm))
