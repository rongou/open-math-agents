# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Guillaume Baud and the Left to Solve contributors.
# Changes by rongou with Codex (gpt-6.3-astra), December 2026.
# Based on 7fff-zip #294357, in turn adapted from Ajaypal260 #285404.
# New predecessor pruning, packed index, temporary key compression,
# allocation limits, chunked audit, larger state space and growth test.
"""Lower bound for fixed polyiamonds by an audited contact transfer.

Modified from jaykobdetar #268155 (5ba9e08b6faff9e34b61ff1493ba3a369329950a).
The gap recurrence, coalesced projections and integral row test come
from Ajaypal260. Uses the width-17 ranking data in zainhash #231581 on a new strip.
The independently checked integer inequality is insensitive to the
choice of proposal algorithm. See README.md for references and changes.
"""

import base64
import hashlib
import json
import os
import resource
import sys
import time
import zlib
from fractions import Fraction
from itertools import pairwise

for variable in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "BLIS_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[variable] = "1"
import numpy as np

# Empirical scores for catalogue selection only, from PR 231581.
SCORES = (
    "c-rlq*^eVfa)-Nk)k)TUSMk2@tIxS5jWp7(7Q5P&0PTYTzxvI9|9|)wQS4@sVoRE~Auo)|hsJc*Ftai;G9tdr$Yj~p{_DT$MJY;Aic*xK6s0IdDN0d"
    "_@=Ph&`hWhX;JE+(?^0(d7V;=cQHoNOq7<blMJY;AigFGOmOh>V8df`XvK3`*`9_qkqTcJbCCgrI1=ri$G`{;z6zj_+9*j`RQB$`CFHVN`n>TVr>W("
    "E<aD)AQwK>=7B`>i(+i@Bdb$TmFLeRc{CHTqBz2L@^sn_o-mAbC0no5nM`te+F{P|knzLjeADYX%ICzF!xPUeE^k7xR7g$Ge2%4HX&)?2B{@$DPSJE"
    "<o4(Q;QyI;wVjp!G+hEQHN|UkK8{;8M@aaa*@aUh2g5W+zva(HgJo#oJqS!3j!k6r@&~Diy8O66I2WBBw1a$5qy7tW<=c8TTr2x1kGu(@)*$RH>-LB"
    "~=x!_JZS0m)t?))hnsi7z}E%kfKzQaa}L_ZNu^7xKY-|8%cz$)|+zB(ygj#8D>M*>vG+;6}e`h)EkX@uIHw0H>zbfu-r;ItvB$_mdj$-CVQ%?b#p8D"
    "@&1;?K5_ef`5^WNiV#G*8^MVdOM5n#stwzg6j4VTf)mc>CEHIDD+rV-$+6BtRs2Aej*Z)$E_&|AgMoG?)TcHuzIfpaMex1R6e5`{8r#>BSf4I<%*SK"
    "F_9hD`(qv{Xmr}JJh8S}PrPf=jO4V`>A~}qCyx3HeuBIu}8V@;*xg>-w8uMf{sv4$c>AJ4TxyC)H6t|(zm(Z&?#?U&R=ap=4I4(JE92-$2*N**=(w3"
    "U5KpzZcQn=wrHcc(BaJC~WRTE8O@GR?6&uiV8rqpb=u4nxiO{l75GX4BnE21j7W?BuMI<M%9om?f6tOYM1g$sIpv)6+VElXA<2tls~iB^ZK>IYeQo-"
    "CIw$8|ry@mdgTb@g#{H7#vQQppSB7;<U1MID-ix5{StLF_@)>C|+?q!HAVKi0yPqqc6B+@=}Wt2HL)WQWP=r~BKo*EC(4?4g|`YDMe!VKSO1O0%tr$"
    "Fa4?6Qxq}TP|kppwTF~u^ZaHuVJ3AXr3qAYrzedJItQ()E<p6qby6x#9j(pmQSCE?HFySovx@rOwA_ji|yA8la*SNHN#LenG_EHI+^FLtJO-b?*=u;"
    "t><PGrlhQtZP)kt$EBX*zvTO2c%E7-IldQsz7Wr<vRf?`1|SXFB|mkdGHj1$*tS~JTvt-rUX|mnZkD{39b`6fyk)U(Z%TgCa!YOi+vRy$6?2f(2StT"
    "UbLQ1)w^cH)L9>$d8ah7a$8M*imet`}7GbH^5W7EHV>-`Q)^-cAC&|H0V4m|dfZg3cV4e?#u)9&S-G-5wl93sX%;6C8!?tBbq}LUDll(k4mfOt8tVP"
    "d1aV$v+li~USJcJ*HmlbZ%Fw0&~hmo7q%i8P)JrCR0w`ISpTV*#fAuX?7sdqZCR|yJiUA=m&!0UGF<&xjEf=W6@eGaTVj7q&mLKNX=cGrRzLF=4oFm"
    "yT{Ip<Q#QBSwaZe)4fhSsJw{J7aHyRl(Qx}melQ0s=Fs;qEz{`J^%)2xe7Da(;;`^3WeK1_z~dfu}N2Xj*wFIDw|X?t3g0|{Xcrfygc+J;Nsz=EBrO"
    "LZumQZrG?@vvb)YNqS=dJsG2Ir+iez8rK6yKH;pLCkusj($iL8>LR~chW|qTnd^_SV=~h=YG=(T>6_f-a+B~^!g4?eX|!_cur?FlPd?$i6Z#Hnhd~d"
    "V{Z4*#5f@>fl@;Wm!zWIuGMPE)uUsP+g&vuOiX8F!jt(zF^s&}Sw&$eOcT=zFMP?R2ElRzm%3ORyL+)#?{>)#La*>QYCIf|t<gwkZ;-vN)Ss!c3@?;"
    "<17o#kZC`Cz+jFfaNnYEZoVu3x=fP@2rf+NxM^dg0G(H@`#rVGAx{7!bOlY}a!X&vspSxY{EMg#8v3q~=@#jTq_f$ziKQaw9+HD0@#h5>zU8Hs&RXu"
    "q%^JzRV=8F}~W~*f-2|@$JHrZ682;l5>4>Rhs%ULi{=U{@yykc6Ig%>_iv7UKQKtlly1vC`UP(VWg4Fxn5&`>}_0SyH-6wpvWLjes1G!)QKKtlly1v"
    "C`UP(VWg4Fxn5(D1Jf4P{HG7|va8)#>#aG(ZzwZ@q7P`)wW?DoM9t2woa?oc&&@D1)UWV^(Z$Ujhwi7s|E0X>8t70GWdZA{KwS(XX#hp<#Ur4G#<r`"
    "}@y_hEhZ^gPV9Q>-Mc&k^2itfx_LrDS5G*AQnjahyc*R(Ws_!q%ZfUC-Z#0XJ|;r6qi^KNz`?&ua%12n^INb{sGXi-g5_y4<8C>D4?N$h5{N2Xegke"
    "fQAAZ3TP;xp@4=08VYDAprL?<0vZZvD4?N$h5{N2XeglJ|06V*`fvhhSZuZVttg#917Z-@TkRU3KAl2CuZ~HQ25o1zLre|N`9FXLwBh*c>&EuoS$Yy"
    "R?k`sQe*Y`bP(MJ!?)C-gNeO$krV}~)8+f(RmeZ4NUc)xoK4Jlw5Auy#uZOD0wkxep-mBTu89_rU>Q<6Ir6;xg)LSgrt8seL?heqf+EEAh#{2gLG#s"
    "EI8}mItQ9OkP$jS{?TLWXBhlcJ-Q_5~=Iwl$YM^N0|y#yLOP%5>dlbt+50~((%q3xXx3{M^!#P;9>8YXj!^yB&BCD5?Yl!_ZR*!b5P(-lL*YW;$^ov"
    "U&@!(`8?FK_v+FsfbvN_B(j%$!ULXvh`^S|;N5)K2W%S6Cbvt|@L$AKqfYzz&h02opey1L|T?Q?B|b@?frtN0(}Eu1VWley1GwbW`vU$9fdK$~|6ZN"
    "bX+4F<;+P%&@i>ixX%Fnsy|(WGsh6T49-rsu02=5v(MLWL)2L9Id80j-+w)s(L4(v)ycRcpkMYL0mU-PA+Xp8e;Dx!H+b(=!#lhO;j6?F4bzaxvJy^"
    "E>&swsH(=%^ie?HN`@535dpzw#xbZUNopELWMDPJfq8WkHm{kR@YB23lo1+2YT?1WBE*q}7)5D!v|28Po6V_>cGN3J9jwXt&9Lpw=Op&IEF;ReeZ|W"
    "$<a@5o`};F!pv9VCd!t{!JA($EAM=GdpPxWOe|a*`*V)R%?xui-0vZZvD4?N$h5{N2XegkefQAAZ3TP;xp@4=08VYDAprL?<-wzF)A)sNh(&l%fq|W"
    "X|`6}wZ{{ql3#zw9;+vtFXnzr56<f{qF6Ew7(?e+)_i#=I5owo5K1j6;QGTP%o(0cO@!}#hgqSxip9gpR+gU|~)C%n~nh^f`t25vj<Ef#bT8ZjL9nD"
    "yOGs%dE|DkUGK*590@C#_y_0J*xZrhP5Hc@OWbAb=c=01e~uGtdAdgZ=Z++3sooe8<qRd!YSu4^BNu*<))w2idDNPYyzJ+5$mCr;_#&xBG1`_GU9c!"
    ")TKoghpiU%_u@%Y#AEr<8e(9S}5gsK*Z9q{Giv<AS?Pr(Ar<47Sn}=v)#<Xd7dO!Eeb>Nt8~GNM&*Q!CB*Kr*oRzI^WilnB7n_}7fW|CIfI5fINWfv"
    "wN{%`Xb9FY071Kr`Eddb$gRjj1G00foLTcCXy7rQZ2*d*s7=?<tE4xZ!JlWj1~7d)iP9EC<p_%4Bhw~!5|3kEp)qGa$c|6Nn9Gl2KAB>^ISzW2H&B2"
    "E(krx~uUM~|&?}E@B66eVz=u}bfDNl1?Ue{yasmxA4$r4^$+GgDS6x?Dc#89nXCwXU0U8?OBQz{lFNFr%(@j|C3>qjsX@g)Qm?Nn$7*EXcn1dooWfN"
    "YBnsr^KbS8dVHOP`%5LkS6sfKC2@njt}wb_;^hD%cnO1FE74TK=>^{P6I;2FgIAr>yCP|a%_zPs5eWn^J;p3Lp*ve)9U76yQ$*U1F<+C@>?U9F~_M6"
    "Zb9+D=kQN5tn%H*}*&dt7Hot{>o-H@BEki<NzdMW51>+NK9Oabt&UiOOpkLE7sP<$K^u)5=uziS9Ja^PGe%<m^;SUgU)}FUTt#rlbVmg{g%<$Hc!-)"
    "F8~~6q#I=8~V}b3sDVEs&a^#V6Tv#6u^L%ZQst|M+*W`sgS)YV<81*2^NkQQZ$I20<W6~M17`1DWIVp1X`uuYC(t*iiX$CL4!+%5zyctvckx``t&z#"
    "yruM{Xm?KuthCOs-kW!K5PP#(Q#jKJ&@dxIw%i-nxM4#ZO<;H9R;L3av!MAgotv{6J^@zCvZ>CYVRg%4)Oug@Lp3jmW{XTl5Jh0MD7p*{T^$|l7{0g"
    "N!5d7jY0TTN-jEWy>~XwSi~2FfgAR(;>1x%Zbb&@1L4y-lVB2+2mK(Wb?=#!(H(}PnOh|r>W;4KO-ldkp4it`-!rW$4E2{%uJY$7REx%&grp>{&Mhe"
    "H4;molh@eYm!o-C^Qzfd>@o&FVt)9{kHiG!6VuF8);U*WVc`UOXkGPFuT+X~A_DfBI5?o~CcCn^U@?a{?19Xs?%epx<T(7J;^Z^NG-k_y3590-$^)b"
    "W15Y@_2h%W+>f1i$Sk0sT!GtYwHjp&%xN*xhKmvp1VFXaG_;;q|R~{cr{iyX!1&9}G^Qp*POERCBpum%81(1R8u=1jG-0|Mm<T_JHbevCI(pDWDhoY"
    "n9Vm4JJr^ea|lS`u0W8z-=s-=4^2W4f6$DYLb{?sML<ZgdC?QJ?{_Ld5uOdfQIfwl_b;3;72u(JWN8o9Ps@HH1wz{TAa<GVUdl;W=pHT;Pas0x4`Gs"
    "0vhN{gVE{%8iq4%aZfu9?+6-tAHFJC&TvXm{SwfCcz3@?aJN7qXlO7r*xRiP&q;~BZZO+anhUK_3OaTG{nBA9@7Y+s{Q!-)Cumr$z3G%KoN|a>T@P("
    "I!2}x$Ncq<m)JD=@tpE+wI1<n)fUMQAfC<xwBKEg=+um5cX4^jBR$HSJ+df**C)(2~;^*1yQqL=o&=BDEq{m!mFInFr6i3o6Y+YifDMN#lLBsj&Ne5"
    "^M0SyC!h87IdbgCZq4ZLuUwFi!ngXzkAM=M^l89GRDNhO)kPD9^t5ohToI2PWOxw$O|J;SQ-vIrJzMJ$U**|G>i%|>pjVXa3mQ$jITqh{222Np3CJ8"
    "$r`UcDj5@|wl&(y~aM(x#OIG~AHK+3wME%yZ8ZGqVJ%x5gQhu-iq?PoN=fswcPv_QQ;t&3`%1mEV}>fQA9Kw*2veK~Y=mc+8he`18@6&KoRDhK5$Fm"
    "R(xKV_tE5gZ2#o3F|kHW8NHTb@6HO>@emX8uN6qD4W<qK(F#Ij$nfH3T+q+4OoZ6@@E7;h%*fnSh!}(Xf^>2kX2>?q+db<S-8new4D=Z2m%RFIF|15"
    "<8ml2_Ewr)b%Q#u#f$oMNmZru<qOU<a8<Ue8@wNd5GOm+01Fo|6%EH3G`Oyqt;1E~PMrX&agbFMOY*a8rN03Uaa(IV@rR~%=q!MrAR-Im;jn7Jno%H"
    "}-{1+c^HVVh;xHc49}W$)@Y^;#XT8B?Xju5A=ym^4_FIOHSjr9@n&%+;M`*x~VjdbMQ?)|S5LcV<Mzm5MI27+<1(N1@0$zY)riI4YGJ^)ps4NyGXrO"
    "~rPv<6v@aI9&?Ure45VA539A%oy0UF@9<ouZik0X7YX}}glUg4rxCTKwP>O2#}ogG9lJ+3P7UNGiR?~^kPPv;E)4OT#l93J*QHCo0M6<*|^NFPf`2w"
    "{04<x%Y0JAwwBF^L?Xfry|%WN1+7b?bRBVQBEcYD0+KZ@VGlIt1I3J)db<(I&%m1=-Ix7DEHJvy>9K2}}dFyR)@%1G}qD=h$gTx`P27oTB+Lo@UVS^"
    "txxzV61PYY(~|h^u)1br&3}dGI8={Xc&^h4Rj}3tr{h5{=hp84{u=a5!PZ=$n$7>`KWM>G;LIl6(GWFluE(C3aZU1E1d1Yu+T0t3$b}e(69$HMYFk!"
    "HRPOa$2JE}@Zg-DpS3X@Qvit_ch>gY7WPwcSLa`kUJcvTM5(qff>QH44S)veacc{^BNs{opRJu&<%W*``3l!Se{%u7pQbuQ(sAPw9HfiQ7wkJ*R^yO"
    "_KpWDPctn&sFx`mcr_FA8r{NBi+BZnyvJ8kS0%7!nRv^z_*Kan_M%Z;CcxO;*(8bCe{Y@L+(DF`t_a;jp05t3!ihT~Ala|~3U_)%My)kcIL9g0vI4_"
    "?x(Ftg8A{<XF&|UR7P;!5AveU5IW<l!iY&8md!V;}U{mK?Lpn>xlRzT$UfQI21+8(#CuSOgC3=I}-fD$5SuPY8V88qlwu)X2U`*?d(3llYm1X`=ZXR"
    "yE@r0vID{S#>54lY*aeEHM{2NVA601Z*3&<eelsgs<XLPHkm$Kx?#!jqmqo%4D&6qkC_3>vbzX&e?a$CH;p!}J6imXG6sG3Q;&!NBTv8T$^=D@Oo1S"
    "v{HX7x?qDsyrWKZV?GnMDb*Qa?*MBK>-Z~G!)QKKtlly1vC`UP(VWg4Fxn5&`?0bzXCKgp<M1@R3~VtZ$66RRos7v^dzT0MBF}_=-+&Ubo`qeJXoVV"
    "K|}Kd8YYWcd#|aObf$xd)-2Z-?=fq`4mS1t1R1|BvbX&ijsftd9!nR{Fc^^upXt|hxzPF+ZKT8P7SJ#la_qy<(BKU>%Kj7wyVKOu3>s$3T4$o>jr(*"
    "(XEVA;Nef$x#dFZ0Q+7fI4OtGPmn^p@(4bK2=`+wU%BLsQIYWqV3OPVS#9z^X6C>0?f`+QTT-KzkAxgEm((2`4sGGP+#VkSgEUTN_3KC-V3MD6Tgxo"
    "+HiO4pwacbLP|MW^3Z|YQA8%={fWw9IO`usH?kGOltlHA>7xx#+;$zEy@ac1Uf<Lo#AGbX!BsleD}q#Vd@56Kkh`O{9^88kSIOMZ&H4MaJ4jkPF8m@"
    "=Kj=Vp)K`~3mt;Bb<S`Razpe6ta3e>g_tqp8VPp>W18iJiwB3H(_uj;wDoXqYZ*?Ww9_o*ztKeY!?fQFnncZ?4w3(gkX0S!d8d3Wqj~HNd3N?U74Oa"
    "hZ+n^@j+eo6QUwU;qx;pOosD3nmWGFq%k+=JE;`MdVU{E!P>5z6xmY>x~S4W*Ib0=PxiaeX7cK4!0*E#9<3JTOwK-5fu%F7GL87=9HN^Ye?nNo@}DZ"
    "2N9s6m!1D_<VK}EO_TLUXsGu`q`TQs5@au$_Aj%-qGUSFAntTL{wQcLC>6<d==P*T^x9lsQy4{G)Pmd^3h3()n0SDO)7z6KQ-z@+0;Se9I*s6G&@iD"
    "~XEGU3DahUlCo_kjL8tRLEOvqh2dNQ{(9j!5kI)cX?(y~{R=CU1;Butz2BPcdr`icLMDg#tJxP1<?McC<+mjd?nzqmBl#kFL9iSoYb50RDKnp2#h@A"
    "qj)sB+VEe<95_M}F$`2-D@Zcl1?aTU;@k$DY00*U%`j~LF2=WCAsA^XYPx<!z$<H(rAN5(J>=%gOm-CNk*#+<xCb1<2}$c!c#R1-8b5OPXvUZuhEWS"
    "(y_XqYX<q;=w0`U8%_36axI=dxqLA+w4<YM96#(o2mM*(=!ghe|NY4zgKp5a{IwuwK0Cq2M+0&=B+odI`?KfNfuDYS~Xrhe*6ypWUJ7K@&&SaCsCGv"
    "*PKDGk)n1O{PATcud;fM6wvSF&vY0Tm3=BZ|O#j4neWWz$X-0ymVNOLUB4Q=SZN`{Q09eA#D#SfPCf<4M?PsKhwZfVVqxZa0=ckAJBVIgf+6D4P6WS"
    "x`|aa;%!Ru3_~d!L0UXxmuf`=$PY)~NLFp!k`@hhgU-a++&7$jkwjjNYMj0<C<|?b9owrm7j=qcEXu>up}P+Z4LgWEq$?%k<(i>EhjWs$Lo`03W_F*"
    "}?Q7`OfEEX0Iz)pjyzn3zjcv*!Ydo>qIW(-dv<{ap*KjN+3YTR%fpHLkUp`8LGYvCF<fVD{L98`qbWAYqBTW|>LO|qjI=7c_Hb+@W!>uBTlt!9`ySr"
    "Dc?aNIqZL4VgDMIH(j;Ph`a!#d0p6l!k40=v&0AH;Ipn=*Th=WM57(9i!Nm7D_Ls}27CjuJsJwN0W;ajgRCT5{Lo0vuSSppgkX+j!KRVd_AUjhw$HK"
    "wdTLIXh@t&1Wa!s;&#ZGT`BG&D?8&ZZhewe}<{&2eP;S+M&Je~vSw`L1VtPQiqSbihlj#t-BR4+>}~prL?<0vZZvD4?N$h5{N2XegkefQAAZ3TP;xp"
    "@4=08VYDAprL?<0vZZvD4?N$h5{P?#i7BrVh=;xNt~a57HiJm|E`u1!@YY|vfNG#^UzJ*uf7ti&g<8B@PMNJ`OmUg?e`Cg<NV_vVihtScGPda(W)ZM"
    "dgk-&@4v?<qVB63<T_tN_UU>auh+P>joc^CT2$Xl@!3J!{rYRE>b!Y_PqZcvcewVm3)>X-n(hYo`#8vVD|4`|U0=)j8#X8urzEz%x?JXOLa?u|sUQ9"
    "Q4ma)Xw-?iNKYfx#5%&sZhSB->k*k^wmGM{+kC}xa2Pidpwadee>juzsS*-PX2a&jc`HMuCh>d!5=)TDv^xnQjKlXdP)dofV>MN}(qg&bRvERSPgSd"
    "OQ$5+W|H5rPR)n&!8R^c?=i+Ol(<+A$47Z7{9eGt3z=@W^)bGro_Y;j>&vYJH@dnFS)XZ(iY248U&EvLc#J%)BLfOl?oU>R_`7~=ML(D&&gKYU%2CR"
    "QmUzD{?U<-FQrff*Gfiz#MG{?<B+u3aqoK^Wrdh#<HO4M8sxNv2n?UeTD3@9#2Mc@bm<XsBdkK0wiKaiQpOJY3vE#aB1=)zwO?!qOaMW#8QJm|yROD"
    "81g5oG?uhr>fQLX3z{89>>F_a}&;Ff=@L2V|=fh-%Bw~Q@Z5_Q=h^aHm^9*qU05hPKTi9!yc~fsOR%{ai2^D?Q&*+_hK-it=CFTcASGtaAC($RXQDh"
    "{;bWadb)DKySrlxHyL0AhaIwTZI7UV59MSL*?6o~ReU1TcB|jl@SuJ9HsasNZ|ADuJq}`DE+NE(SS^azIF96nAwnF!WbaYzakN?SRlc}@4`1j9OQ-!"
    "|c252H5wb#Pb(kL?K9H=M%ZZ8=jGF9u%Ap^0FEK;I#i@q%14X;LQ)(hq>dE@B*ykgt?W9McK{o(2RQNWg?3QL+<|-;6r9&HVJET6{4sP30<)aLk9G*"
    ">x<-1Nbe0f?ftffnlYZ){kwE5i^BK<Flo%K&aA0>_Qm9sbzFPWJP^~*1nnuHr;4(9d!dk%^gV+D85ibvhG>7KUd%`1ehY46`FwHnM<_6Zkf>`3g>0l"
    "A$v#6Il$fQE`g7qapVe~4u00p@~7*1}<L(3$LZl$+ej<_DmmlAX<<FZ9zEi<5bNdz%@Vf!gn%I2LXr?agO!Ec1(p<<vj@Nv$cHO*R9_v9KS!+2963w"
    "JN8N8Qq!n8ILdD^&*c(s;I%;Rz+C(Oo;A>4@wz)zFX4mae$v>Its}m*_hxJ&eKP`YE8zk$2KZL+<{Aj{6w0yPXndZvTOM+H4ba5;*Qn)ZC05r@nZzS"
    "bhYyD#?2@D{68)dZrGABqaa<p-@%Y^&ncKtzy2E1oj!j5D&{#Z_=-CFm4Y)hH3_C%$z5X1H{D)RxFo?>Eq?KZnscd8IEC&C+sug#FxfHVLj)of@|<N"
    "h8Hn5GLs~i*`tRPstF2a~aN`Aik>CtgIUe_Yy28++Ti5t?>sVgQAKIY$=q%nu1(4+xj=giz#+po+Ko>8cX+Rr}Kka)TKh|mv`@zm+zvsWfB}@iBg;B"
    "6RsERIc)b=<QBqK&Y;1azvMs+cUZLe49pyFY2az9d>GKFhfud)T9vs=u4>Yy7<2Hvragbq}I=wTCsR_fxaQo1`&6Zv=@E;-9jHIENS2FZAM7EFLO)M"
    "^$?c+afEX=K6`7@LD-AQ98miK7>|RIUnrI~k8;LAGQ@Lp$jDgMn1#gIElTD&)wr%GBGWPz^EHOV;5~)rr^-V~#UeQOuXegYRHt^A{3E5kJ6M0uEXH("
    "chP<{>OiWrTWiVx%wN*)s_F#Pd}BkpMP$b8ef0?^;am23s+a~P`*LAI#%!xlq*61@y8#(K*>G$6Uvof|M0^PrN)mx-U`P3{XNCYS2SM*zG_a;|M^e+"
    "`1adx(ahIZuTZY8q7NTFl<?gUc(B{;_!IQ?5LZ_-6#n(t##@vt!NMn|D7gpt<nBs9MEa`Kc>Vg}QqRv`mwPE#c#k%UkfS~n;n}#I3)=sXtLiT(SAy}"
    "^zy4LwfBLB}=y=R;x<$FVx<TPz&-;NW`YW2!LVo=^iiBq^9GBN9xvE%_g7f|N-<KLc{IFxObGy6(#}<ypV_l*~S>gm^S64BlE9kFZ&jkZ+jQ-mdUu4"
    "Iwh(CL5gU-W4R;ZQY>hhVa1c%zd2F=CLSup<j&#s_9>J{GZ{^}}(UX}FkzUv7Fgu}0!y%mi)|9Y(8JqjAf=+VR6gFVXQn7@5{U(z8;GS4Mm-e4*hj8"
    "C7?IND$Z$@D5hZ%U2*zEjdM^4wLj31uF03Mg_tXEhV7<#I`4DIFj1{}Zs9G%Phx>!qHby>2E%8+&)3KWopbx<kQRq3446#TP@tz+>)PHq}U>>H7zAp"
    "P=<k$O^sr{Kn6!nxjB>A<t6d_I6*wN?t-28nSRyUL`5v4fkaY<G~7Y9FIT3!o5Msy)KzBh#l&~GB`e9gT%6WwyHBtJX#;Y{N|g9V8A%BG>%j4Y&!F="
    "0*?50cmXYcfdDqOeqAJIpI{M}5QIehqyB$X*hb_WJxY~V2hYq>CMz4VI-5~!;j%F5xx&8Z_$xag!Tj#K?*!v-e}lF|?{87AcyeB?Pz00h?w4PF$-~W"
    "){VIm3Dd`w@0Xx1+{?9xfyx32%d#(+xPq5H1tHrqia4^!P#&)~;9gYPr@g?TRr%#{G+Q_WW^w;L#HOen__v6Qpg7MvVYr%j%vMI>i1WA@FJ${0%sDK"
    "Ur*_oy0fvQ-)wk~?nw%ZU#$>_f1Cj9@M!mp7Fw#f{$rDoxr%gTkU&PI?YCx_0z*QI6(hegou1^w@Thl9jpa^k$Cm5rdF|NQezXke(>J&_JV;V^mv6b"
    "_aF3P&(|7$|C-N9Js#S>f1bpIKW0JUlOvslDh@^?&=fNr_&Qoj+G~6|x`v_S-SLJC2*!sk76gjFDf+%7ET-kB$%U+DkN!3QCv~H)ZTx`>Z*~1qgDfX"
    "aj9>8<`ai(T0Gp*cz7b)d_9x5$`^7uzfayJSzmi_?&D>{yqSdk^ru6KO0P(3GrCf=j+wk#L0pQ3noLrZTVBd!054XSm8JW;w&gS%#RmMjkBt_p~IMC"
    "1n6|Rb7uZa8a+_q1dh}64_k-(Z$06J5d"
)
RATE = Fraction("2.99222")
CUTOFF = 188
W = 18
CHUNK = 131072
start = time.monotonic()


def tick(*args):
    print(*args, round(time.monotonic() - start, 2), file=sys.stderr, flush=True)


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def parts(n, size=CHUNK, first=0):
    for i in range(first, n, size):
        yield slice(i, min(n, i + size))


def cost_table():
    original = np.frombuffer(zlib.decompress(base64.b85decode(SCORES)), np.uint8).reshape(
        17, 625, 5
    )
    where = [min(i, 8) if i <= W // 2 else max(8, 17 - W + i) for i in range(W)]
    return original[where].astype(np.int16)


def initial(limit):
    table = cost_table()
    delta = [0, 0, 1, 0, -1]
    lookup = (np.arange(625, dtype=np.int16)[:, None] * 5 + np.arange(5, dtype=np.int16)) % 625
    best = np.full((W + 1, W + 2, 625), 4000, np.int16)
    best[W, 0] = 0
    for j in reversed(range(W)):
        for h in range(j + 1):
            for d in range(5 if h else 3):
                rem = table[j, :, d] + best[j + 1, h + delta[d], lookup[:, d]]
                best[j, h] = np.minimum(best[j, h], rem)
    # Allocate the candidate list by generation. The cap is only a
    # storage guard. The eventual proof is independent of catalogue size.
    capacity = 48000000
    keys = np.zeros(1, np.uint64)
    state = np.zeros(1, np.int16)
    budget = np.array([limit], np.int16)
    total = 1
    for j in range(W):
        if j < 8:
            size = 5 * total
        else:
            size = capacity
        out = np.empty(size, np.uint64)
        if j < W - 1:
            counts = np.empty(size, np.int16)
            left = np.empty(size, np.int16)
        pen = table[j].T
        stop = 0
        for sl in parts(total):
            z = state[sl]
            count = z // 625
            context = z % 625
            for d in range(5):
                u = count + delta[d]
                v = lookup[context, d]
                b = budget[sl] - pen[d, context]
                good = b >= best[j + 1, u, v]
                if d >= 3:
                    good &= count > 0
                start = stop
                stop += int(good.sum())
                check(stop <= size, "initial capacity")
                out[start:stop] = keys[sl][good] + (d << (3 * j))
                if j < W - 1:
                    counts[start:stop] = 625 * u[good] + v[good]
                    left[start:stop] = b[good]
        del z
        keys = out
        if j < W - 1:
            state = counts
            budget = left
        total = stop
    del state, budget, counts, left
    code = np.arange(1 << W, dtype=np.uint64)
    singles = np.zeros_like(code)
    for j in range(W):
        singles |= ((code >> j) & 1) << (3 * j)
    check(total + len(code) <= capacity, "singleton capacity")
    keys[total : total + len(code)] = singles
    keys.resize(total + len(code), refcheck=False)
    keys.sort()
    return compact_union(keys)


def symbol(x, j):
    return (x >> (3 * j)) & 7


def edit(x, j, v):
    return x ^ ((symbol(x, j) ^ v) << (3 * j))


def extend(keys):
    # Positions refer to the unshifted word until the final shift.
    first = keys & 7
    last = keys >> (3 * (W - 1))
    plain = keys.copy()
    joint = keys.copy()
    ends = np.full(len(keys), W - 1, np.uint64)
    active = np.flatnonzero(first == 2)
    if len(active):
        orig = keys[active]
        depth = np.ones(len(orig), np.int8)
        op = np.zeros(len(orig), np.uint8)
        other = op.copy()
        end = op.copy()
        for j in range(1, W):
            d = symbol(orig, j).astype(np.uint8)
            eligible = (depth == 1) & (d >= 3) & (end == 0)
            other[eligible & (other == 0)] = j
            end[eligible & (d == 4)] = j
            op[(depth == 0) & (d == 2)] = j
            depth += d == 2
            depth -= d == 4
        check((end > 0).all() and (other > 0).all(), "no matching endpoint")
        end = end.astype(np.uint64)
        x = edit(
            orig,
            other.astype(np.uint64),
            np.where(end == other, 1, 2).astype(np.uint64),
        )
        plain[active] = x
        l = last[active]
        merge = np.flatnonzero((l != 0) & (end != W - 1))
        e = end[merge]
        h = np.where(l[merge] == 1, W - 1, op[merge]).astype(np.uint64)
        check(np.all(e < h), "crossing blocks")
        z = x[merge]
        z = edit(z, e, np.where(symbol(z, e) == 1, 2, 3).astype(np.uint64))
        z = edit(z, h, np.where(symbol(z, h) == 1, 4, 3).astype(np.uint64))
        x[merge] = z
        joint[active] = x
        ends[active] = np.where(l == 0, end, W - 1)
    live = (first == 2) | (last > 0)
    append = 1 << (3 * (W - 1))
    joined = edit(joint, ends, np.where(symbol(joint, ends) == 1, 2, 3).astype(np.uint64))
    return (
        np.where(first == 1, 0, plain >> 3),
        np.where(first == 1, 0, (plain >> 3) + append),
        np.where(live, joint >> 3, 0),
        np.where(live, (joined >> 3) + 4 * append, (joint >> 3) + append),
    )


def state_space(limit):
    """Include every one-step output. Compact the sorted union in place."""
    init = initial(limit)
    n = len(init)
    tick("catalogue", n)
    buf = init
    buf.resize(15 * n // 4, refcheck=False)
    head = n
    for sl in parts(n, first=1):
        out = extend(buf[:n][sl])
        for j, x in enumerate(out):
            take = x != 0
            if j >= 2:
                take &= x != out[j - 2]
            insert = x[take]
            check(head + len(insert) <= len(buf), "catalogue workspace")
            buf[head : head + len(insert)] = insert
            head += len(insert)
    del out, x, take, insert
    tick("union before sorting", head, head / n)
    buf.resize(head, refcheck=False)
    buf.sort()
    return compact_union(buf)


def compact_union(buf):
    head = 1
    for sl in parts(len(buf), 524288, first=1):
        new = buf[sl][buf[sl] != buf[sl.start - 1 : sl.stop - 1]]
        buf[head : head + len(new)] = new
        head += len(new)
    buf.resize(head, refcheck=False)
    tick("space", head)
    return buf


def find(keys, trial):
    idx = np.searchsorted(keys, trial)
    np.minimum(idx, len(keys) - 1, out=idx)
    return np.where(keys[idx] == trial, idx, 0).astype(np.int32)


def power(g, seed, cuts, v, z, steps):
    """One sweep sums over all gaps with B vacant, including A-only decisions."""
    spans = [
        slice(i, min(i + CHUNK, hi)) for lo, hi in pairwise(cuts) for i in range(lo, hi, CHUNK)
    ]
    y = v.copy()
    for i in range(steps):
        for sl in spans:
            a = y[sl]
            a[:] = v[g[3, sl]]
            a *= z
            a += y[g[2, sl]]
            a += v[g[1, sl]]
            a *= z
            a += y[g[0, sl]]
        if (i + 1) % 12 == 0 or i + 1 == steps:
            scale = float(y[seed])
            check(0 < scale < 1e30, "trial weights")
            y /= scale
        v, y = y, v
    tick("sweeps", steps)
    return v


def graph0(keys):
    check(keys[0] == 0 and len(keys) < 2**31, "range")
    seed = int(find(keys, np.array([1 << (3 * (W - 1))], np.uint64))[0])
    check(seed > 0, "seed")
    tick("seed", seed)
    n = len(keys)
    g = np.zeros((4, n), np.int32)
    missing = 0
    for sl in parts(n, 65536, first=1):
        for j, k in enumerate(extend(keys[sl])):
            out = find(keys, k)
            missing += np.count_nonzero((k != 0) & (out == 0))
            g[j, sl] = out
    tick("exact", missing)
    return g, seed


def project(query, keys, value):
    # Remove a single contact from a multiply represented block,
    # optionally retaining that contact as a singleton. Also allow
    # forgetting every link, leaving the entire occupancy mask.
    n = len(query)
    chosen = np.zeros(n, np.int32)
    unit = ((1 << (3 * W)) - 1) // 7
    single = (query | (query >> 1) | (query >> 2)) & unit
    chosen[:] = find(keys, single)
    quality = value[chosen]

    def offer(ix, k, j):
        for cand in (k, k | (1 << (3 * j))):
            candidate = find(keys, cand)
            better = value[candidate] > quality[ix]
            selected = ix[better]
            chosen[selected] = candidate[better]
            quality[selected] = value[candidate[better]]

    # Collect the last contact at every depth. When a link closes,
    # either endpoint may be an end of the entire component.
    stack = np.zeros(n, np.uint64)
    for j in range(W):
        d = symbol(query, j).astype(np.uint8)
        ix = np.flatnonzero(d >= 3)
        if len(ix):
            w = query[ix]
            last = stack[ix] & 31
            a = symbol(w, last)
            b = d[ix]
            check(((a == 2) | (a == 3)).all(), "link")
            prev = np.flatnonzero(a == 2)
            if len(prev):
                block = edit(w[prev], last[prev], np.uint64(0))
                block = edit(block, j, np.where(b[prev] == 3, np.uint64(2), np.uint64(1)))
                # The first endpoint can be in a different position in each row.
                offer(ix[prev], block, last[prev])
            middle = np.flatnonzero(b == 3)
            if len(middle):
                offer(ix[middle], edit(w[middle], j, np.uint64(0)), j)
            end = np.flatnonzero(b == 4)
            if len(end):
                block = edit(w[end], last[end], np.where(a[end] == 2, np.uint64(1), np.uint64(4)))
                offer(ix[end], edit(block, j, np.uint64(0)), j)
        stack = np.where(
            d == 2,
            (stack << 5) | j,
            np.where(
                d == 3,
                (stack & np.uint64(2**64 - 32)) | j,
                np.where(d == 4, stack >> 5, stack),
            ),
        )
    return chosen


def adapt(g, keys, rank):
    """Coalesce missing words across all choices before looking for weakenings."""
    n = len(keys)
    total = unique = 0
    for sl in parts(n, 65536, first=1):
        if sl.start % 6291456 == 1:
            tick("project", sl.start)
        dst = g[:, sl]
        raw = np.array(extend(keys[sl]))
        missing = (dst == 0) & (raw != 0)
        if not missing.any():
            continue
        words, inv = np.unique(raw[missing], return_inverse=True)
        total += len(inv)
        unique += len(words)
        sol = np.empty(len(words), np.int32)
        for block in parts(len(words)):
            sol[block] = project(words[block], keys, rank)
        proposed = sol[inv]
        dst[missing] = proposed
    tick("projected", total, "separate searches", unique)


def literal(keys):
    # Reconstruct the blocks from the stack notation. A label is the
    # position of the first member of the block, numbered from one.
    check(np.all(keys < (1 << (3 * W))), "padding")
    digits = np.zeros((W, len(keys)), np.uint8)
    dep = np.zeros(len(keys), np.int8)
    stack = np.zeros(len(keys), np.uint64)
    active = np.zeros(len(keys), np.uint32)
    ok = np.ones(len(keys), bool)
    for i in range(W):
        d = ((keys >> (3 * i)) & 7).astype(np.uint8)
        ok &= (d <= 4) & ((d < 3) | (dep > 0))
        col = np.where(d < 3, (i + 1) * (d > 0), stack & 31).astype(np.uint8)
        digits[i] = col
        active |= np.uint32(1) << col.astype(np.uint32)
        dep += d == 2
        dep -= d == 4
        ok &= dep <= W // 2
        stack = np.where(d == 2, (stack << 5) | (i + 1), np.where(d == 4, stack >> 5, stack))
    check(np.all(ok) & np.all(dep == 0), "malformed contact word")
    return digits, active & np.uint32(0xFFFFFFFE)


def audit(keys, g, seed):
    # This pass is independent of the generation and weakening of words.
    n = len(keys)
    check(
        W == 18 and keys.dtype == np.uint64 and g.dtype == np.int32 and g.shape == (4, n),
        "format",
    )
    check(
        0 < seed < n
        and keys[seed] == 1 << (3 * (W - 1))
        and keys[0] == 0
        and not g[:, 0].any()
        and 0 <= g.min()
        and g.max() < n,
        "seed and range",
    )
    fresh = W + 1
    for sl in parts(n, 32768, 1):
        check(np.all(keys[sl] > keys[sl.start - 1 : sl.stop - 1]), "unsorted")
        if sl.start % 6291456 == 1:
            tick("audit", sl.start)
        src, before = literal(keys[sl])
        first = src[0]
        last = src[-1]
        joined = src[1:].copy()
        for row in joined:
            row[((row == first) | (row == last)) & (row != 0)] = fresh
        merged = before & ~(
            (np.uint32(1) << first.astype(np.uint32)) | (np.uint32(1) << last.astype(np.uint32))
        )
        merged |= 1 << fresh
        for choice in range(4):
            target = keys[g[choice, sl]]
            live = target != 0
            required = merged if choice >= 2 else before
            if choice & 1:
                required = required | (1 << fresh)
            out = joined if choice >= 2 else src[1:]
            stack = np.zeros(len(target), np.uint64)
            observed = np.zeros(len(target), np.uint32)
            ok = np.ones(len(target), bool)
            for i in range(W):
                d = ((target >> (3 * i)) & 7).astype(np.uint8)
                if i == W - 1:
                    label = np.full(len(d), fresh if choice & 1 else 0, np.uint8)
                else:
                    label = out[i]
                ok &= ((d == 0) | (label != 0)) & ((d < 3) | ((stack & 31) == label))
                observed |= (d != 0).astype(np.uint32) << label.astype(np.uint32)
                stack = np.where(d == 2, (stack << 5) | label, np.where(d == 4, stack >> 5, stack))
            check(np.all(ok & (~live | (required == observed))), "invalid weakening")
    tick("all contacts checked")


def verify(g, x, seed, endpoint, cuts):
    """Certify K x >= x in ascending bands, where K = (I-E)^(-1) D."""
    n = g.shape[1]
    check(x.dtype == np.float32 and x.shape == (n,), "weight format")
    raw = x.view(np.uint32)
    check(raw[0] == 0 and raw[seed] > 0 and int(raw.max()) < (255 << 23), "weights")
    check(
        cuts.shape == (W + 1,)
        and cuts.dtype.kind in "iu"
        and cuts[0] == 1
        and cuts[-1] == n
        and (cuts[1:] >= cuts[:-1]).all(),
        "bands",
    )
    p, q = endpoint.numerator, endpoint.denominator
    # Each aligned term is below 2^40. Even the sum of three, times q,
    # is < 2^64. Shifts by +5 or more are underestimated if necessary.
    check(0 < q < p and (4 << 40) * p < (1 << 64), "coefficient range")
    margin = np.zeros(n, np.uint32)
    unit = np.uint64(10)

    def parts_of(ids):
        bits = raw[ids]
        e = (bits >> 23).astype(np.int16)
        m = (bits & 0x7FFFFF) | ((e != 0).astype(np.uint32) << 23)
        return m.astype(np.uint64) << unit, np.maximum(e, 1)

    for lo, hi in pairwise(cuts):
        for i in range(lo, hi, CHUNK):
            sl = slice(i, min(i + CHUNK, hi))
            check(
                np.all(g[0, sl] < lo) and np.all(g[2, sl] < lo),
                "a move without the new B site did not descend",
            )
            target, scale = parts_of(sl)

            def term(col, scale=scale, sl=sl):
                ix = g[col, sl]
                value, exponent = parts_of(ix)
                if col in (0, 2):
                    value += margin[ix]
                delta = exponent - scale
                right = np.clip(-delta, 0, 35).astype(np.uint64)
                left = np.clip(delta, 0, 5).astype(np.uint64)
                return (value >> right) << left

            acc = term(3) * q // p
            acc += term(1)
            acc += term(2)
            acc = acc * q // p
            acc += term(0)
            check(np.all(acc >= target), "insufficient lower weight")
            margin[sl] = np.minimum(acc - target, np.uint64(2**32 - 1))
    tick("integer rows verified", n - 1)


def trim(keys, g, seed, reps):
    """Remove vertices with no surviving exact predecessors except seed and sink.
    During this pass use one spare byte per contact word for scratch storage."""
    n = len(keys)
    check(keys.dtype == np.uint64 and int(keys[-1]) < 1 << 56, "packed keys")
    check(1 <= reps <= 8, "passes")
    pos = 7 if sys.byteorder == "little" else 0
    flags = keys.view(np.uint8)[pos::8]
    for k in range(reps):
        bit = 1 << k
        for sl in parts(n):
            sel = (flags[sl] & (bit >> 1)) != 0 if k else slice(None)
            for col in range(4):
                # The same OR is performed on every occurrence of a target.
                idx = g[col, sl][sel]
                flags[idx] |= bit
        flags[0] |= bit
        flags[seed] |= bit
    count = 0
    base = np.empty((n + 127) // 128, np.int32)
    for sl in parts(n, 1 << 18):
        keep = (flags[sl] & bit) != 0
        rank = np.cumsum(keep, dtype=np.int32)
        offset = rank[::128] - keep[::128]
        base[sl.start >> 7 : (sl.stop + 127) >> 7] = count + offset
        local = rank - np.repeat(offset, 128)[: len(rank)]
        flags[sl] = local * keep
        count += int(rank[-1])
    seed = int(base[seed >> 7]) + int(flags[seed]) - 1
    top = 0
    for sl in parts(n):
        sel = flags[sl] > 0
        stop = top + int(sel.sum())
        for col in range(4):
            x = g[col, sl][sel]
            loc = flags[x]
            g[col, top:stop] = np.where(loc > 0, base[x >> 7] + loc - 1, 0)
        top = stop
    check(top == count, "count")
    top = 0
    for sl in parts(n):
        live = keys[sl][flags[sl] > 0] & ((1 << 56) - 1)
        keys[top : top + len(live)] = live
        top += len(live)
    check(top == count, "filter")
    del flags, base
    keys.resize(top, refcheck=False)
    for col in range(1, 4):
        for sl in parts(top):
            start = col * top + sl.start
            g.reshape(-1)[start : start + (sl.stop - sl.start)] = g[col, sl].copy()
    g.resize((4, top), refcheck=False)
    tick("compact", n, top, seed)
    return seed


def shrink(keys):
    """Store only the low 32 bits per word while iterating on the first graph."""
    n = len(keys)
    starts = []
    high = []
    for sl in parts(n):
        x = keys[sl] >> 32
        j = np.flatnonzero(x[1:] != x[:-1]) + 1
        ix = np.concatenate(([0], j))
        starts.append(sl.start + ix)
        high.append(x[ix])
        keys.view(np.uint32)[sl] = keys[sl].astype(np.uint32)
    keys.resize((n + 1) // 2, refcheck=False)
    return np.concatenate(starts), np.concatenate(high)


def restore(keys, n, starts, high):
    keys.resize(n, refcheck=False)
    for sl in reversed(list(parts(n))):
        lo = keys.view(np.uint32)[sl].astype(np.uint64)
        pos = np.searchsorted(starts, np.arange(sl.start, sl.stop), side="right") - 1
        keys[sl] = lo | (high[pos] << 32)


def report(name, array):
    # For independent comparisons only. No fingerprint is trusted.
    digest = hashlib.sha256(memoryview(array).cast("B")).hexdigest()
    tick(name, digest)


def lower():
    keys = state_space(CUTOFF)
    g, seed = graph0(keys)
    seed = trim(keys, g, seed, 8)
    n = len(keys)
    thresholds = np.array([1 << (3 * j) for j in range(W)], dtype=np.uint64)
    cuts = np.append(np.searchsorted(keys, thresholds), n)
    data = shrink(keys)
    tick("shrink", n, len(data[0]))
    v = np.ones(n, np.float32)
    v[0] = 0
    v = power(g, seed, cuts, v, np.float32(1 / 2.9905), 38)
    restore(keys, n, *data)
    tick("restored", len(keys))
    adapt(g, keys, v)
    audit(keys, g, seed)
    report("keys", keys)
    report("graph", g)
    del keys
    v = power(g, seed, cuts, v, np.float32(1 / RATE), 132)
    verify(g, v, seed, RATE, cuts)
    report("weights", v)
    tick("peak RSS in KiB on Linux", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    return RATE


if __name__ == "__main__":
    print(json.dumps({"interval": [str(lower()), "3.6108"]}))
