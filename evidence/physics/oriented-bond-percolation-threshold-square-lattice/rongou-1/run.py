"""A three-step sign certificate for oriented bonds on the square lattice.

The two-level channel, kernel form, cone and starting parameters are from
TheMemeticist (#273163) and Ajaypal260 (#286076) in lefttosolve2/open-math-agents,
Apache 2.0. The proof, modifications and arithmetic scales are in README.md.
"""

import base64
import json
import struct
import sys
import zlib
from fractions import Fraction
from functools import cache

P = Fraction("0.64992")
DEPTH, LEFT, RIGHT = 3, 6, 1
RD, D = 1 << 28, 1 << 48
S = RD * D
H = P.denominator**2
B, M = H**2, H**5
R = (103869650, 126196919, 128546493, 133056203, 134440867, 134246035, 134217728)
W = (RD, 140227421, 397391537, 648742691, 908977685, 1179441019, 1447634723)
TAIL = (165852850683904, 9390874689536, 568328192)
J = [
    -903872512,
    -89156222976,
    886477684736,
    6798726660096,
    8537663078400,
    -969442066432,
    -8393759653888,
    -5657311838208,
    -1053076488192,
    -57424216064,
    -11212423168,
]
CORE = [
    [
        [0, 0, 0, 0, 0, 0],
        [0, 185389454617844, 8750939446481, 1956419469312, 316232695808, 0],
        [0, 8750939446481, 184062335351396, -187565080576, 156704440320, 95320801280],
        [0, 1956419469312, -187565080576, 169273283575808, 10200849317888, 19150143488],
        [0, 316232695808, 156704440320, 10200849317888, 165381839781888, 9435667759104],
        [0, 0, 95320801280, 19150143488, 9435667759104, 165761740963840],
    ],
    [
        [78567161422571, 371133481091, 547287, 190310, 0, 0],
        [371133481091, 166882840899784, 8703204349054, 3225874295642, 44215304192, 0],
        [
            547287,
            8703204349054,
            163627775435101,
            7316618712953,
            796004450304,
            205111951360,
        ],
        [
            190310,
            3225874295642,
            7316618712953,
            166291417229295,
            9037631455232,
            -15146680320,
        ],
        [0, 44215304192, 796004450304, 9037631455232, 166318499168256, 9468630794240],
        [0, 0, 205111951360, -15146680320, 9468630794240, 165823922569216],
    ],
    [
        [197190135172938, 15784879020912, 478318244927, 175109376715, 0, 0],
        [15784879020912, 144835908656897, 3328018086821, 510742907467, 32926334976, 0],
        [
            478318244927,
            3328018086821,
            165610334862878,
            7223698928292,
            44550848512,
            1483735040,
        ],
        [
            175109376715,
            510742907467,
            7223698928292,
            166692393813145,
            9413961187328,
            -92274688,
        ],
        [0, 32926334976, 44550848512, 9413961187328, 166225137106944, 9403681996800],
        [0, 0, 1483735040, -92274688, 9403681996800, 165828638015488],
    ],
    [
        [210171774484143, 16215526967680, 1852182188892, 62085472533, 0, 0],
        [16215526967680, 141450796419223, 6194188910536, 782243790311, 74811703296, 0],
        [
            1852182188892,
            6194188910536,
            159150754294039,
            10523488264610,
            -21795700736,
            1350565888,
        ],
        [
            62085472533,
            782243790311,
            10523488264610,
            164403402758880,
            9472959315968,
            11946426368,
        ],
        [0, 74811703296, -21795700736, 9472959315968, 166336945717248, 9402503397376],
        [0, 0, 1350565888, 11946426368, 9402503397376, 165832783036416],
    ],
    [
        [44746328521741, 72565038692, 39793591181, 14568180529, 0, 0],
        [72565038692, 171812265183729, 9415576360028, 3372498623931, 4996464640, 0],
        [
            39793591181,
            9415576360028,
            165120574695225,
            6457384209132,
            1691460042752,
            232783872,
        ],
        [
            14568180529,
            3372498623931,
            6457384209132,
            167089064860141,
            8774831046656,
            208192667648,
        ],
        [0, 4996464640, 1691460042752, 8774831046656, 166081458077696, 9474874015744],
        [0, 0, 232783872, 208192667648, 9474874015744, 165756963651584],
    ],
    [
        [108257229719642, 3540245903538, 1109100078058, 190310, 0, 0],
        [3540245903538, 156377554474039, 14861992319547, 2661781412902, 32800505856, 0],
        [
            1109100078058,
            14861992319547,
            148287302381588,
            14392473602657,
            983396515840,
            27891073024,
        ],
        [
            190310,
            2661781412902,
            14392473602657,
            163043417989089,
            8996088971264,
            57140051968,
        ],
        [0, 32800505856, 983396515840, 8996088971264, 166442635886592, 9481949806592],
        [0, 0, 27891073024, 57140051968, 9481949806592, 165746104598528],
    ],
    [
        [201311237049653, 14376235897549, 2505124402598, 67385270804, 0, 0],
        [14376235897549, 144071541625541, 5721093892887, 1140862696152, 41526755328, 0],
        [
            2505124402598,
            5721093892887,
            158194128908055,
            10953175966986,
            150940418048,
            4991221760,
        ],
        [
            67385270804,
            1140862696152,
            10953175966986,
            164012805162832,
            9702044860416,
            19604176896,
        ],
        [0, 41526755328, 150940418048, 9702044860416, 166078356389888, 9441928806400],
        [0, 0, 4991221760, 19604176896, 9441928806400, 165797800443904],
    ],
    [
        [211300302962657, 15317887443016, 3944119123381, 190310, 0, 0],
        [15317887443016, 141720039087242, 8391935560405, 1543852576803, 9907994624, 0],
        [
            3944119123381,
            8391935560405,
            154174368959551,
            13260409105613,
            2420113408,
            1485832192,
        ],
        [
            190310,
            1543852576803,
            13260409105613,
            162230785495375,
            10045834133504,
            200278016,
        ],
        [0, 9907994624, 2420113408, 10045834133504, 166016908787712, 9437430415360],
        [0, 0, 1485832192, 200278016, 9437430415360, 165802667933696],
    ],
]


def check(condition, location):
    if not condition:
        raise ArithmeticError(location)


def w(i):
    return W[i] if i < 7 else RD * i - 162978213


def kernel(e, i, j):
    if min(i, j) < 0:
        return 0
    if max(i, j) < 6:
        return CORE[e][i][j]
    d = abs(i - j)
    return TAIL[d] if d < 3 else 0


def entry(e, i, j):
    """S times the operator I - L K_e."""
    a, b = R[min(i, 6)], R[min(i + 1, 6)]
    return (
        S * (i == j)
        - (a + b) * kernel(e, i, j)
        + a * kernel(e, i - 1, j)
        + b * kernel(e, i + 1, j)
    )


@cache
def stencil(e, i):
    return tuple((j, v) for j in range(max(0, i - 6), i + 7) if (v := entry(e, i, j)))


def extend(row, e):
    """Multiply a finite row on the right by S A_e, without truncation."""
    n = len(row)
    result = [0] * max(n + 3, 9)
    for i, a in enumerate(row):
        if a:
            for j, b in stencil(e, i):
                result[j] += a * b
    return result


def validate_operators():
    check(0 < P < 1 and min(R) > 0 and min(map(w, range(1, 8))) > 0, "parameters")
    check(not any(CORE[0][0]), "empty word")
    for e in range(8):
        k = CORE[e]
        check(k == [list(c) for c in zip(*k, strict=True)], "symmetric kernel")
        check(all(a >= 0 for a in k[0]), "boundary")
        # Check the two types of generator. Rays longer than 16 agree here.
        for t in range(17):
            v = [int(t == 0)] + [w(j) if j <= t else 0 for j in range(1, 17)]
            y = [sum(a * v[j] for j, a in stencil(e, i)) for i in range(11)]
            check(min(y) >= 0, ("cone", e, t))
            for i in range(1, 10):
                check(y[i] * w(i + 1) >= y[i + 1] * w(i), ("ratios", e, t, i))
    c = {d: entry(0, 10, 10 + d) for d in range(-3, 4)}
    check(sum(c.values()) == S and min(c.values()) >= 0, "tail")
    for t, coeff in c.items():
        check(coeff == c[-t], "bulk symmetry")
        check(
            coeff * w(10 + t) * w(11)
            + RD**2 * sum(d * cv for d, cv in c.items() if d < t)
            >= 0,
            ("moving cut", t),
        )
    # The last column starts at o. Here it is simpler to propagate from
    # the left using 1^T A_e = 1^T - r_0 o^T K_e.
    loss = [0] * 6
    for h, e in enumerate((1, 2, 4)):
        loss = extend(loss, e)
        for j in range(6):
            loss[j] += S**h * R[0] * CORE[e][0][j]
    check(3 * loss[0] > S**3 and loss[0] <= S**3, "singleton")
    print("Survival lower bound", Fraction(loss[0], S**3), file=sys.stderr)


def channel():
    """Integer tables for the two successive updates and the joint state."""
    n, d = P.numerator, P.denominator

    def child(pair, bit):
        off = (d - n) ** pair.bit_count() * d ** (2 - pair.bit_count())
        return H - off if bit else off

    def edges(pair, s):
        for t in (0, 1):
            for b in (0, 1):
                new = (t << 2) | ((s & 1) << 1) | b
                e = ((s & 3) << 1) | b
                mass = child(pair, t) * child(((s >> 2) << 1) | t, b)
                if mass:
                    yield new, e, mass

    U = [[list(edges(ab, s)) for s in range(8)] for ab in range(4)]
    check(all(sum(q for _, _, q in row) == B for table in U for row in table), "U")
    # Marginal by summing over three first-generation wet bits.
    pi = [[0] * 8 for _ in range(16)]
    for u in range(16):
        for t in range(8):
            q = 1
            for j in range(3):
                q *= child((u >> j) & 3, (t >> j) & 1)
            for b in range(4):
                pi[u][4 * (t & 1) + b] += (
                    q * child(t >> 1, b >> 1) * child(t & 3, b & 1)
                )
        check(sum(pi[u]) == M, "pi")
    for z in range(32):
        row = [0] * 8
        for s, moves in enumerate(U[z & 3]):
            for f, _, q in moves:
                row[f] += pi[z >> 1][s] * q
        check(row == [B * q for q in pi[z & 15]], ("overlap", z))
    return U, pi


def zeros(width, height=12):
    return [[0] * width for _ in range(height)]


def accumulate(out, matrix, multiplier):
    for a, b in zip(out, matrix, strict=True):
        for j, v in enumerate(b):
            if v:
                a[j] += multiplier * v


def corners(U, pi):
    """Compute the 64 initial rows of eight residuals. Scale M D B^2 S^2."""
    it = iter(struct.iter_unpack("<6q", zlib.decompress(base64.b85decode(DATA))))
    C = []
    for z in range(32):
        line = []
        for s in range(8):
            c = zeros(18, 18)
            for i, row in enumerate(c):
                for j in range(max(0, i - 5), min(18, i + 6)):
                    row[j] = pi[z & 15][s] * J[5 + j - i]
                if i < 6:
                    for j, g in enumerate(next(it)):
                        row[j] += M * g
            line.append(c)
        C.append(line)
    check(next(it, None) is None, "length of witness")
    check(not any(C[0][0][0]) and not any(r[0] for r in C[0][0]), "endpoints")
    check(not any(any(r) for m in C[0][1:] for r in m), "vacuum states")
    for z in range(32):
        a = z >> 2

        def left(m, letter=a):
            # First twelve rows of S A_letter^T m.
            out = zeros(len(m[0]))
            for i, row in enumerate(m):
                for j, coef in stencil(letter, i):
                    if j < 12:
                        for k, v in enumerate(row):
                            if v:
                                out[j][k] += coef * v
            return out

        delta = [zeros(18, 6) for _ in range(8)]
        for s, moves in enumerate(U[z & 3]):
            for f, e, q in moves:
                mass = pi[z >> 1][s] * q
                for i, row in enumerate(delta[f]):
                    for j in range(6):
                        row[j] += mass * (CORE[e][i][j] - CORE[(z >> 1) & 7][i][j])
        mid = [left(m) for m in delta]
        for s, m in enumerate(mid):
            accumulate(m, C[z][s][:12], -S * B)
        for bit in (0, 1):
            u = 2 * z + bit
            line = []
            for c in C[u & 31]:
                line.append([[v * B**2 * S for v in row[:12]] for row in left(c)])
            for s, moves in enumerate(U[u & 3]):
                for f, e, q in moves:
                    accumulate(line[f], [extend(r, e)[:12] for r in mid[s]], q)
            yield u, line


def grow(word, line, depth, U):
    """Keep the hidden states together until all forward steps are made."""
    if not depth:
        yield word, line
        return
    n = len(line[0][0]) + 3
    parts = {
        (s, b): [extend(r, 2 * (s & 3) + b) for r in m]
        for s, m in enumerate(line)
        if any(map(any, m))
        for b in (0, 1)
    }
    for bit in (0, 1):
        u = word * 2 + bit
        out = [zeros(n) for _ in range(8)]
        for s, moves in enumerate(U[u & 3]):
            for t, e, q in moves:
                if (s, e & 1) in parts:
                    accumulate(out[t], parts[s, e & 1], q)
        yield from grow(u, out, depth - 1, U)


def left_ok(v, ab, remaining):
    if v[0] >= 0:
        run = 0
        for i in range(1, len(v)):
            run += w(i) * v[i]
            if run < 0:
                break
        else:
            return True
    return remaining > 0 and all(
        left_ok(extend(v, e), e >> 1, remaining - 1) for e in (ab, ab + 4)
    )


def all_rays(m, ab):
    # Columns are indexed by the endpoint of the right cone generator.
    if not left_ok([row[0] for row in m], ab, LEFT):
        return False
    v = [0] * 12
    for j in range(1, len(m[0])):
        weight = w(j)
        for i, row in enumerate(m):
            v[i] += row[j] * weight
        if not left_ok(v, ab, LEFT):
            return False
    return True


def right_ok(m, ab, cd, remaining):
    if all_rays(m, ab):
        return True
    return remaining > 0 and all(
        right_ok([extend(row, e) for row in m], ab, e & 3, remaining - 1)
        for e in (2 * cd, 2 * cd + 1)
    )


def main():
    validate_operators()
    U, pi = channel()
    count = 0
    for prefix, initial in corners(U, pi):
        for word, line in grow(prefix, initial, DEPTH, U):
            for state, m in enumerate(line):
                check(right_ok(m, prefix >> 4, state & 3, RIGHT), ("sign", word, state))
                count += 1
    check(count == 8 * (64 << DEPTH), "coverage")
    print(count, "word-state matrices checked", file=sys.stderr)
    print(json.dumps({"interval": ["0", str(P)]}))


# Signed little-endian int64, in order z, state, row, column.
DATA = (
    b"c-ri}c{o<l*EfErWJ)Sy15uGOi%^o1G$<63F;kj^NOPu0nI)0TDjJY7CK`lDD5b$vlA=UXq1?aoSzXV2eV@Oc-}~"
    b"45Ue}v{wsY=%_St*wHLtbTVX<@z-?H#GWpf%AwW`vbXmyo`=>A<>erk;`a8R2fr~Qk~X0asGzyCqIZO5*^{pYo@a"
    b"owQQPVImF8Bb~)#&t)^8|vTDB|-x!tG=Xuk~iM{xBd<BDs<hE+)J(TovOe6mfri@er^13{Uz@U{hjBjKDw{#SpWC"
    b";KToKga`Wwf>))Zy`uF$m@893Qzkh%K{{H>_KmB**oIIxy(_T+8m%GO3C5agkv+Kq&%EPHiPtBP7y!&=unZUG{=I"
    b"4Jz|Ab3QpN$wjrdBu0z?RV~#=Y=N&tdv&^-4B;WUdFyxaRjTZCrdZ8un71BVU`D{w7yN<)xYH1c7NMRhe<#wVnGh"
    b"!dzb&3|sp9KlGE$XK$#KFxUJZE!sm&+y7%(7o%>mUsYvsqBV8t<Qn;p{y$}+V#YJ=fSO?_)GCqgqn3DY?9|T+Xus"
    b"LCEMxyi|NMqXxqrL<@9*E={~dqF#9K@jfo>zhFO)KT<QeadbUCKgU+h(>!QAJ(y`2yA9k$_ZEczGNh|FI(#%5oQz"
    b"i{C)L)SZ`6(4*+KkYfEzA@KLC0*j*nYOzs`2*-)E!KQSJkvitU_rADb8TG{m%bSN&kLLdKQZAR;u-x9{?KX8Z}*J"
    b"3KGAbY0R!0Gstm_?>pm4+Lc9D7I||RuWlf>}Y98v|;5#`YYvxR2+L*<;Vz@tH*S&PKFN?;5J^ru1P%nuMn3pw|)P"
    b"es$@VVW6*3ph><92U8t;GPs;q%B|dFF*e+6Hkh%zd}!m`s?Ty>l97;XRA?wMTzu80w)&srFsqx5?TGi<lpj25&Cu"
    b"V6G(tno=f%55AMBK!4BG-*W~S{>;%bc+LpxOSNd2!Q8*2p3|bnw4bl^@s%?7+ghdWV4W!;8MnZ%6Yf3LXl2^`<Fz"
    b"gK!LI|uk90Gw)YG#a;!MBu;yrUQzNwn<d%!oyb9CDP)BZ_XGPjFqqqM9fVQ$NpiPoWg8@cp8GYxi%=2~Ms=kfWDF"
    b"ZNxbPoE#_JNw<$8Sr3VS)9*oC%db-(0A;=*|q=v{{8*$|D_H7h>>C1<DGRJ$_(NaaRu$HVXl)BU0bD@Hu2c1)4=<"
    b"mJ&sQ3ze+r#r;b6qOdHwB@ViX@G`l2<X)C|HJwyEAq{f#{roCm=_ni1oYK<%WIZKA0Y>$UNbY{9(Fw>5=c)1_=>n"
    b"5F|#m77^nCkNb{nwWk*gay}%Z?rQuQ9E{nUpI$%<o21Y&W1o`t@VBpbsA>w|?~Z=DW57*Q+cpbgg7sMWdlp+)VrJ"
    b"qSjB$w_1C&7j$)1W;y9&@1|Zjg7u7xGmF6QG4bV4v)Jv9b~N69^(*Qs!!p>%?+@O>{BnmZjX{9h<|~M=g8s%Qdwm"
    b"kqMo#g(fpN@ZS#!`Hy_<h7nRza0?354YEi%isXEykktBx-(=970-4sePXTiAy6n`Ifc6)^45izdpEOv|&)(Hwx2n"
    b"V>!H3*hm`x)%Po4dZ4NV%|PHN5m&GtwTbP?rNsBPj^lLzw#^)-7gBhaV~TYo;yE#c^&2-c>Z)1-V?e#ObGn^$oX4"
    b"!!{F;T$B$y+7YuXqFt6LTy@TlY=B3UZJU3R^n}zq?=i)cT^@5UdwEqWZ9C?p^8>i%gJ+YEw+0Q+g8*xjn@?qWcCv"
    b"Nv&!rXVxR-Xs>w666(fqtVAk&<WyWS1AEGX3;3+FXR0>%jLBA^0KV?XfkGD{iNq)39HISDn{jU*9*IZ9>~vRX(Q3"
    b"v>zh#1@<#-W?+B<`u&Jo8;1EbbS7h2?6wOJRB?ZS(h)+CAd_D%gG{@BmyZ+puhpMgQS`H^XMd;mz0Eu<WW~w5Z}E"
    b"PaiZ{HtKW|+$&0G5J%4D>QQzHm3+6uz+(dK99f;?E|Zgy~YvhA)L0qpGQ_5v+vMFYwSe}Zxp#hjT5@pU>Ud4V3*+"
    b"v<5T&z*6<r7Z%yI_~-k;{>l)T1NC(H^-RdbP?-4CU7k@NCkR;#_|?(%#T~WN($}KY5Q+s-kLs#Lm`if{P&$O1|0>"
    b"pc7$P{_Hv8Qg&a-|@qYt6&f3cbIixTh(u~dC+rRHECdewv<^jIVJjUJxd{{fQNne0@E<5j-8t_bF(H%RqV_$_11C"
    b"Clkg24dvIN9n<;K%wKT#aa*IDDgFmmIv+0CC9f+h4Cp^kC<80{e5ldD1lO<MUf5TyX8gX%F><z35p;Gxq;M|L>KR"
    b"pvSC+cz^77q`xH;37(4!HsHB!9gVseZ`i}sQx|x8>d8_;=K6?#@*X&Jmn6Ol#qY<T&UL{)zX@4(72|J>5dQ`{ZC3"
    b"H0JrPXX^ZcwG{K~_Er}hH@jyy1*1~~GhDq(r-Q<}XGJ~8d-5c?!-c*9WkX~6AGrJ*@_vulgfA&=KM&&Dup;~nO$x"
    b"c?)QyB!E2uqO5-_9O6VQa14LgQ?>>thZ4*;vM0etD`siYkH=cqCKbKOJ4VS&lG^2^<VvdzJKxx?LAT7IqR7F(HkA"
    b"q4H-aJ9J!F^%K$_<-uWB&(8OeqP|SZ-IlBYTTScmkd}CgmBJccR59qM!rQ{2ywYcHh0|1uJIbGaEe8-F%c=Wj{HE"
    b"KOGL7&!D@;*%4+OHO<jCBjh6hWV{op$gSCMX(rDhT+>afFitt%0(s(?QV3{jEbmO#AVncQxqQS48Ip;GbgR77zMU"
    b"9UuE0_`;i`sf6*23Jey&PQIqFs{;6THdrMD`j}(#aR==4XonKmCCl&4th;!wCArWH^SpdVZVl{kzLz)W0KTq6V|?"
    b"hpTh(*&A7<WXdVI$rJ}|dp_9N`W`P125n74Hji}vl2%oJgYUPLt<c>p{p+c^rp`gMF%68NXZ3*jSVSNFV>!T2VX_"
    b"x&(_#1jd!r>9PMxm$v{9?5L(fxJ9md+;*`l-tGk6nJ!lwe4>dB{zI6`ZuqWaDcpWO{o2h-}kNQ@cs$;wO^DU>-aM"
    b"if!DDuemY#hdqnF*#sSZ?RF^{xu;1vt&B1tya?hU-eKqEgKL1~Bfc{<LKdTCTUJ{>A5~xKx>0W&+@vjnr*JxFIo^"
    b"rY|fSm9_aUlpV??LNy0r)FQA~--djVFK4!}yYCM&dA@?=|Doj!eJRHCyelugX?lJB~B0R&>i{=+8Gz{C9v*?guV!"
    b"g`8D(++~mFm%My5;XU@xY@w?wGydGShUGTQ^<|k`k>`L9gMCx5pC^KY6oDV2o1K@ZfDeU!TNnm@y~$Sv2*1m3{Bq"
    b"bQ3#xK|fbY1^(AYJTX-{;CM*x53&lY_PJIASS{WRDcRrkKhVZVNr-BJcX51*_t1{_~a<Twqu?(k6Wz;!p5trzI<v"
    b"(grIz~#uRx%_y}LooR&<kbGKv_#kwUP&Sk^_jNNNY)ScKP;S)3%Im*kCP&Mr`Gja67+Y$fH`0QcW3%u!4HpCNFKt"
    b"zZeCoN1-zCM4p>L~YEaMsJ;r~7&?I7vzOJsIpQ{PSB8d;08Z8E%9N6(!51A)k)&lx$IdZ?Kl4;AlFKh-M%1qa<1>"
    b"gCgv&#~C#WRj}guB>JzQ3h;$x7A5t3XZ^&HD&A*mL~YM0mmPyb^8e@@#~`*pIINF~c~mSKNQ#{fi8Ii0|$4a|3#^"
    b"GtMOe%<LI!HxeJ>+ZZH^b?vwL;R<<T$a}XLdd36x2>Hc)^R|Hvv(~Je0(4+ath^Wv1pUEv$pdhAo;~>n=#1<6Ls{"
    b"^{I90A{^b5-NdWiRH=J~IK0R4PzmH_zfz_f9z0oO2-1|7_Eq`OxL`()vFz5{snE~>2tc=2`4Oj*+N&TY#B<IJ&-H"
    b"UfV6X*%;_UXyPMOXGdz<-2a6Z8wkFf%kQ)M%Dv9-Lv^WpkMSLZy|n9OX^*T{rdA*7u&;%)7^_OB0IamLzVn~Yn)2"
    b"(d}-5*JH%(XT(9GImx8`-$aUAxFEjz*58qin;0rOLE;<-rr65WP{jcdq5}%K7-kb^oUDfeP8hY2+LeC<|xff?7Gk"
    b"^d)9po)A54T?h_lR%pDisEQ7ua|x0~U93#Zm|8-OqwA@X_-sh70jrN^At_Gt<wh$m6+%Ps~!$zFv?uhIU!|{EvW7"
    b"*1Yuuw_p<i(pTJtH$Yslp9C)44?g=Q*lrKrr*?H}KH%=s@B9(#zWwnp{s^w!V}|*0tTZJ#c2}1F2JSZq4#4bX`NY"
    b"bnlHT0+7k~O3?;a9i+PuVyxd3R%gpw`up%<U&dJlleMcmy$j8ptB$v>^%FGm|7_nv8xewb0m?+p46s}SM@KAn)4;"
    b"2^ugzOfwr1BXq2gMOxa>VJnGVYl=3bkKo#=hbK+rb$=orLS1Wmo~Tq*ixJH#{+*lodepzhq@!am!Q>}IM50Lm~ot"
    b"g;9C7N66}xlv^IAy+FZMu0l?$wT+Q2<hwmQQGuU6Hj7bWB&%~KYztGmbNCq0Smy4!=eXw@M8*fG{YS}ge_g9Yzkp"
    b"AVAu^i!Pww2pOM=)~3gSl1X8NiNT5YCs4bvQS^#d?NB+{ys&uRot|A^llv$$%2<t1TXPK_~MK-=Bp4dS>|_CBRct"
    b"A@U?P)=kch=(w5xS0Myay0`EWW61OLJ0~G1dc`;X#J)f9I@f}6IZiGAM(k<*I{zB%=be_%Sm#qe*CxQ_Ua8X~@SU"
    b"M;E5h-fXUigJo&C3$Nn?H@st(l)VJ9|@8H2t8wbbtc9`ZX}i0-$4J>Eg`NKAMa!R<;$E`H~dsV8~1OY<w#0(Rs;8"
    b"TDIP-beCF>iC3QclhVGJ5Kt-Fo5kIDuKV57s~2QI|=z>BWYa^J`r<f<$TP;!Kt;%nt5TxxC1>vERoN9r#mq}h*#B"
    b")A&=mT^RGbw#^v@=6}+(YcYW=9rhmbUibo|(YjkbSac#`|;<XCMf$q<HGXaO%=!L~t-`dn90qA3aZ@pJtg#LL=KP"
    b"3V3>C2&o0ASDSGCTA?nP<Ke3*eo0eE|q_%#mLJzl)m$+<go`9qS(H0g)wX6JcL|pS36k2qPLi>nEO9S9dH%K7}DC"
    b"n-_SevcUZk_UZZRdO^T*&pEfPfZsse!q_zCpXzgq?ed`i$aIH8t_L)1%K#ovbhRfs{bsBSHHWozI`0%H#ucp^5|E"
    b"$weAc>v9*=1i?|~rrQObD@?=#K$egg2!yVE`c@V%#EAqU37`Aq3K{FUDv4{Vvmw9~(AZ3f?n?WiaD6?l08+-dB?+"
    b"J4WW|K$$v2*&SXKK^?_r?Vbx>LPlttta_a*V(a_?5I%r8{khVZ)Rp<UHs##gfY(Z9*g(j`?|@=gcrKg1}xBj_bO%"
    b"L)9ct}5U=bkUbkGdU7MAv(H4e%CHz^F7Qvd$An>TUYzrqdut&E{^$})aH#dI^F<_qmWO%9z<9j_kREzOS(>Jeu&A"
    b"fP@m#JGcbKQUOYX#`h$NK96_(h9dHkp9F{Ot`3uwSRoc+Q0#m2L0gvzi(AdCc}x6PN+tD-2`=1AoFVM0i3U*|lm0"
    b"_|S@&{a&D-;T((3-Ov+WD73C-S|K@)L$J&~yveTxe$DoYv;?2Oc=l=+_<rTn-@ifc#?>bRnwa)$=BAzVzz<p$Z2^"
    b"5ANDgnt_$O{;15H_Pg2Yz?j*^*6im|?fF*#oV-|f9Wxv;N(>nH34eCP8HKPzH3xInH=ava0>Rd=nw`VIW<YZI3y)"
    b"6S6kq62wQbXqtG<365aG!B8KNgEq@2bdSMwFLeI9PbIeDuBOqMu~tY;PU1}SSa4JUpRv=k?ChSJiQHy*VCHGeNar"
    b"+?m4mwit8TN2o>l%z9!$E;yo5_HdT-lze*N%LV&dW5#R;Aj?Z^l0Q~U?H@*+N-n^moE9gg)zcdf+?kMe@V6=}@tx"
    b"BPvt2_>P13dnwR2L6<cj%&SI>vt;e)K-(<?lMGk9OMV5-qf{D}(Z|KHi72BWUI96IS7VO>6kkoy<QX24bU~uyfSK"
    b"`8P7HnfiSX$QO3@{YNBk>vXlz8vUATbP)XgYN$3GDTV#ADS*Gy!?jl+&x8a6k6~OJnKY8m2c14o&Vl}s?|ynO^t{"
    b"j+O^2EG6ZiXbu-i>;2a-RzH%w<W)@kD&T!nq>2-~#=^O&(H?)Y-Zhv}_4(6g$PE+;}?tQ#H!J7D;N7TM?d?w1{bA"
    b"IrwSUIx67^4szRbUAzeWYX_~ZhF~cUR}SeXW_XNOGORbKYv|D5AW;E5Bi1Q*S~7O>sVpR9$V1{<mdKwGK}NWgp=J"
    b"$4CB}Ip7;*>;hB>wzhS)!Cg+_n9_PvsvM<uMch#vg6G+*5@q`uh#{8(?Pnot%)PPq9{-!qj;cx%p*Y3#no9~Bt6s"
    b"9#_VI~kM!<WTk+OhW7a7@I!)otKE{h5u)3OUfPHfW{_z|Y7p!Q*om_Se>dc;HX;jwix=|Iyzrbnh(Slf<30&!3?O"
    b"WzF#fegC$YMtZ}w#+;S^8NWC^DnRz>y<<utq?hsb7h`>SyuRcYGT@Nx|Ic`<in!=ePUgimlA0cI3}e?j%s<DCxvw"
    b"qqcoFvX@Tz{OD=e;4ZwQYTpVi$sj)Bjvo69`cqu=%P#_jNH?n%6d^)A|ZsRDfac8F3g^rFyx<5j^YjH*=k!cmfUs"
    b"%Y~db3I>uoTw$_71zK9C~lt%f`m!m$l0V0e*UFX&mI1{AJ=`|Uoh>+&(3*h9~{-I2mM@ak19j|@B>jRr-HstZG8m"
    b"!aIQKs5etkvDcKCT1y9X$$90aOk^u+lyB|J~KdLh}0q>dV^a$Z8*29h)5x}E;DJoT@zp0;2_!qzU_xJDb-{1eqzb"
    b"KVQ`5X-6+Wo3~@i6Rsv5CX5r#$7&PJ*wlPD!3a`a#7$sJ$%3$X(jmkRzks$}n_)>EzeIeqT2@a0Yy`aEs7S$ju)@"
    b"pEA+k;zLt3{9At<r8FUsyH_l*A^l%{k0<0y%O$f%un(##R{7&Si}P}<VUM;XtvLqyT)$mvKICD>uBNN73;taEAqB"
    b"qb@hH9>{X?`LT_yj7skH<I6aRg;KIj28fhMyk4*%e<zi}vgJ;fOs$KsabIWA7i5?mK?-6ucdF5`5HKU~VxCA&5Jb"
    b"qCqw`)<zM2LGSvfn}wDOC#%a7zWPCIZz8bI?FL_9oe~u8sNrdxeiUYehNMOplkvR#O9bZW0K=8_0^d7f;XOU8?!Q"
    b"FTyH@Rh=;G2hn~lkGJO{e;<dA5;-P0JHOt+GK{3TXA_sP-ws?sW<gIB3*AF~DNp|!R;O=K(ZUK21?=$;7))h7>%?"
    b"bAB)KbAP$RWkhUbtu2UxfB;#kIHSBLR%FAg56m@+V#AEyNwG@S0*7?q5H%g5<GjfciDGHC={RA-9Bg#7)HbYZs>J"
    b";l6g{0kZe+)@f+nVK!#<>#V{F%#F7J!CwK0lwW4jfKTfUC2TWWy{&=#K<($31;L^Gd1#!RA#*+WsOt|}r<E$QunQ"
    b"7{1ja*8-(th2IMRgNEoWh$ed(8$MEvnrm*^o(pqo``4@G}YrZ(yKMJp9k$p5SN=Na&3>F$zGunSV-tX_~mz}}tm3"
    b"4A3YC;lh?XUvnJ{E|~XM%Q7Gi5SU+0?$gmET4{f2qm;1{LlQf`e1kR^E^8lGfaMwr^_jB%XQO@)+zSKj{Tqdk5T_"
    b"5U4Lc(p~G9t4>0hF(jH$AKjO{1o-?qoD;B#MkvZs954SJN@@OnS5=6FKp3MXO+O58X4SaK}9CE>R$lX~nfKzx>$q"
    b"UT$BX8{jAnHsbO#@fp#h|CNHRv(_;Ui3x@7V>)TM05bluCIjt*abB4~l9rFJWJ|ah1pbPmOy+RDn1Ab6X?`kqz5d"
    b"6aB1R{0#8fIjx2pa0suuKz70LSE0+$ZWt7l2E4C^CzIdp{Mg+DtlzAiF9pB<Zu%|;JUMRU19t*TYR?6VSJ&TAF+;"
    b"yh@85q6nH!6@mnvmIuQOf83p;9Gs#`M%agpxJQliI0_sGw?`<8eK0=p@!dxkJ{&)l6}4tnPg3-pIRwk0=79_tGU>"
    b"?bw%uwwi?@ExbPDdFHdA&<B>G{ZkUqNE4CO|0z(;oFN4U!wb@W}jKm^X|B`MFPI-U6SSiE^96AM*+W<ggcM1Z)?q"
    b"0Iii2x*V8+2-}8&2FX%8OvFZlqk^e=X=tgIrOfFho8C9aIMa4@_V%=fe7c}EKZ{tm<xhxr}6Sio-YOv@uN#Pn_!c"
    b"zsEv8YST3(~nnW?f_8lsnRIj`(KPfqY-szdr9{$es&vla!@+$%T_;@HgtMjNc2p`>4a(ZP-8C)3UF@A3xg%Xi$F5"
    b"@%ed}_Xa2LZB~c}^zK<W5AB4=GB_B2Uwo1eKUsIFbQ}CBCsfw$!MaDRo1*Z1zs6__?5{PKdA1&9+UEIUUol?LHD^"
    b"EgvoAP(^aK4JUb#q~?BE4G3xTJeerrN;e}QorH{jrQQ{y3?n<saF9X5b{crx)TnQKOpfcu(hpZownm98dQCm;Vi!"
    b"Uuz}pF_aMt9u4zbeImqUw7QO#UPs1Kz`T+T3=Z_+Om)3<QJA$;Y)VQUY{3LvEZ+5lIKBi8c$DfFF^dWe(`$1Nlx`"
    b"n2JrRDgL?AcdTuD2i@4XKn7*aUh<{wYhd81^SBDb@v=P649{saTXOlntxcCbV;7wD@r&i4GN4{q;CgAl!T^#p~N3"
    b"ABK|C|XdIt7%%b#6P}d$!hP9r|$=9`+zRVM_87z=_Y{;(6k46Ll%yVC6(5!XK?EHv(`ylgpj%@8yY{K=~fCw~^d>"
    b"#H~x$fxF%WUuOmmTli6}fdOc}_d+%J6PK)NFor`+X#PSUj2F|?B?9=`<tdK*VJ2|t_~tkyJRCBUNCRTZmK;et0{O"
    b"P^k^l(Hdfh}X$a|^zd@AsheE3ycg@BV_Wy>2orY)PsT@SvVF!_oA{5Eaj0q3x;^CiO4z@ya_^I~D=>rD(dK8v{g_"
    b"kL3VJa%;Qb?~j7BSPwU&sE3ezd;Z``Cb@<(Z0WKupW$dwdWb~BbCMHbwXdb8E||9_>kx`-5R_{&Vrxz<DHBCY5-{"
    b"S<Ij}8QO5g{{2S|hUp=OH<#5*~1m?G?XjYwMu8SqCH6T~2KK=>=9ZTh{yMTU^ub5C?-*b+F{qPTG$DUk|`Sy(LxD"
    b"Ee`lIi|D5bVVO-b(E6y5ng}@cwBH8w_z?Yo4~I7vi%%mkj&BcW?4-nh1Mab>yZJ)~PrAf%4nZTk5C5fAJwOiG}AM"
    b"*n7VN9o*Suyc6R;a8@j(IE|;(Wy;@?-r$0bZjCsg2fqVn{ihQcFZgPPJLX}!Zi_15a!Phk6wev7X+u3>r^Y@dy(i"
    b"Z77UdN@GHTw1cI4Z9FOq9>3&_8*DzE1173@Rh&(z(}3$D}#Lt$8dcd-ig@vY5fxG`AMK5QfSgoNuzV4Vp|rFy{!B"
    b"2MYsVxKN`91F+%RYQ^~-WFH1k>a!q4oaMcqq6nM&R!VYsrfFN$OpP-=}UP+o#Wl+1EKeiB`RPaJ3MwjrFd1ebqEA"
    b"PuEa?X(68-&qXCL5G<(0nb6aQ5If?auaj;9py2Dij=77)ld>pL?JffEcw^ROU&6@$x*X;%F1?V?Rp6?jVi+j!|Tu"
    b";*XpuDE;-HMdY)oZ1lh<3^7GNfs-YxT-!BLQVuu~gqd=7j=>+s}foj)-2ljCJ#cuqf`n?sM*3ic?0FnII4|BQ7uw"
    b"4qR?&V*&8jKWAOHgPuZk-Mug$q1k-dl>g&Zz65~%^s>AQ@!3bw$@LJlyN3)4p%0u@i&O<)`7WA>^bWSpqFK)=-^Z"
    b"fJ9(eYrG4>?%=Nf~S*BCG0Q<f?ALCh#&9mUxX@4gB?_2k)k2jH3ez`gyHuh|{N19%;i*fbyXr|59}9{JO}-6z2xJ"
    b"MLC6<!QDp3BOJ6)oX(IW-S$!qj>Aw&JEc_fAiK|S<4JKT>PcJi`lrA1=$)fBqq4ZRD$2D9G;D3u_Q9;N#D4A=vOB"
    b"n;sysgZLz=eg1@iBdSA$xcR~-!oR(#d`6yU<e8>J~<qMMHZE<PUA2`^AxT3GYztrZJ8VP@z<g>@(;2X|^Qa+S#_u"
    b"9Z<BE>P>-JuU;-mF*xM4WL&R~B#+FL`1FeS(ww_hjJPp9-xy%DX5NJ_ERfT^zcIcG=55xI<Y&e-<YKZpHSwq|fgU"
    b"+7?H0;8mzA_EBg0iut%c{ch|H`kT#Ty~p+W#i>)!n)YXIgX2|#OQjP5E+;Fo8u+yytX%yP^W6Hai}=EWL1Rid-XB"
    b"zLh<&|N|L`9C!mO$*(!jGPSw{sh&ph*@qZqf+%iEghe9n7m1P*Gwj=qLnvA!qX3D28^ecpoo)xEBJ4}4B}lP~EV?"
    b"M}ye0f(Ql^8&H{UEdq?z~Ah%A5&i1m6&cJtT$<+ML79E$GZt)o#v4f0-*m~Oiy?Pyoh#vP5H&Qi_$0$$|-j}#l3f"
    b"HdumYpcwmPP;Al|vh4ME>Rlgfhe)QLTTJO5NsibFriumwmA@hP`St`<yD`&31b~pz8vvu$ZIt=;f>)<`UQXVVN-*"
    b"NW9W-Z{)+3_1=pqJ;aLb?ZQ*Nhf7(9xm30NS@1(|51N`!|>sK0m^=n|qrERUxM)zGz&GI0fhQboc`g^r_8J#=fNs"
    b"e#H91%LYh}ObZ_W0&;O-=i)fzXA9aTzoB@bY?w0sSzsBx5B7xNP?A01=sY-89q<mX>4*Tmab)NiQQn=|hF0L4&(B"
    b"SB!ROSHxy>m4b2-(H^zRg@yXgN}u`QPPlI&iJj|EA4WZ?e&%xgLKn2p)Icc5(yc}!|I&w#E%4a#?5L-iNsl3shqU"
    b"YYoFz|^pQDCifo+vefDrU}hA!JwudF5iQF-t=taRm@Aduwo(L)+?NQi{j;`YUjbHI;U4}0R8S=eXbbu)%xhQ9_td"
    b"enl&Bs+ZXfmIo=z2xl;&oU#r`)3izTKw)zp~Ehl*NBk=95ogu}8Qzz{8M_b+>U4iw4v2Ra8zZKKYt_Qwt^ym73w&"
    b"1?_KJuf>jU#(|vdo-d(!YN#AEW#v-DtwcTlZQ$NN=0B@if}|_a@bCVh~zJ+Q8SEnTWDWV+0;lzb0k{{^DY(y9Up_"
    b"`qQg`^$r}maQ+DMLYsn;ONe_pkGHOcK;$u>DFA`^<P47z;?g3idiy{pi@N+}^(i00|G^n%fRgf#%8g8`ZK@CrJ*!"
    b"~Mp$mAF(D%?Da;N-xg&pM=uI#&v4b3n8*cgB~-`4bXxIfNPuLS&#FQ{G`_-1bWeI?|q^)_wFe>74zP6b?_oKK{@E"
    b"|E*Ee{jtik(~iP?>OU1Gyw8^>F0yUC;BO>yd3no)R^xx+RvTa=AeyGm_d0JM>F^-bIbZpd=c>c`WE9K;HNcj?taD"
    b"ZIz#U@$&Yi$o%q9^ISYe;*SkJtQo>G<=>7)ut6O{!$HrI|eJ<&M``hKGDE=ZfD^>vdT65w3MCeN%c@+kDzB_=c8}"
    b"qc(<9>qY<eo`D&0s0{yd=NRfhjr9FwfsHa*|m8Zif~3DGvR7(+xZ~ChB5>{>2L=J@EWd6&W7rJxe7$^?@%YpARh{"
    b"J7vl$^1qv`Co_ok-k_ZFd?rNcBRs+m?%oD;WZjH3Cp%2tw)_|6h4?<9_-yqNsr;qzKPXn`Kw)~WYV1$`rKDCh47g"
    b"ih8tGAI<)+a1Sy_Fjpuc_0Fwwz4UreWxpX6|29L13*ZEI4*xXw#d$^PLhv0jaRE8+7PLL7Cj;qrX!=Phg7PROmu7"
    b"akpu1AF(6ko}qDx$pwTbssmcgFpzgN~{Ncas^h&pkIna@q5r?oaQPV17WxFRYy|Zjou6`Tq}FBg#j1aC3}5weQIP"
    b"655`q<i;18(v&Zjpj6X4L%PEQvO>^L+c-SY)3S4V=DU$qJy49TWt1j4UU46tXaH~z^b#JU|TBaZ5(fI-)!nft(k!"
    b"0t5x<toLSkA-cE8*v|8!@B(?_V7g47@K5^L~%{kNYb8ne5pEB2g4qOrK{4{^9XnBo_Wi)!v0o;QL*++P8rhdqa-v"
    b";rH7^Ru{?dvgMc;;GQM2ekbnN%~`n@*Sea9-oPKthf|IKUN+UUamltn9!+^7?-xB^4tR{O&1)t-;jw%X;c<;O*%N"
    b"*7NfdvdY4p_!^PJSOpX{%^$)S|T>sjhR{zF&J(o48rTPK0AF56sDTE>bQaAEAGYCYuL4sXr?U5mZF{2B-oc+i*h%"
    b"T^2b>1eH|yHC!99NIk29Q$iv9Z@-z@^f7&4js0(;tBA`N4<>Xd};U40w8dQ*xcW+XJ_}!7>0iCFO#tbc58IviVZ;"
    b"ci&}l8*QOSywPBoZ?w>?pe@IrJ$weDJ+2{t~G$F{>2yne}RzDv5&=eTwjtxB0JK6-ec;;t*0z7tFlm=s*vE9eA0p"
    b"|&m3@M*qtRS57pE6CpWnn#hC+$ejf2<d#L3xLV)hMr>=cX?ClU-hSrS?NEN2>imUc0jo`y~iUKG(yTm-0(A2@kV%"
    b"8!69jYKZy^#Q(qajBtQno~$tL#(YD1)0F_1!($qhZ++q1J2||s%+&W33?8q*(jeFuCg!4J$gg_%GNc}KV!imRCZ3"
    b"Njeicu8N8*7?@C#*??mP^BvQ4a`2K!a^koyAG*?!eS1#r5%exDT4(aV+d0Uy(`nI|zp)n#JAc)!QuK_&b?!`65Na"
    b"1v`?jC5qylIiwSDZkfiStk&%z-wJ5<<rj^p*(xN<9ehYJ?pyDM)@H-Wh;A_7dX_-)qlwhD5_NN`H=a2<80Y&;MX^"
    b"1o=U)bR7~=A;5qlJHPzpk37ji<xB&6=V|?aum~Z@ri#Lf;xe8ZfKF6k?rhGx62A6|4_a(4Ztosx5T&3L-wNa)O?5"
    b"_4ep77~sIr`v#Etd@{VAoW(Z*GDAEn3Dj4SDKI{9R^Z-`cmhzoUHkZ9}n;cdBa@*C4S;zS}7P^pg9tJ`Z-;eE|;2"
    b"KNDKnvH<-{+N0|L=LH6=4A?`#%gT9yU!JQA2~U={>zD$67rv+0vDV!m`%dxI!pOtekJ0^U-M^U|DsSiarZe+y4?J"
    b"}Wbki><XN32-+D(~8_H9}N$br?Yu6o)X`d66h3NWP9;cYR1OS-lxKRSjAzEFT3eZ^69JKi7Y!XJTk2m0H|LQ&v!T"
    b"XO=2%5SAzcc4(QKk<75UyMAo?qlEA<ei}NCU!;kNm##|*|tr<Q+=~MKg{=u(}sNTu?MY_$$nfKRk#=Lx!!n_@-*w"
    b"pEXPrty7mtF?`!6LJOVtq*QP`L%e?=dzla%ARwj5X%f3SPR`xqT(rft?iT-5rZOLBS9XMA0ijib7`5B8He&Kw=@7"
    b"-`{9L=%31cUU<%O*9vUpe=c5L%(sEi(g{7xya&o$UoYdh<B2Uc17xzi=Mo+}(3oNC>Tw7v_Usy-Zwq433BwM}|a<"
    b"m<{zF3_n%E43u+8XD$4c=O2xW0X~$C%^ZcCOYfb12k^hr<WvMk$ur3LQxGk`LOSx*qB)AR6rdkUwoHS)C+u)R5RT"
    b"3LWrx+Fuj%q8>%*_0+H)t7<b2ot$<QyHcAV#e+^meYiA6%y_mavHjNjj9z8?F@4j9k`e=s|BpYqF#<fg8{wQgM6m"
    b"V=B!_sFhj!yv<O%<5IL3Yqx}8-*|RWqv;?r0^Avh07^7Be1VYk*PoQ7y&XfZ|+<;2$tnqcp?8x%lfb%em}NxF*&+"
    b"tNO~s&o*M6dN3CThde|)a%5J9h5dOXd@s9yJyK<b%=uv;O9)dzOedbF#$0L=^1%KFWmEjTeQ))YK$rpJ%-`jsd;V"
    b"YD1>I}I2=2B|{e!LNTy%zGU^ViQj7(jks-){vzKKSxG3HbSgHOP&1#+R!eL;pow+i#LzLt>u80Oi>k6MPmsPV@pi"
    b"^Y)I00#82=SGE87m!I%I{>gjHSoI!u1<!<eM;QQTO3ZQ|4|=?`OwJtVekNs5e4$|CDox;BdY$T;7}!~S_r%YEAEl"
    b"~y!T?gM+ZGBt?CWi(L*TFD)#E50I<ac?LD*|shLogykUx|@F$@06XZrmVU(2`@_5%jCM%gVP$}f$6um}Qot@;!xL"
    b")f<-;+@d9ntq7=0RQDlGf@P7+zYZ*!v4PAV;l&+cgf(=8Q2Tg<{B7*UWGc-N)Z=Q2`z2IduB#Qi~@hkPI#J-Uoxy"
    b"o1N{3%x;o`YzhF(Kc*ri-kq+QbwcojrfB7x{{{H>_`}_CzfA62^+}m32i~_EwlHy&*7zWz*%OfCX%2%BI1O35YY+"
    b"pD05c1Q!^C^%1=f<ti8ODF;qtbL7I8|6T&;|$NAEn~maQJU`zg3QW4F~UcWEVQ#J~(w6^gV^7GI8kLT`|*PZ^Rl+"
    b"HiZ6pKH!}S;_;e?hx{N<e)$gUMm#8An#G4WTSZg!Ip`-krEasKhku^(l#RHnNZ2(TS71NA9O#VS`#fKjz>vP_oc$"
    b"dB^IY+r8<F?vu<Ldl`iUk@I8FY91{KP)5cK)-0{0(2Ul|9v<{&=mO6Qv&iqiS#{;#vg*#G3$|M=%$9TO?SK<ZfXw"
    b"a>4Zw$ZcM5BbK6{4$4ez9dud%vIQLw<>2RkiSGqz6O5e`_F$BAU-41l^TY8_hUy!l3*u!v44GsK9cw7tt{-GbJni"
    b"U;7{j%+qguA{7A1F5ip8Y=A8t))U7D;HthQ;#S;6;&%STM5BOzgh7V3g{=!4o?QwAA1t@2qg?^K-$M+QY>Q~j#iT"
    b"(e6^vh%DHw{A~vUDIUW2g}NQQB0MnfQH5>DC{xC*^0lBP_`tl2E4e7A29($zMDu>?c6yJ%ZR|udb*wZo+l(Y4_lN"
    b"`p^ITm(@O8;mO5fZJ%q)dx~KIx>ikN@JIVPvxY#|;~P0sfCrt*19T4Y*>#(ieg@FiZvxEWH+Z#O@DTEVB-n;8(f`"
    b"(mR4eS4^YJD@z&|A7vDS7v5EJ<V0n#+bcmbR<nf>9e8}|F-#}Y5-#YPLnZ0P)y<R@?Fy<Y8M=9Cwo5s0*P_OOK3C"
    b"-^5kj_QzqwEV%^A&kF!(M-xi)V#jR4gF-ibasJ{ai;O<0`FNI9h48W)on7>m57_FM}ETxl52ACyi5G*85C!cNXj9"
    b"*efFbQH15rrYsfFDZZD(63~*r{N4FBQz$Z_Gs1TBi!)Q6^q}gQpQ>@#rX@u&DyejcMH;n`5P!fbG-%=p{I^tXNWp"
    b"1AX|CAQFyqEO(aR<+!f0<Qw;bg>J7F<h5{EJh$(0)Js`*J%DfG>OM*{5OtwbR_`e4G_0_kGxt!tE!H!Jl^HqE9;f"
    b"C_O@_8UXhQH_l+t&#xW26c5c>!b5S!TE2TawEi8_uK?}_u7=!zPyO%x53!Deb0o<RyKAq&PQYh-w%7#pI}z6(h5M"
    b"VFlM&WsUC;`iLjK^KHXPGo*<V=dj)QjVM^p~3fZep>LOTNW7p{%TV;(!k_nZfR@9`_Ab3t-;PREcpm4ADJEn2>`K"
    b"i6S@zjZMGjRocxZ6m))kC(Fy;FH#BK8%SqAI+EuxnuT1iulgA8qp(^e|bwf1OBze10$3_Fni?|aa=!eT{@r66|^P"
    b"XgkOT^Qo1?d5D=D-33<B4KK(WMi9{W@VgGDj9nuCo0;Vq(2LBT5H5&sT5sWYP0DK&FGzQXn#@ohssXoGZ9m>x%4s"
    b"m>pafXa?mQq|*a8(kn)gGy0TiJUeySQ<{*Q9L8;uz+KclFbD!?AtYbanyOT`@g87<ii+9TQIRj*Hi&;9uZ;8#Rjf"
    b")ydZ%6c8tOHY@W(LZ*A0_z?X2rB|HTm|w=EtSC4tgX|7HhC|mjuIUN_mv3uZY~Y}3J^G;sa@ag|JJk=|<gtPSaU("
    b"yT@q9Q(p4a(=h35}gTvY|#Nv!H?gB^VQvc&>AM_Rd17WgLL|KKO~U2f%<S@2i8##X4&xu>v7J?w8}P8s2|y4M`IE"
    b"!odsmwV%ScG*^f!~N3Fl!rSZp#tg1?9T)D=zO!TeA)UQW}r7SQZ^z{<a)KnCM3k%;6F+9dS_4YT8yK*yO#WHe!ek"
    b"+I5@TF-A-jF5)EG+PJ&L><eYJVA4Zb5eHY|V&N8oqzz3(8Wa$j#-6|$&VZHwHcS|am_L6h=boi~5uN`VdKY4wPlf"
    b"(~gdS1dm&0D*P^e(SS?;e8B?O!^g06dT{HKlW1(#|9{*|8IPDUYfAl7tQDwBT~(5z0F?$Q;DJJ~Y}~g88`JsoYHY"
    b"7@q_wZd#-9?i27*Wu7+0ITmk7?ZY~EMLef^iM=B{<R@!Bo;`+y>Cd-hd*ERFbn7f7BK(y2MD@lVso0SJ`o*3nbe@"
    b"-cO_Cnux_sW`TKxXZf9?Z{Z*84S^;#q>ClQ`aU29J9r0N+Pw?I!w+{3pOdS8FC(^B9i@1$tTW7hp%yb#Y#%-BHkw"
    b">Eh|hy3fUnYEDP&8^zXaHy*<k(vR%Yxa8*)g384U`P45J(mtrocRu~8J+iPOfS*_9ddY|rFdgYd+$EXQ_}PAdCb*"
    b"jeN;zcs^;))+#h@1PIW58_8uj8a6fUSe3!cG9%`gdek%~4it~GM3c?6Ho1`e5#5(TFybc5%JB}_Ez<dQ9`Qi3tFP"
    b"tbViv5%@7#0H^+!}ms4S&sB=UEglxG<@D2+ti<xT1{p?A?^I8+uV|!|gNRvzKnzYe9d?=a-#}IOJxt)a_W0qK60N"
    b"5wF{7It6$$v&6d>axv9wyg3%MMI@ygd_R0jB*iIzeryfJe3E~O{LODEdG-?gXXHv`1LifH{;CYub!+(AL4P*#GpS"
    b"xeucI&JGudXEP~O+Ci`E8|?;G-j<d?#k<8&TABr#N<>Po$Lt#^Tc_Ws4!H{lOI%%bzbTB&NunCFVSA#`0E8cF9?Z"
    b")hYq0AJ=;{8*0b4e?<-(A#c!pLmP@g;qI~uO{Tort^lqGtwRd-Vb%TD-lQRy6@14d@$9gVhNzfFnjY($bk;wg{FY"
    b"#(-zA;SYLh#e=q7$=x`VB2j7_@Hn*DcE>?)l1syr-iIs!Sgg=Fs0B+5JXM+F_K`u@zeDhf?fCq4iz7=qq>S}m}lY"
    b"YBF&zItUE9QwyQvOS3NIu%{>k0yamq{K16i-hNO`-Lk-aIc|mD!Qe=zS(|z@NC8WsdxUj9>c+Z!Zlzr@RWzp=FJ<"
    b"UwjYao-@Dmnk;Vs{`+=sszbbaVnBKq)>}EU6J<zPr)OmrqixgJ^b871{^p)g2o5W;tOJOj?Yd@s5B^`@p%pwph^p"
    b"3`m6)gdj(f9cU&6Un0WV%PYaNVR?zsOE@b7+jCgp9Pyy^6Z&QXT>QC=I*uTF~le&4#Z1LGN$#1{fDD<l0$K6Tk7("
    b"Rt+bMSe3W9^<7&^$1q01kI*%(-*BMuHE(BjQEq@V?qmd0C#g;KC=OfY?mx5WhV6Fkh&2LK)0Om&%(Y;oqCA!g9Y~"
    b"b5Z&fGolr!9hU$es$UmvC@*@KXsmD{_3%(U3rgjMH3|>1?55EVypX7w$*FRvw#<}-e*CsUtO3k^W2SIn76_JlXuj"
    b"j^ncmEqF5laLf=(cM(0RbCro$n*h^^C0CL&OmmD_FOI&$uj^|B~|MAFd=DAl@pe9rE+|jr>(W5JxNVC!o8`aeahG"
    b"3D(Ax-)_fQM)h-2!lI0^K1a(}30U8H%cA9INB{ip0X#Lt-yg<&&Q4S2z=?ytv4rgifV=W7sKNd%&bho9dTsC=1sp"
    b"$SKUB-1yv5w(yElSP#6KAhfq%4!d(!#h;`f_KUsh60eS!J!(R>z8aoQrC*@$B`<SyF<KFim+u@ZKe$0`p?;Kju>("
    b"eKzOqjJFp^zVFUqltA_>TL}M-PRr0ytJFnf1is5Ui8ZDnMdaVekV@Ee14y}rG$MDlvgtVqZRTA7zExde05+l#(B-"
    b"=qj)#x`y`|n{I9(1Q}ZP$9(;6@0NG<j^X<-2Uc@kwEqmMfG0IPv|J7mW8UwgHoogSwU|#I{;z|<auVkt?Kj@}nRO"
    b"T?&+oU#}g$LESqNZctukyZ}_>}6zImIK9Nakd^IQT_nV%?@O%J<tp9dL9X9Snn_8~Q2wEAkS4YFj=>!JIP}^^<|<"
    b")oODLf%u<~e|Nz8?@Dibi9~`e$LA#g?-s<yhmgL#I-wr)DAf1TA9|(y)XfEeL(;N>SlAu6ipy3*fo)f|Wg$MWPvW"
    b"97@bb;$OQa_$*DRs@%e2PlLC{Ooo^JXAz*s01P~Pm7V#Vcv@5s6MMw0V20hIp|bNTD|BGl93sO3jo;+TFvop+tR>"
    b"o)0`lb+|}7y(;fPKxpmolh*^fx@L{221W@|Bt<y#}9t`;Pr$8yvN?Kql3;vnVcs%ur_C(JnZ+vABz(Zw>vXf*ao="
    b"smiSG^e5UmqP@N!$CB5f~U(M8hkNw!x;FXW@0!EtYca4{Z=fGbMtXSQNeX0(f;6VCq+k<XAH*|WGo9vlhrL(}N3$"
    b"K0mgI<136G8Z#HErWKiUS|$T1|Gz6O%qZvab@JK%HcdJ3Cd2&SjK|l76Cc`~vA$`?`O>gW*x=-Rgw6<c@nh*}%sY"
    b"58m5QUd{X@%KN+2{nuY4H{sq2?AL_{y)-YwxU;^Xk1fai_h20zQi{}n{%&2W7u4OcKMwTz>z1_&<lc!Z`Z2gJ*d$"
    b"DKY2KM^B>Rx_kqYtIiFylQ&aop_%~ixavL;7}fKTLyj@09K8{c<imvTKVqk1CS=f9^ssm?oxr7)h4t291a!ghDyp"
    b"z~P%=Xo2^{#XBW-$|t3aIFd=J<>054_zPY{R4A`eIoQa!R7FtsdT<>*w9TCc=oo^=@jttrgU>1_RlvvWfJ!HWeG3"
    b"k<JEaQq5Ns7&Z~#9uXb)Gq(@knJXJ^ksndLWaJ?hQL=f;AsLZFl`=4>UD1Y~wDyI(i|LZ^l*}YF5<QxP5hgVFce8"
    b"FmIDLUUVT+8cEc};SP<j<KRa%MH~?bEi2*YSIW_kkK(S6-C_=A&6RcRKLHX0QAgz=d~Y3&lYzW^33`e5_-b>fSyt"
    b"T}gR|GOHCy4hy)K(>Zscd;!WAo4756@)*MeJ*nQ!Gd_EQ&pt&-7u2!RKE#&=06+L~G#B$*=q+Q4@xQ*drt>4UiFQ"
    b"q-H+Y_C1Kd(_9<j-Pbol-*(3j~OAL9SZ?u%1?fXd-<biVRo;hMSleX^rv1LVo*xYl>j3pC5V(K(-^JGvF|z7-}^9"
    b")+#q#{Ul2!xO4MV?Kk%G8|N|Z<RacN2D)sqWoR1o%Sh|U--(D@>}{F57wjK!z&SGSa9h*f2tet;=Er0$+y%*q@A!"
    b"`d6engi5<7ce#!^uwx{;IZ#L--yyiYcf6*Z<m<g;Kht;N;On^KOHuhu&l(DH217fPQn9#XIUM|a}q(4vYgPFyilD"
    b"6Zd1k=w!FWv$OB=0?e>IrZDP_Y6pe%bkp>JpVj1ykL!Uz_)PqTb77{lOiuzj~YP{b66#9xkCeK~3CqXn*$wD^R`A"
    b"hmQweV`GI6%`!orhDCg(6P=g)?Ro|baHrL`4|HzQdH4Y3R}8q3-_OnSbuQJH)cr+yPkY{qufTqVf99pn3z=_Krut"
    b"WRj1o!jtMa~2{;cb28I;E<D^^B%(76qN=zPZa+IrG|c4zi*OlA~|4@<RVZZL!+`g^$r_;2Xxv{>MOHP2ur_Qm;)P"
    b"9gfAk=lB<o|(|l?rS3C53Mm@jXYE3>4qP`m*id?B)#rrz>-AD1Dz+53BON>=~aCsDwh4=y#@a~hvC(UU{nV;S^7f"
    b"nL-`ntXORDE3Fwhux7T_T^cKakQPgL!+*`LE^5{a)*U!+83Qw%3I&6#XzTFA<1#ZZG0mjik?&%HaL0cc^&d2;~D)"
    b"~Nwe>E*+*HB$-rS2zy+a2!l1^7Kc=bkC?``EI-=YO|k(s{z&#lz%hi~1d_hk7ilSI!vn!?_vFJ(Snh6*<QZc2q&w"
    b"xqTR~=~N%__1M?Hu0w9G8@Ut*J-^9++e+yFHBmSJ0I$7sj<i7TW)^oLjfExMK3f6f#kX41d0X#<xMz?9dgXg9fDe"
    b"`vV`cE%`SxR0#1~jgn_)<Pk8pDWLOGb%cLQ-ZaOINW<tf&Y2R%`7=I%hO<Mi~hm4MHB;lwq7*Ro7$UX1st@qr1}e"
    b"Z)cw$FbP=;>*rp{M%yE<c~PNQj$LVBpIJde7dY%p8OmfZc4;QWJ`UhKIa4D`X6tZfeP+^^R>bGQ^}}b524S!SUd>"
    b"3^M%d`!D(qk(PqFmLw}AH_Gg+yUlHIkbH^-$ncx@W!Ul1EV7M(%n*88*A`W1`!@hlSQ={`AZzPd-BVNQlhwo<boH"
    b"W#j9^%}3WF{2zWfleGhw%NmbSM0VDJe~(Fc96Bi=9PYWW(nJe()0=PJX-%f^M^o*b(rx#6KyN7<sz*k24l@^HFd-"
    b"95aj4Z47~zyjS+ErTQ$VRjEGaQN7`3$cI?2#%_N|=Sbv!Q~j5<X}N%FYfv}ko%Zgzph9}I#|+O9hBDnlmSzH>#1e"
    b"Uu;eb3lr}Y37@`GO0nb?<nL4NX+tTy~^RLAu5d++!VbeL?_5Dh+3Au=rsb$>$|KF~S%fj@=h-%zgh3<Tn}u)<Z{@"
    b"V;L879?<mYWo%fF87iZjKIg*edZD$*gIEuJDt;LtNw!XTpeB_AsEj;|IjkbM=z-GBKAe9C%Tc&*Vd^QP(G@<?KSB"
    b"0JpC%s*hdqqKx?XlSp8B4_t~$+$v*lLR7UzoDd&Dpz~#}MTXf#b)JKl|tY3U`=zP{ku`pV1%+}#oZOn^|wlwh<0<"
    b"Osgt<Y=#>@j=?{i7>No6Zr*9-mEi@1&NG;b*Wf&iXdkpWPv%{g{V=)}QrI*cH`#X5qchLKTjq|C}B{d*Iuv?Tao!"
    b"K@i!0bt)J^pTY;K>!h<_ngi%mK`Dmv@;n4PHUp2Ue=Mc*(L4QpwE!1Wvuw)44T-g?#QKjo#G9bajCo0Zz_=le0*p"
    b"7#Q&1H1QGOKb0{E4f574=zostO~FfYewBdY6`FR_NsUlrNrKL&ms;@d`f%m)Kg$bOx4_wIa>bJIB<fWcHgUOw$G^"
    b"P;_hoH=k5YWfT6!EUl%FnkGkynFK(ItM(<Nw5|lAh{)KHXDA=WjW6I5QuXxS~uccyI)4#UeJB-87mRc*YM4^p5V7"
    b"ji}J17kl*Ta{{Rl^jUMt3vWGpz!F2)fIVELB@q|zBYo3svVUf>99i}n==RqNu$GDv1_?^SfpX{*r3hs0sJ5z;E1b"
    b"p`US4nj&-2I9E8OXoA`B(kG2Zy5BRR1+FU4YKzF50R|bw0=bEK!3Y_CiD{8RNDbjUfGb`!yf1VfLV$?@IDVpO(7z"
    b"n^}1O;2XV8rlUmPY*pxEU$pM`!wzz}VU-0twJvIhIq|FJiBy0yzFBiR5H)qKsXz3mt2t(OpcfQ8Z&w1}RnDGUMfr"
    b"*%aR<o%t9Gdf^~!dMD>kDpa8qe34-`T@%?13}@4LHrmC^6TqYOjn*}+Dow?L25wuwp52Q;SsB70D6ZaVqro^ej1d"
    b"{&i;06GuWd9sTK4#fd2do#$fw=>MofiCSum(@|dfMQic?C%R}S<=^=xK2m|&i5+bT2COofm?y(;o2F`0GFr3X8Xq"
    b"d3;+H5`}g<n@BiT6hmvEG7a2x(<(8Tf3Q}1A(p&}sm$Bmb66h5gg`4M+Kf#UfCe=sXe354q_MX})HTbEc-`3DMqH"
    b"uBfTd>RP_9oIfq$!RuTfpB0o{wJw!=^>nED8zikKb^-fugWnK;sz{jg}b|N5CH^S+-FfJ1dtH#~^<uCl}v^y`pp3"
    b"Y%%z1{Exn5@Zp68CU>C6Sx)#{ZzZ|k*#~^u<C-4IwzJozF6GAiIr_ykAioUyk5Rp#+Lgb_pCvK;`!V^Ac&x~8=r^"
    b"Z@>bwnQzM=S1{p`hb9(nguHu({IJ!d!|zdhKi@F(ieWww_8fd0PcB*zyzAJDaj>I`($Dbo3%f;acd5C?sAVJgKfm"
    b"Cn6=fq`m`xKF?U<S`tXisv31k0XCh{yD>OkbhfFoBF~3w_By3>J+LJpCG@{fycQ!AV;!Hk5Ik|zknn8a|*LEJ28G"
    b")({UBZ@0Jhq@L3?%q8k4c>{ry3XP41heCQV?|IcMZvLmD)js;_!1cfKkRF{AJIMQbndMfCA#pJ5i3bMm=@+hACbK"
    b"YUfv*KqR`ikqhTK#km(6C_zoj>^PtFuE4d06LFXF%V`x~RK?;&~REedv5iTUI~T!NVO+=K}M7TaSZYsQki~&NIAC"
    b"JzxR-`S7Z>XP^gbJvDH{{GN`*kUvPpdIQDJ)Ht|SBkpy~qgon%*7eJLSjcC1{osf!`TO)XQT+mqr@Rx%9_v<7g(1"
    b"CnX)+6Xjpa#wA*$nSXJCo(pZJSIEn<)VDbR`qP1euufSx6jQ*|ECuX=oy>NjkCKK>T@FYaAK7>j){bQeA+zzT?sB"
    b"7e|4&C~rDcT(nW@<%40vZ1(IAa^8*_vA21m-VO*X#Mp#0vuJvK?eYrD;qSY;5~dMr!uI{u%j{gl@flWkspv(y88j"
    b"<(-3oh9{kbcj|kt#M(TQ=X~TSF5`76@Q;rV!(0RG5H{AfATJ|47IC2zfS}C3r|EcLF_RqnjpT4IMXS971t~K9p>7"
    b"hb|o_EMD4qe?%d2nS`m#KdE^`p5kpV%TIKhki$Bi(jB=G{7RrZwo+&a?+*X;|l-9_+;WjZPa=Ud%j|a-{FDUOR`8"
    b"|H-=Cm(IiS+?uLJ@zZ5W6gPZkKAYl|j?Ypy!~d+f?p;|3{7#F_SAdVW-EMQk`2KeKvSjyelS?Cf+3J&o4{IH1b5Q"
    b"|*STw>R0ysV0cUc(vSpHsNI^WPCSp5<0(%QM1;5QF%3ui%}4Ba<G^=GWi8n?hsH+Yvt-=SKW*hb$gVXK&L!FaWc?"
    b"k=M^NlhX7y;OrYF96*yz0IA3{i=WT_XA)SlN{*$PGmQsDSMHH53M`zQwh}psNCt4L~#^8a*MN^ztLwk*fLtrsP1~"
    b"{(sVkvZfTlJ^?pPwawyNn==@hYr^@;L;gSG`0azYc<ATEIhEeaR9?z21pM#+HheobN*$K9{@+2`j*IE-Djq?E;FB"
    b"_EsKI4}Kgn_TPW{Mdi-{sP^#zojqsrH1YfUl+a_fNnBpM;_)*wybcr1!#4wsJvf8~D&`jrhf&OIy38x6ps(Ru`&o"
    b"Y;*SNuc?%$mlT6I*tCjMbnb5d`%`m(AKfRS!T~o&nI5WhDYM`w%0IBV<>qdIJv4u08xQ8u9u?dSd>(E1KyVV9L}l"
    b"(-nQP_V;<<op%Ox;QS|lI&7e#}2Xpy}!;XxtAJI?KFM;s+OF?$&hE%I)96vnS>2>Av2n)F7i1@HA8XGiwot++i6y"
    b"ks{{h^F|N-Wb*WI`wSFX{;x<Y4{cTpSilofc&5v3yIGK+c;c-L-NFdjftSc7bmk!==`*O!Vk2a84^^NhjWF6I_BF"
    b"P^2r|fR=abD9`H#q_^JoNA>5bhKm{q6lfN!TK%4esm)?{>*awOGb?E%=t-$e1C@;Yxm;ACkO9aRdFSc**eu}G0E7"
    b"NDm)s`8PA6+T%%N*hdo02L2C8|G}@)kH;TY5v81r4m>;kdv|VA{s{mgM)HZfgZZJl9-GA3)$&f4_&~uX9A*;O|;t"
    b"S5^hQsBwI)071Fl>%mVrZ1b<kQ@y{!9gT@pN6N|11~2-?bKx`+QOr;8ZF4}Jc)}$P*kOFhx3*E7JGY7C_+<U7WdD"
    b"3zX`7E9u34=;kHmp_2b&H8@z>lJW`oY83dRxt5$=0r0Q$U|`6m(cUUaQ53~)_+Gfx8h*wVah58%ah^d!|`za3Uge"
    b"#*M#zIIrjuKm6sy!VpTr?c3XcAYUtAeeki`U#BhVHUA^7xUoKFQyXsE|Jq%Ljv%?dU;?y`WZcQBY&5x>LU7XsA6$"
    b"&EE093F0vk?UulF{55{%Bd@&aDHtoM{g6FoBw~3ISS3Um~;92lMpbPOY4f(xqKv$KQUUY-NjThGJ1L6BrH1(6+ID"
    b"AqH_k9l8>;oU%`toBR=AZe-(iCu5JNo+};Jw&HoAPZkbGKU(-;h@@K|dkxpwqyoPkB7+D6jea@&L?7Av)HV>XS6E"
    b"s4kjw$lv&@I)5eU6F1x@Q9MCG%jFb(zsXOF@_I_1M4yKPdo}lxt#D9D*Gbm^@m7CXb`Rs;TsD#N6td?HP<{3K$t!"
    b"B%P_e9D_YUid)J^(^{b_ozPZaQ}EaxYGdx2dj<x^=D)f<BT&h)N&4*#D0op)5<K=D%y)tlo#=k^i(t9ArZ{pI`FS"
    b"~ipyb5h0~<HZ)wqVJu396i=R{Ci3s(JN=A({aiRSTU^>bXURGe-?au?)pCRx9S}pq;+rjQ9GaffrigWUMkH@Bl`U"
    b"4HOf!tcb{?+|9K?3iS8$MX?>#n@wigTcL~h;xnV2xrSJ-E@XfX%qtnn|6%*#I7^V7wn?})Yk`|}@hNs@{ln+{Qcs"
    b"-pbTr6h#5%_U=d!8OPM)_@eH|CcyDWBpOHYYx<1ApYPRZGNr@7U^|$9c#W1Fs6~L-wOoswehLD)Td)Kh>zQ0G=KG"
    b"D0l^awTqD_?Z~fMY)180Sh4P_0KXy5YB8*@>LR(-SZ_7nP+g=%)2C6uKlyXl>HATkgZd4WPv)&i{`s4ejP*$ll(c"
    b"YQ-T`;lsFFTe@sYkuQTqKb!UyaR6<;X+yZ@l!OnmWy>%yd1Fs{6CKQoL!WUKcKd~vMAsR;ON7~Dbn)keOaA;9nXT"
    b"aC-$<5sr^Euk2FcyVDh6jkZtvwA?^H-(a^9_4uLK9rkho!Y$I4uQAWoVIu1(|J*KAA~7Cc-90g&})3&UDA72ds<*"
    b"W_i@>ELqD847T5tl+-zUIG{8SA{T)C0?cUz{0plLJ8r=i=DZu+{BId0zA)pd`MT(=&{BOaBunXwd?KN#Bo*UZB-h"
    b"p)_ZqlK=;Pf#a$|Ebj6-99i9nWo4Z_RF&0DYIlIaYoL&e;x(WqpD|InZZDdPcDH7xHiM=Npip^x~~el)oy~`CSin"
    b"NH+FW8)Ck8Gw;o!cu3W{AkbU?qzsD7?O8oY=M7JLeo?^uC$0`223@VFNHK=J(daQ!4!nGPYuQ7r<G$50%Ga}duC@"
    b"dBcP(wp1zi=!Xg82tpS*Q9#t$iKqj=%|jE|(}Mr`^3cF)otUVoeL%V6ON;Hy{F+S}MyE(aA}z$frT{CV_mN}f$}s"
    b"oUuNMvOaRx|_cH`6}$h3gX}6eo$PU@3A7K<BPELJ6f3m-u_tF0)&lA^IwemC=K(ydN9A@Et{_3`4|_)64DPh*R96"
    b"~792IE^kV<b->vurejEKNSpb66(<H(Y^V>d2a~s|_?nc=(7$W>T^D1BnKIRHigkav_9nb@LG+HcZ41497h9A`lOS"
    b"URDqk3zcZoRNWqAj?K;0UhhTuJMYKbW)%3lxt&_6l&?pq+LR_Y*fiEy8$R8Yb$L-?X8Yz8}Q(G?D6-3a(mA--ojb"
    b"HaUR#X*l~L%)r`l)<6{e^G4RkGSc&;z33cHqb(=UhINTg(-(D)_@gX%khmNy9{2@x#aUfX-)*a}5u&<Hn{Sp;o%Y"
    b"&m1*w2r&LJQAe&Bgu$$H?!;H)*u;7g7Xg>jh2oYtq5kMUlx3ZFS(^Q~GIfjCV4aiMs~rEE^gddQ<&Qe(8QLOcod{"
    b"lqZ!rkz;#+*9YHK_?N#9b2Ja>@X58!~3#Rov8kv`nUbG-^ZuOnPZ){b9v<HJ97trx`WQn{w|<Att&Sw{t%hvD$@M"
    b"N*8crYoR_a8*{v6UI8%N4rKyi8Z)$$@b*hVTP;N5iJFQ(lT<gfZc(46}u^?uGOHXzF0)NToc^w7+yqV&UD(s8Glo"
    b"^!YSo2o36#T&1O;rQ*Qev~96?GIM_q(zoXyt=OUILHiU-<;LHd{)<)&lf3U#*f4euAO1gYq8mANUFB!~ZNe@RjPh"
    b"?Va(1>U~|?B)A`j!Ctnk5S~+Gk4SqHzpZx!Vk}i3KZNxpHU5oHWG3jHg`wg9c)%EPa?`tG2f>K1{PC6p{nzUMraC"
    b"DJhAET>7oD$g6Z7Prr^N$2o>^?ZoAhcsqeXzPC|{i?#hrZ*5&sFjJh=q*jg^B9L?KtqM(Q>K|8{;>pzkgFNFAZLQ"
    b"Igsjs#8)bkkSf2d{%<9B>Fio;K1h{*|HmF+u+((*ahiute8G=$|GJR_>;aX8J(v>eAIP9=^XSo3{l|(p5&X_XjA@"
    b"kipy2BYufLSp2+88+=M&^t;hV$!2c@K<;2H3Ldx_=zkQNNc_lu2siX%BO|S34`WElGD@^rrjveBnx-H^cs7~)Z=`"
    b"o6j<~1Lff%`Y_G|$6)y5g)*mY2Qf`-FF7=MVc+zLR!3mEB=E{xO{hL-m!xM>*{K^lZzA6wekgqB_i{+gr$=WV>C7"
    b">HuF#JM#eg@rpmYNq<ySjV8Wd<P@+5e3tzugY=GUkIj?^>fNcY1Ag&7@)*S@f1DInpzqy#a}s|v3~~vg?|x}3l6|"
    b"^5+=J@Gyc4`daWHNEV&WqOg&NpK*5*LppY;8jId$Zx;HZ|OI%=c3mQerM_BURUT{=@Bl<f5{7jk$pPV!w5NBW*ln"
    b"*!BqdGlf(+2@5-i+55y?D;sdL&kIODMr6*J`!JW{Zc5>6b>WvN$1V+V9IK9cdTc)@dMR^@w{n7eyFsOS>%5^@o0$"
    b"7>70{D!)IpLyDGOmLI34b?K&|Jz1um4R7Yy%%svt)Nu_lDPq1-OC-{w}?5`f+{li67ij<dezl`FJGSfNeJjDujS0"
    b")f*#+-Fpp!4G1vsK_Hp{^1t7`JDrhVrt4*tdzVG}(GO;`z%@8;O3*^}loBx+ec`o<}SP_ZG?@*GeXT<9I=Dd%RF`"
    b"N-4eg=<JP@x3TW<6Z#IS$cQuTL%ydt=}Wcc!5mPeCdiKELXVjeUcy7?$`X|lsjgdz>>Pr7G@JIfwEQ~h2M+`{gi>"
    b"8K#kIr0)2PBBP4MT2C}Hw9n77(e9T4NA{^x=B&wqQWVWZ{N4ZXzr_hlOn06tBz8RR!qId4MeYQ$4pY=GD{pIkmbF"
    b"I@X%=@ralX1U@^;F-X(V-(L_Dm+GUJQGK0`Yz?&>cDMO_vfjZ0p_J6phTbZ^QpW+@#7ik9Z0)o-Sb&Vd5DWS*Os7"
    b"P1-CBQ^E~!Sl)uBf>F;+aFMOjic<dR=W)z{2^saK}!zlch%3c?M`75sKUPASjD?c1UzjODdQGMfscka(X0rf)<B+"
    b"I}b>aHy%I(Or-eFwd1hW+oGq>t#P<Fi6+$KkgU{~vo_8ct;!g}X_U22)98Y%oQX424VyNu+_2p}~+jCCZRciIhU6"
    b"NQ8(?Nhm`iB?--BCPb!Gl;P}q_5Yk7=Q`Ip*SWs^XWRC>-}f2Tv!3;=b+3EDPHn#H&y4}TAg?cr@homMkw*LaTS8"
    b"Sa9<_NT4OG|7zwj#7pAEY=?fY*ebNq>i?nwO?^4}InI}pDC>nHLb&fR>71MS>=B9hk28plu}st=Z~=8Aa<ab-V@?"
    b"`zkOlAmq7`vc+kitf#(b7NckGS>;>El;6(YdH!&|HkS0V&b#A{VZJzgiWG5gn3Z6Y4XM=K{$+LOLqRiI`}SggLuA"
    b"jgrsR*v&9BP$uqC(<dHRjJQR<8zKV16<>vt_BnZzS{2u+i)>%ZjH!};V*$^bF<o2^T@HMXRm_%I^9e(eXP?+ly|J"
    b"Cg=IrQoa<zb9Dn&9{4ZtMJEhux6OrUEW!9pmdEZx_}&abZ8TdKlk?{)+{k97X&5z2@d(0kO2yKF4*Ozl2-S?}r21"
    b"ZV`U*TO?rZjMP()d9c6OdAZNT^Ae0}p20p5jI}2}XK33M%FD{_*l-@7&#~Dp12LeCF;^!Jlv_IeOki*1<k-x_JQ?"
    b"Whdw}O3J~nZM(mQ!N=$va7Ychd$csXwhfT3BkGFSm}cXRHVdh%=fiV`1k*tG@H_$+&)j~zIJbf+7E0QMQUKRyRLY"
    b"BDZ{?4NZqi@%^<lEcA00C*(?C!YpU+8n1%3t$J$Y0=qEd>-*#D3iqq>^etvoy%T(N7DMp-}N1G_mchNO2}pRsVLA"
    b"fO*wo2BtQ7))SD#Fzi&jt9GRNmx80ch@IQ#AW$O3#`GnWdv#GKs9O~xFl;@oJz?9__a{v~H%!oq(U~6>nAmrhp{;"
    b"D+Kl6RNAkwO0td#oe8p<jK58tmc1GM|mm=UmpSmny?gqV~EJiY=&pl7J5hr;feFxW3U|X$m>J&UZ8gb$8Yeyj}}C"
    b"XhW;9F&qNp2AWqfe#sqCBDlY__|{wi1+4Q1*5kl_lJ~}9INFDu_D6%aUViNM2VB3<=>QSOC0eBKfFJX1tn7W9XUC"
    b"foZIHhi>-@YK`Y@HXuLS*Uei+D$_5_J|Uj|Q+vZMBQY|Njg3dtY6<IZ(c$m54ij^xjmUeZl<s9aB#*FPqUQr+2TC"
    b"hCZe&5vdZ#;t8Wd_)MwkUdC+))-b)CvfxKztXEGkk>2gP{eGYa4}~e6@+B8Jf{WA$P^%gFNSM9=Ck_j!PLcnC=Yl"
    b"78jpEGTNX~=x9Cy5U54KVp?{&cJ7fos<$l%wmp43%2tXO?%L3`M>&$9;w~Ctk@Aur0-<Ub>DhvPpehCpaGitm^;W"
    b"ENpTmRjs^b5VW1Vdj4zZX;acX^n|zd{HtEz|#f_L%mspGW?EF4@oaUwHJt*MG17UjM!Rd;RzN|MInL{cy1xbHhJo"
    b"H{(|(({NB!s=tf^6SvlM^T57Z8sk$3JBDYqK?&@No{vWM;PI)s`&|e80KA;4t-w7GEcxIKhsJ}QQIub3ak)SSzw="
    b"4*tQut6OO3A+azSkIjPZf$eEeD1?N0fA_QN{snb)%|>m?k7)60NEI4?W&*{Z{j;wg3T73^tOYc0Y_%Zm$S!mj>a+"
    b"fVtH;)laxajxO4dU+Q0XtLd(%m?ta?w-gNJjd?t$~vm&^Yfk_+HaF)bC~jFE>2OMQ2yw<l&3ITv7UI8vkvw%U<V0"
    b"Q%Pahc&;0N8-|PSE>sr6Y_FK#aXT3O{yAt)^SxVlqGv9|lU;m7ArpBJp^ElT%dtgL<)5|ZjTR=E)Y40jG6k^C^Ju"
    b"8EF-;i3qKhEbLd)rx|7uJctI7;Witf^D4n0kj(c*|WB_B~(0>IuK#@(nJpaSql<tXKtys%J}ZFU~t9>ifxWF1M=m"
    b"81&ez>5Bcp#eCdv-vxd2ZrE9m^dajYwf|;Zt_t*|s=NDYe7}5cXcKUPmoIV#6Q0~IzXJM(r#>-}^yl=sTu9uxmFY"
    b"wEOVV>55g$sC?Z9uG$9PSwDX;0n;2`lu->)+sH)l4i)?c^#2y>jW8odNsnd8%Hd{YZ~S0}Xuy5Uz5y?;Ohaf0RV+"
    b"(vdYZ|s=z@GA<RuloF50l1&3Z-dW)OAOJ_yn{G{kyh9M;t9c(I+`dr5#+FfA9+-Bk}We4NGquLvLC$2QLiHZ0_Ry"
    b"QI`1y@;!Nf6*$8BRIVxd`@irZ<Zi3&4z08gLTSu3gZov3VpT5%={g{}sjq2-N5ibaWf90`nKs@jPH>aLCApSB};T"
    b"hFC9*PuujPZYOtSpPqtHoW1&^~Fo8EfIc;}@LYg!%B3v?tzePA?1n|5nd`um9bb<Dein7F@ii{&6_yJU-fd2Jpfn"
    b"eBcWFI1xMbcS9~e-`z=dz|Eeim_goac~z<Y$ud`qP7t==t`QW6Uoc0#bUMXbn?94@>($VJtSE4}W21HeFqY)279f"
    b"9Q$N79?1Ptu<#a)Dd$^E1*#fhK2@wb5AW~AG`i|WESY;}bmn|O5XAmXmUdm`3DUz}=wmr3;iRE0O-{qumLJmD2bW"
    b"CL-(w)S+CeVbymH_AZIbmi@krnvHVU#j0wvt5?*&(&@24#4gjE;Xw_dk>6^Q2avoRtxbA-H6R?f`hVcKy?ki(8yA"
    b"-2QXOa=)z&b7iNfVhW*6jzJDivx4-xiFZw5A$(@dN9`D#~4}aC1`UR9%`N3yqC_aZTl%}{!vQA(I0wsAdY_bTT4H"
    b"WF<177!$+++sEzcc3NVf_D+<x<j@#?n{T;km~%E}ep2O6&U)552q3-)$%E|LnDu1N`qVULPSoe4F-?eE9p#tK_5L"
    b"&z8^$rFxZlY{lZ}-*huB%Exv*wv60&eKqQo7vG;AM)_U$SNKK{4p`CHkK$?Tv+2ES%$WGMnrv>AR5Ke^D0Qq01YK"
    b"5q#YQLuarXR)X~eIwEtD1WQ)W0s`fB#~$x;C6?Vknyf!(Yl|DA9c$`$7b|L67IjN%6C*Q-(?(d~(y<S#CA`ECLE@"
    b"~9DtMdEPzrkZcqcZMqWzeM}Zo7T{Nv5>=ta4rI@9GuvHJZ6rwz`uJ}Ln#jT?|SW(ig{jC!A^A@no4#5;{L@8CMf@"
    b"E(RBeHwD<8<Z^A#nd2)^Xw!%r0mBfD@G)3}L%D$ZNNy-=a31=c4vtkb6T%OhtPVVl08LHoU{>-FD7qdYQvAVKwOl"
    b"x^Q(uAPQHX1d+yzw_~20h1A^@!9g!e33+iX#9f(eP0m`?~OH>vRMj`MekJLmbcA+KBK_yaR(&U+ibBqCI}!Dalri"
    b"xObEJr8datgKKxXu&>t$&gQ^=!WJO+2JJ5xiX)suU6RCVG_YNJ-CM+YIGZZGa9#f&k)4ENeoDs;Mz!A$`rSmm9VG"
    b"<FG4}tWJUPcBgdg1T>FN@US6qe~;SrR^vxsNwkf|HtoqJ|*8xan3sq;U64zV!8_kO-+NcexFJ;Tx{l$v|?%93}?&"
    b"w{zat8lJLEL-{o>plOw8O5VhqdqpG9d86?&VzlDbC~Y~){$*0=XC7v&WrYSVg1K)NI#>z|37Uo4;WRw$8LlF&~K5"
    b"_4g?71Y}F~nxyW~`Og#42cPT2S7!Nb=5yE>Mj@>H(`zWG(iyg*g$RQ;j>*c8OVRk%kd;dWN!sQiQqImbl^M|N@r*"
    b"X{!J=k5h>oo2oFH?YZ!$n*WueM5#aL#X5QvDls=N761!`kQ*ivRarE{=t~=a*JcJ)Muf?+fvL#?TWdipQ=`PCz32"
    b"6xUaNH|B%7=Wr#fGdt+8J>)9ZLBZoE6jz@)(Kd;8DYiOnXAp0~=V2s9HyRuLM7&I*IBo#>lGkn@-HYoI{^XoNLqb"
    b"+vOhVx1)Q|P;oy>Plr{iJ}Ebe7Tg<<zyDa=0(ISk!6t&s5Xo2I&;cT8fhodV&x$f%Mk6vf$H3;*E!t0Z&19C9k!F"
    b"-7ulLnSR6=TF{r|7D1$IO=k~#ysg+>7T?xvQ7TJ2?Ak|_l<BDUuR|!4kdba@FYGz*38X;UgP?Flj_=r|LG-s{wXD"
    b"cR}^=&@OMT$rR|;JLI8icD!#D5E;}{*_Cu-*boDgFEre$sxrFzh$KL58j<A*y{~Yu6_0q*|=u5NmF^Wfj%IuTF^Y"
    b"z!ypN;wDH~1IVjcUtxL7ZYRf#nzCIsq(FXJD_Ea*h+edfmYm!ZpdvZ1$u)&`moBAxBBC{?5QYut3G@Fs@Tr^E46H"
    b"g(x4}O8BOer(aX_p~8yv*JZJA;!(WJ@8pbjC?}~A-$>Ffr%-&}tgHS{FKfS{xZ4Z`LyGGS3J;6nckI`uo>QK`qAc"
    b"MRw01{tuVgB|fX~GS-pm`^^V~Mc#=LOzjkm`!54H8#X3#@jSH%d=(6hzmGYFHM)?AUrd?v8JnhD^`^ojOK=#%>Ap"
    b";Vaqu-u{N=ufln*lw&-!+u$(df*{SofiQxDd)H$2YTZ9!1*osem>_C;$P_;-~Jfu$!X0sS;Sp8*CqwR-d@XbI35G"
    b"&viRaw{BBg|4%Htqcv9~QyFTBnTaf?=W(HK(QeJ=H8gNQ?)CxHXUzgsif_FY~-YTr8)lL>vkC`n;1ZBw>`p16Lfk"
    b"pb`tWc^0mi~?6jtMOnm7sTWjtbbHKzuV~mOS#1H!cmM0>swE#hm!P&$&dx1t>`$SdT=ff?8q9Gn&Vk{uS%!)a!{d"
    b"jOU2A6yeW93N-)m%c#HjoQb@Xp>b32A-Lw;Cn8aa3+@fj4?pXEl;AmU9@w72_1X`H#?eo`5i{aneIT6`N%g?fC%q"
    b"x3wzeux=-&goKEk*38x{~w((Uyhs{bVZFs1}?t}31fudv^(-@Cqw`Wqcid?Vrq_7T4)m*92KS2NCBl(50POjGi_g"
    b"Zr3>Zl=2E3u10lU9j63rbak7xy?-+#m4qcnQ;^L$1<Z_3#=c_@Z&QvpWdBe?@4YW0~;at1*hh=;l6UVV}z5wTe5v"
    b"Q+MhCSqzC$H8T-Gw#+sMKPU9R}Io$Ub<1u2^^_l8LgolViKS!5&3*q|sk}%5m5B++$6wl?1Ui2LI+d0F#0{Y<Xq="
    b"q)urMlKGQQU`h+5_UDX+Jf&59|8tZs9PzKWfvZeO*2{x&U@jkGJ&($d|z2y<Dohv->l}nZ<eRTJZa^`BcW6A>k=8"
    b"6Mv+7Jomx)hov1&A^y^N9z3X561dm!SOf7hnBTzpmQ^k!6YZL3(nNVpSIa~QKmFL|#%|zd=3i>k!T>kVv!}YWi{~"
    b"uE@|;@exrOL@*A~pB`HZ`8hw!B$EdJEL&r*A}U{}TW?y14JzFy7hhu?7rO2tzAyHE+`8>cjzWKxkwKCwk$6#Xi=R"
    b"!(>%wYy*QaKEEnmxu6N!v#Uq&(GVUoFO-C-(J<?`qdoXq*tt0U5F$;mWcKw!dZ_@691Ukj0ri6XUj<UDER^WODUg"
    b"Tj76Bv6`OVstCQXw(OZuJ)i@G!0(R~J@4ubUC&G5$DX&3xs}<>2L-lD?FEg}Z0Ru!!+SfdrVgJU9ZzdjOYez|{XQ"
    b"wOF{|D_blIkTqPP?iS?H8*G?=6F#$*X<U2Yq&+a7GH%`C>R(;(N`wcqhtdF*rAZ|4WVB)`VX6t={<_^83)`0w=D!"
    b"z4amw@uJpdpTqST^I0fd%^UoZ>c@Dc^wD|Z`_|%Hgg5DC(0M^jR*34)*0J;xKV4DJApJi}sh0R~YSRa)zIpk>48p"
    b"gZd3B2LPJONVD^QSdyXUAo3d<jjE}cRltjnJ=ucALao1%J2uZ0LL#(h<74q5})S!t-l4>@q*y>I{{zMb`!8uD@iI"
    b"~Tskb;&U+lkhzElIfRFfR)wJ@;-pn@4uCw$G&TQ-)9W_vhIwzvnX#>>kHCA7&}6Cb--@c_Y1DV22yPzCJR4BRi0i"
    b"9?3$Ko>fJb3y_l2ZLAXLzLCRy=eNA5$<NEEurj4-E1yakuV12F9XZei(&pNvHFW!HB{Kq%Z@rjdgeCy?dUtqlpFZ"
    b"~^e`|!orpQHS$L$!u9&tLK@S2DktY&hZO%)CJ#Q_2B+aY}l03HSgb=bmF&Pg158ZTNkZjbQ`q8I}8jP5=rQ_<l&n"
    b"d4&6mWT+eSUG2S_8|3_A@G%C~pP`yl9suN4=8ZJ~&>e0Hj|A}RT)C|r+O>9l{wDZ=BI5@Mk8!mvt^@0PLaR+22JM"
    b"6FxciW!_)PQP7?AAFrH)jOsrz*Z?4Yl|cevwwHQoFY$p6CkHaB4yxkwk!0FI+qQbiJqp{=pV0eWTsnuoW5C%Ip^|"
    b"2ocVGgp|qVZ6CnmMw-ov+!NvdffM3=jsq#?<%=j3J1d(-t4l78{}*DN`Rjy`1D+tfBVt}S|88%Eh9db)tweHcy9W"
    b"4%|PhAi-oI4p-;7>`W3NXY>JA888|h2j`t(N1IPYaNj#Ap=Eb;g^VdD5Siieh6}sbh7t}PU-n(Iz-}-+G|Dz=4&)"
    b"e?10_NpP+=X*!KVL*P)eYXy^?4BYI~{V;0rIeSiw@<p^c_x5!~9u2HzeG<yh9r33a9KIu<PReVjUlylg8%CP+o;O"
    b"<Ig<8<=3fiqH{<7a=^YAi~MCNPavn)m2kKx7yKOm$z0&tFD=&oWZod8S;QX+iuDm~4mdZc3L0iZUR#xO_0XR2ogw"
    b"Q0Y(DtpggJ1`iTa~SSO=$cZoYxMn44(yAaCNnb;=`*7bkn~S?IBq?M1TUu&d0oM?m!4wWY2Z|K~pXqzLm+Ub}G(<"
    b"#W2JPQ&l!If?Q`!SC1iRR@ZGhuU5)=sWA>W)fI`AEIoiKG#FdAMDs~1>S0|hF!##R73fb9zqucu|Hbc`dH$=-$$O"
    b"S;Ce$5_DJZnY1NPDJbI<6e+B8M1?7kExl7iS@<p6Zn)yPX`AjL^05g|H<TJBu<`*0J^A};G^T`sc#R47BxI2h`Bs"
    b"?}Ep5|p~se8aLq%{^?3^}z~pD72ub8q7sOW052uV3&(PG_86PWUK=N!8ULTr5ccxEBXOg*cuwNSx5tkedTS;nOU4"
    b"y+9;fzvhb>?%&DL#R(o9jWafhINzwqrk3M5i%h;*0sy&gW$GW;PcftO2`{}lv5e|YE>O2|#kyL$W9?lWT#shyQyu"
    b"4~wy1ygn$DST!Tjd-r^yk{Xtwe+d`|8TdXCTAW<R3*pjOX2#7B3mrVDg43||48Q;)&7&$d<-2Bgz(t1#e<v|OII<"
    b"N4CLeq{GomR=$LLGB~D*@TaMcS8>wWy-!kg&04H1h1v=lNHVKdk8t__t#ISyp>PE2JnZJcpHhqP!M{+(u;Lm(qrq"
    b"~N_;-CR0nS3y684KzmG(If}MFJF46=KZVRe&#`w+o>uUhJC&+8TEsVQeAQ#jfW0X7i67<-Eft`CX9&c6US3o{gb="
    b"|li&wIII2(Qe+ZcK15w)$}LFHdl>QC`#8#^#^IYrKDg?53kZ8ib#}z*0x}c)efKxcHb4PB7Rh$;VvagU2|3Vf?u("
    b"o*aSPN(<IVlV63KLHvMhVS$xp%#MVe*&2X}yRB?Dj)V7k^-Jv7AkAv}H6cHv(U}F%7b#Lh;TS*uEAb8h%GdkOn~A"
    b"uG-K_Zx$V1&PWqyoLd1W#2$qe85@(Ft4ht79jB;2!3*=XYcW!Q9ZKISF3Nw5X?>wIiU_26q;%}cO8RbnQSpwE=H2"
    b"n}O?L?dJdAQw56T*PDjD$$Vg7^L;3^(hbRn`H#;>vP}4z<!rtv{3$Yees(j+_#xGlkz?rn^%QBWGd{s6YuA1jzeG"
    b"Qe*$1QH%Pl3`)*g-&@wzPu7unPQ_csue@CHS>Y`x=)|JcXEJYYdB73K#;CKtqnM>m@xy+RC;y1l2_|c!rtxuK!=z"
    b"P4T{uegb&^%rR$j8&nzbZHgiT2tMKic10;)~H=Yq``?#4*n7*jE90@_jg?6LvwwwC!_<5AfGtIv<3kNLgUNtaUGb"
    b"jd@X<^1P3I{e(x07uA=n6BUPk&xl+?ev1IDP=f6}`u?2q8uY}MlKpdN_k6hf7!MY{ruyb;&rjz5=Y9Y0_228i*Z<"
    b"9zTli=h5{zE&>V7?)sjy6Q%hM2OUwS6O6?*Y|a69o+EUl6w{_~TO$&Il8ukrOQfT1c8)n|^+R`UcO!!DMwO3#8F#"
    b"(i;Y9rmFwj%9f`cUk{15r;o@<Mu;q;GpZ?&Ebs1nI@%GEwFEV7Wn`^&M4^WOM(9+KxfGd7;Y1P-qjJm-F3sqIDhS"
    b"T@OgmmE#E~`eo&W-&vNMN!vV&i$6%bkykQ;omFodJXX2bN>-PR5_<mm52C{GVb45MIMrEcmb`f^KB;z>|CA>T;#f"
    b"9sHs-@|C>c4a?`58advQZ*r;*DiW$ba{?oR$PX=p_N!UhF?c+AYGcH%47OsXqISgM3<eu4DF;KI}B3xM9kdb{9>u"
    b"pHF^)%+J`bwr%@33;TP2<e~%|gy*$QXMv%yu{CWM?553TDzEU_CZIo!>V22LAYOxQk}=2e`}37q{n(eL`#7$E-TZ"
    b"@-4Q1OH7BypAsNR`RD4i3EMh+X|^OBcUck#adY<V8~e?d^R7}qCV>?gii{m>uI`0Q|Jka*RFPxO#KwRGuy^21#EU"
    b"QBrgueJ!oOkkwm5*i_XTJ1)gK;{6nc{Z%lXWlq&yZmYFlkbzl<`Qpyl&Kx@Y+m7~yuDesRZ8F}2wmV|fd`$;tyzW"
    b"hrJl0#cK9va+m<qj_kQR;;R(X6+%wScX^S;XO<>2LRAqx7uH8VP4}R|1{Oigw9{HmFfIBdT3)6Tpu9tRn^uSN~G`"
    b";#A_H|C%JPFM6J%6bz%!g0zL*mzv(7ACJ<6CiQ!y~FQbHM&S-o*sZB-458%tlqruWqssoy!zjEyt+t{fZdk`%x6("
    b"Al`wqlk&t<-pY4`@bzqFrzrmA@J(|N35NpDm4{&PO8H9kA)a8LF60BbZWvKIf&2Sj-WEo2GsE}iVJL2W<#z}JotJ"
    b"5M9^>>W_NM^+9J343uA;x<b_yrazHVEug;e+ajNJ~{g;j_6RbdZK)`fLpU559MQ(cAwRf}mItaIDgiR)Y1a!$fu7"
    b"qBqR43?LS*I_AiY}Dbd72!3~G$=m1duT^7?6ZX|d-vh@EA;D#XGUX_Fy-A<WT>!UyfX^*?^8bSvs>Qi$N1n@sw>U"
    b"*v7hq8#<K;f?$yUEbE*U6CYepV8gq4&^-y<b`?#<>@<x6OC5^+LkNkD83i5OO!{dMX(WZ+iZ)eUSwo8zAqa_MKXm"
    b"`hy<7}*}yNSQ4uC}nit9rCQ{c;V}LHcz4S|t4It*Y<e!4AIUW#s@Oq{$T=vvHm*Z9MV}`l7L5CABZEt~VO%&i(M="
    b"=@`eCR{O{v-`uFa2=m2rF6sm2S2yy;P<+i%j1S|oTakn6$COG}+{Ja5Mp(x%F6oiq2}k(T^%>xaj4NI@DNpMFdoA"
    b"&Dxo8$qUEK{ec`xxfChijP{`3d0C414$&Dd9q*`dv%ksO808)?t|#6f|?bIRW#4;*pFo6(++b*pz_URAf>rF?c-A"
    b"$MKiCL=>y>o8uzkCUE2k*8kYlZSCyAoukVe&>9{y%|K-mg8DCK`5mvx0`c6;>C|z<e?bu<tsU3y@~H|r8+RtF7uD"
    b"$T$8Rm+zf~38tGGdD6BLYra|(%eW{xd{6AOE`S4SGP@p=D{P#L4qBuubNe@Y5eHS`cmSCPXW_7Vbj#qIg5#K`K`&"
    b"$%muUYEig69<!y>`a$+5Iy}PmNygNWgdooEZR3?v%Iup1eZl4FWUjM8PlWxc5RD`2&tvb>cZZVP2GH+EXV(euKO="
    b"1v$h)k8WEw6Y)#~T_au0^8-0!QS5ilSxb}g+=D-*QO0@7D>!!><X`>$l}Vf@%Kr8_LQmN*PB{m;%ME|0fag86WEG"
    b"{lBH|nW;Ca6SvjQMrEBR&8=zQ=xI|luD%-Umy`|XR8CH}CQIrphfeWBixKa`KQgPZEcXddz-9+S+*yPS}Z$c#b4S"
    b"7?pRn@)AoN<t|=Y#M7VtvBU1S0_4;st-{d*Xyth@e7&gfB)pcoamQRGi9Qf0_oACAO=6(`!r`x_}vOqbk!jTHj}D"
    b"Jc+OsS`8mjwH|c1<gY&v%ru%2$Y3KFUJD~2$XSplxkS9|%A!oGL-Rc9?Q>(qHW*)+9xTV&;lOS-o{BvC#0?=;H_<"
    b"}HAqvI0kxIRPVC=cYIw)n9Li1XfyC3;|D-?~S|L!k_A=zflQDb4bjM|@4~_B$c34foSF;Qz6uMXQO=<@?)X6!&E="
    b"2`s#_a-&c9e9^_{IQHjYccWaa^SW*s!Z(ywc+<J-h5t`YT(@A_8_FYGKi;6Wn|Z<LW3Sc78+)r#@D=0oAarLT<e;"
    b"1VO#|UJ=6S_YoM7V?e)tWK>>i@{!>w<+Jh<*m+3}NTr%~TZN&Mf@P-rgNpa1K_ED#wz>z%#3ns}RgB+<|3Pv?z5K"
    b"DKZCyc}{@mdzN!{bvlO6E3><s>dSupC0AS>VSM$p1)0a>}Mu<8n9dR&kd7bYtKsS{p4TRFyan9^);w_ImUUx{3+u"
    b"93B5a=6aC#abCT+Wy-Z!?N^!6T_6>NB;EAi`mmg4*p!#D`A0&t`r>en=;&|JYM9k`d8)}kDf+8P|J}M6X*QfgTM("
    b"F2)Gry@m(XY-g#1|8NvSl^oee$GF1?HuBFwUR&`?}2K(Vy9st|y2`erG7jXY%SS5zLcw)-+e>4Rg8ZOvK3(&V(`$"
    b"7n>syML37k+FvN%>s=x+fPHbAl)E3~@X*4jZSc1w8(3|@I3~(X=fU{o+&xQqekT-Eh>vSksQ&VCs?(B3xPz}DtUg"
    b"$eKEDpI(!SV!l=7pu+Lw`Ef3R(U_@6&Ut5TkP`r&Y-Co*2e3z4IuP3Sbmmq!Z*x5_hbsFWuDK9kwe3|rMaw97Nyj"
    b"T`gD8EOzmauBkJ^5*Z0pF9csXWjEWMSR}o(Rdy5y1VWB6>JEb|0a17ub4qD*~2+gR@;Y3kLovKf1fs6>o(TYO73e"
    b"@*w^QLZce~>xDRW4;eOu~*(uKMeC&G##__L)h8gxDj>%oz=>Jf(1?8o0?$K;Ozo%||K=_4`dfs0Vava-lNp{}LZR"
    b"@GN)4E+}h!^0cbk{wKpKb4%f}H8fR1+VE(cYw=6wi<2QX@Zf;w|EfD3Hx2eI@<n$~`1zcIIaq0a$P+;eayynxAHA"
    b"KEwE|_PFUwaS^*((r3Qb8q46YoR=T0iv8cF@Ul4e8>P;w8wlX8W?Soq>t5Gek$sYWr+xzCApaw)6#%XeOW)jwJvq"
    b"U%DGc|QlB^;9(;GZU`%3CHjzq}QERXXXXlMhMfF}CC)Q*GdR5)qgG{y$(Gd@{?&!vMeTrn=XUX8@hmD9C}>Kn0(E"
    b"S!t?&vyq9E@za@%P1iG)9*I%Jmoa0(mrMNQ-*MMrf*KIq`0FIgYxEu9;gw&=GFV0)o`@Vc`5GzVnmK5#^dngb}W&"
    b"L$GVrZa-}rQTiZ+tpLV{yr4;?z#hLJl^6<ySmSFyKJ2{?Xyk-vVp}KZ)VH+t9rgGh91r9X%0mFx&cb2vYSU~UaK1"
    b"w(QxmtI6r6|V3*rtg1EY#l_B%ohPsS>%+bK}jk*{A^(_f}$@9VfVRu)b!OX^{M<nkMWcySKBG>MaR8x-W<E(vDfy"
    b"K{$l7_lQ?u)}c$}M-9w4N4y=EWz{L&RM?=x6zv={^tgokM10`rrTQAXmQy^%C+FmWd(0bL-Lm}%3Mytvf6@a_<g?"
    b"K&RTwAVgzEM1$K`*|P(=H3MT*&QuGIMDeiHn351fy(VgiJYxcEcvE{v|diSuS?%ET?`ss2W84%pkWc|sYmn`FKW-"
    b"a!28Y6*KQ{Li9$Q|%FF+*>m2iSb?U6&QwdNA1uPX*BTeAJtYJ*ll-Ah(B~%W_bzW#`SndFupRQSM%}z#}Of-cpi&"
    b"(<`Il<Y*;$+H`?>J4B}uh`*CG5=FxY35Al&irD=bK9`99=zf8E$%YlS*3;P`1h4DN!#7{h1FFD+G#F;;^RFvN!0="
    b"q5Vq?d3Li;RXa9*xO*gri|)k=CU6_?E&g;5mA2DHw}+a@}RO7Wz|jGeer{3{;h^#Q&`tz7VcYyu^JY=H*xNOLvUl"
    b")fdAeu$T7<W(`rjC)M2{gijPoMEI6b*<njO^tT$$BvE}`r?-^Xe);#VK(s%kSgsxYGBkQk^<Z`>F7wA{*`j@7R5x"
    b"zrs#4<f+P38y?z18AyCdXiL?v)8;d}gIXutE<k0G31;)5dM-{p9>mUtiLZZ4aT>$vqSs9uJ3kL`O;rsREEVlE6qw"
    b"zDmV&4_40+jk$yLC&<3#Oo2`r#eCP#mdE{m=FFqY{Ub7EcWb)BMgVVazDyp9~?dA9gKOpVw*#8f|-rY9Z0k<9`v;"
    b"9Wd1|ULo5y(s=lVeF9hbC!lr4$kiYJH(i;ol(c9P!up1rE3^qc6+3TIY2zyASv^EvvmEfeE26;}<lkmrNhr~y;p}"
    b"*M9^qj}|v~X^zf_`E>@?aLm?RENms#|n$uNu{Tc$=?KNpUULrbURKDlGo92){eEqmA}w3CVY&6dy>MLHq*`_qa)5"
    b"!+SiZaWCwiz^&P>gd;qABNp@UVg(P`8GjSX3C|Fnwk#a_;FU%30phP{4KKz0-!>hH#Q(YTcMy-xnhO!c!z44Q^aT"
    b"5O*WNUFtcUY*w}Y?_?r&zB4*m6J{}tj9IxyXm@U+vdpHm%*a;-4~tlKqzdW<L^D}T)}+7s97;Z5=JclU^=SZ{|J?"
    b"Pqh?E2zG!lCdAzUmY{*$$k&N%SO1apSzr}oTugu6RdV>aJoJ5X_kvEAiUap4`Zs=<S_j=ozL1QH`D#Be}_q;uF1`"
    b"&o_UD3y!|%t1$wc%E}7yS+v=ajVcfU!@YNDO*st6Pe3s03F;4ZbYCdj-9H%I*x5j#WP~a|#cd_uN(ZsXnvy}23Zg"
    b"eelAlzW`BYWtJ8C^Y;cXw&>+yMHoC|^88`(5~q55$YXt^bwc_mL~hh*#)PVhiNq%cA@M>X(Nn^(%8@2-T<DvqXvZ"
    b"|Ehw1;!8GK_xe8mU$U-a4&H}9us=h8&(3gL@eeosjXs--93k8_`@B)AU+RAKGL4g7%cD@j$F8y(0+D2AUO5+tBeU"
    b"<;FGK(M=0D$scD+AQO?*PW?^B4k)H2XM1@_*%n-ji-Cp!L10D86k!udG-?)s7m;_-B~U?bcQZ(oBb@g1MD7RH00P"
    b"C3b=-~OkKFQdO6@_c9UoC&w<gkKg4i`SujBRxq2a%NYlLA;;638PfUBJ>11;dVv$P7?o^&<sD~*;>q5pi6a;1a^|"
    b"0m(`X){FqK}wvnG>|4&hQyq`F?vXAEVZVK&VEyYy!no;Awj?NeHGtH@P@Vm_cdISe>5YYqyQp7oyRul;O7I}aNdU"
    b"p5oefx<otM5lJ+E;P0fc$&US_P(XUhv3?COn5pEZZZD%hfjrzu`fdM{S&lzvp<-pFac#%yEVsZBAML2X^_)trz8S"
    b"|0%sEtMNOICm|HSW?$Y8T0BPcuH|#_`;v{P+TcfhF_M*lbyznkJ4Sk3L*1A3?fm70i_#vfApfNtOC0rwZF&TqbDt"
    b"U8y~a9p%pIU}br)CmHS*7Vx<r1#<y>pX-w|Nrqd_?G(AFcQ7u2n&4&V4%L*jS6Bq_!&#k}E_6W11;gnpTqrjK<dy"
    b"ZS8EzZ`y-hwYxR+aitRkuAlj8G5mBk$42!-6q`-1wHXyN%{`P=ezw+L$o(x=I>*W+Xse1SK$XaG3(qH@SPaHa#n>"
    b"uaOc@<Gn`Lcx4y7~{c|N|6V(GvtoW9P{{MXJz7%%ni#&zh7{51SX3==xEo8)r@9i472`BsJ_-En~z7x(xd@&qPmr"
    b"D}=n5P<p{I2t}NItx+9kTGf$orL~faWIO`u=a9-|a$plaMirCws`%5zktta4*$st1P~=DT*l=Dxs6}#+f(Zs|ay_"
    b"g8g{f!|O08MG7-ykRRpykmWh?z^{&UL4V(#J(Y^MdW^@>h1jnOIy0WaQ024Wn}&Gmxg32VD3reJ)(r5M9<kMU3;z"
    b"#`_>>AhZ|k3)2^`v!B;|8hZ#m0rD&dDTEj|4Sj`7BAWh@5Fcb59<aV(fGFMD4=Z@HcneS&?{+pz5p+T}iTC)KaJ<"
    b"-e{T=exY*2&x;N9HwrKb-z2+Sqk>(dOn>CbIH#%llZLVl&|$+9J7)>KA`$4>#T?u&d_c8ORSTFb)UPbZr<AVResD"
    b"b_W5W&MSij5b*>Ny*w=gC=8-+cx{BhyQ;)_e9&ME@#0nzlq(7exs2=Cc#45D+UBeo2{H~LK<rLx2m%gDoT85ox?X"
    b"eCIEaTY;#q#TTWFyXN_t@wA!!8u;DEo_cJ_!F;Z;PifjScI$_4Kh=?0dHbJYHiQ)VI#_q5D+@lK+$K<ck}0o_JaI"
    b"i_Z52S3;<6`0qOvcpqEMQA>JZtq0QcrdD52CLZ)X{5J>(F>bikfX>_R=TY6$yI0PVofhceOm!Nv%CdIhIS)5=ji9"
    b"ioMBdaY2j+sQc$d5vIOV=%sciV~UR5U1zBRWr#}D)5x#j9x0Alk673W|*8odb!#(Z->|0M>8=dBIgk(3u+{Fm&kO"
    b"Sy*$FC5^&oiq$wevYXK0t?6Oy=1U(-_6%5LOed^VeDJ%Zx1{E^1{A;zphpgejgcSjmN;-OTX%xjq#ccy_$)E?49+"
    b"9_}5j0_Pm3=E!gAY27T3}V%UxQ1V}p5{(PZSmG+63RuN^;2lWA>T1d26e~hIPj(K&fem0Efk7p~%9w<<=QiL2ih3"
    b"+Q4@tJQ^#8GfrG;sE;ET+H||2=(bg!#pS@;6*~{*v390-$GaW!*nZ`f7aoXAS0cVFr^{Fnq)3TAqi&JJ(dR9DtLB"
    b"_AlQ-?)Jol?Ld1rH#Ay-@NgfuYf&`web+LPz3jl%E81<xc)t<3po8{moDreA6O;FztU}<%T6NVQ*y$~)Uvv@2xOX"
    b"(d3>$O9Qmql-sGoNmms7uG4^bYB_^Gbrn3q_EuG`R$YMVb4Bfre>A|n!hm#=(0aN{s?uMK_0d#FYHI{3xYKP<0+o"
    b"cZn1d5Cd&ByX3EcF+HOyyn0B_y6@vFUV#OHsB?}lXU~kfvn@Nx08dP>O=HV_!o2;#;maG4^8T&K;Om$q)uRCR0x?"
    b">4n5L&HX{WaLh#gq7~o7-{7Kd%KFZzOH$wiD*I#i1arYhW${-Xl4Hf)y;yV1y^UbTFx0+S{7-HRgRMDh5Sh)rleG"
    b"yM|KAN-+j=97BY_%Xb{AK8o3_SGs!}r(Wr!+bBjQkkkPc$|`@2NDX97Fz;+`X59;LTcLdnpk5_}PRO#WxM7u24O~"
    b"`Ohn<P6%VhG^*eI+taWb=SP-Z)x9{!c(L@;dK^&M_ioyM;_=_>zt?}S|6c#kzV>B?XKY~_;#`iWEK`{Z`>dAIOCR"
    b"6{j?6NF9iyGaMmXK3$q>p%n-RjtqtCofJZfVP;)0(PpBzRYXZ^=9b)3&HC5gpR{esnZ;;~<3zgXNp$-F^GsJNgc^"
    b"Yh|OipBtxJT~~|jD4fx%kVUuE3_5&5<hRCXNxWD9WI6OCBWM(e!e0acAT^_FV)Tc&NV^#09APz6epK{w1@-eGNlE"
    b"(C|^Bg+o}}UK|wp8pM!mMsO^+H`9Tj(5FSR0z4SZrW(UgD!oQ-qa^V#0yQ8O4sb1N=Vznid-x8$Q`k!?CuU~n8&W"
    b"j+yNMhMuA0#NdDsf7|?r||)B!F{|r(63yoC~k1b46o*oKH+Y1vxqNKGh9=in;_pU*N&cCkOCRKH&Y;;jkMv_4$6I"
    b"`kTYDLO3Vn{1`Pyz@*GjSPOYzMK4#`VjlU6cM`7P9`9wU+hG4NLLHwaxGX#1@Dx@}Yeb%;-QK9PuxlmLq=+BpkNN"
    b"4XXwQj|m_(ev&gM5A#dCuW?x4C9=k@*MDBftTPUrNvl%+*@Uc_KA<!eb-*HE5V-~$fAz5nV}BfiyB(}l@TryO>GW"
    b"9%RQ=6|pM$xF+_dM*eXq<89QSTiSF{ccG(fDxg4-ghu4jvo&CfT_5R$yBf5`qx>9LAd<*VB}Zex=$rOH^+JL$h=1"
    b")aI|du@}U;<I1qJ->T%4zew)`6@q&~;VQ`4P_!w=6bB|ljnOw|I&&2yI%<In6IVE`BPT$%k@JHxcGLAw&S=&ww<J"
    b"@VtAoC3D@w6rnef;joG8?Kt61<|7a2o0!sh1&7*MDsL1bq{xbSMM*rApg_aO(9EInyCW2JFQYpEGol`%3wt-*x`{"
    b"B|fx8GPqy7crVp4%n50r`hq#jqs?Xzpr{}V31m*E?M;x#{U*fd2hQae*!Rw-dUA)`)hN%5W6yCoz*ca3^yB}f?I*"
    b"XQaPQ}$rY-OfraS$-jrMVN-kgT^JUsjBDS#GXeYXCqkuSM@TPO;#Y%Mx?5P7eMgk~vYow8a+y?|bq?(jH;<|G_Aq"
    b"747fyz<`>92C#kl?Xi9v*6M9c<!8IA574%+@3!|7>CfI_!l_e#B1DH0)MxEYA@xrzB;Mv1V8B3t&2b4{@wMe7pVT"
    b"9uBiz0h<CB-0<1^#u5o4PgZ$s64H&ny+uPq#JuN?{TPRSme0%UUBq)1W+doJC%=Zs`5!fJ{ygh|*{e<H}3EIch=d"
    b"__eMFkgvu<k|A82*Moa0#oZ0QAN{c?0pQPq<XJ;r)2SH3i@?_t-o+4aZzzt7$aekLrATiSyBxM7eMH-Q>nz8O(o^"
    b"^RGkb@2k}@4-uG1cbv8Y@+4h7N&ed1D@xWwPGvG}$?x*Az}k!OD6>VVPM%QrgzjIeKNd@V_SC6kR6iknU6v$%U%O"
    b"9`;=qR-)v1p6g)teT`)!|JO#E0wap{DEtovwq665-OQ<MxFv*R&^8IcLhccc5_e#n30;qN?3b<dnyOVRGGhBz)f="
    b"e^7{s$Z`6RAvYCq{*S!GQ?567rh|<?u=`ZX2dsMci=nj-;*ohhWIj{y7xjPoTV6RO{aXZ7>;1bMWocUA<P5EtOvH"
    b"3N2B*w<1rp_Nl|-{2W7$aSPTJz6}t`--c_=`vI@_=`)PI+@r+xz9LG3Eubb6C^$s-q?a|IzvxUj6r~OhX3iCVQFG"
    b"qy(0}+;#w_OzQmg-lz>J?I)Mf$uo<u9_Q)WWSfwe^M$)iqk!=;-i~DR`-q7iv(kvF?p<9dKU1?`n}>glm=(oyTwS"
    b"MG-Imnb1A2t--%_InxxlILY{kooM&A`e|J72ksmYE2O;H-dsQOzg>{Mb`|j^{~z2b@XID@@V}?^9x4mJ0B_@hyTr"
    b"qA*A6heshPWWL}Pqrd3ZU)F0u~bDMG({l|IH}JR9WesXnFmX%>=?QR6kln=YNYjveF7W_x8E^Rjq5Ljm%#Z!$^&>"
    b"#EgjEtWsy=4!@%jECd?bq&yKn|BBvLO*}cIZn8sLXX^S6sK8y1a1O`@8geJ%FGT)%GS#wq4&b6E2HSA`AZ?vPt8Z"
    b"p63*bPS_#w&<GIwdbC3gmt9{4OZd2Z$l;^)@c?;pCFT_Sk5q|HBGvQ-JKI*=LzrwPhfq_86xQyli*5kQj%gGO{d-"
    b"Y5@?kmB)XDNQC^V*(x)ZI0N%FxgIyz9Qh55n)9dLI3H`iL<}d2Jv5P`tb;{{`U?8=tTr!}kYwYGuKGe6(H5km@7M"
    b"y!ryqv9GucxEq7p?_Yfx^LY`JzkKbNHsLySI7X>1#Eo%@O~en=be8xB)<tz_sR38>D%%l6Ej)rTq%SPWBa+eYlrG"
    b"m2jIR#wt*gX`GiXYAiZhxOq_D0Wf(!cLum3bsl#hO?zvLFDxWTh(ici{TFKm5H<FPLodMD`8kSN7J3O@;8f&{wG)"
    b"nJ~RbBc)n-ECA$4W9=Z?gqjx9~x$v1OJf4-ww(XEPuO`>g@)|O%Z<b&Y)}}#%pnuJ>{F;2-0AX{gbKdM7Zr+P2^9"
    b"WpEf}F=j!q>$}e5jI7ab9^Dn1~XGW&Gnd&-CsR&a&mJqi~6mOlJaa$J!58U{5CQwK4V)LjZ)=Sm=`k&C7Np}_Y6J"
    b"F`(<$v{7eeLFAe~6Q~?*>C^L4BJU_JO^Zd-Tz6J=P1_m`674Sc*qo8gz+<{3tvQ<_8{x#e6p9Yq|OHl3snIx`^W4"
    b"SMx;(pVIdAE!BtIb46?ch#<Vic85dmf(;dqlK=B5AMyX|B@daBzjyi2XUvz%O4bIfyKfeClCWznB1IqK{(~#$^kC"
    b"ljwJZtGDeNswd?gb62Fvk()x~rA@viYLg7WKykG0<+{th13QQ}4Te9l6Wc_Yj2*@pmd*eLYzJpA3h4{j50j@RhRn"
    b"YjL*h)^HJjULwJAfPS6U6G9W-}h+YQLN+a&{=z^F7b{OieqUV&%p3bMLD~xBOv)$eA{mL^+pUPRWM$23gUEdf&QG"
    b"W7U-WxtrX$$<mTlq#{TUnme_@H^s=dbg!@gF9&?3awK;q09>$+<DodL3H7ecYX&)~N<$(Z9sIMnpvY`2Hg#U?H)E"
    b"I@|XUu*|c;|F)F{%snxXg^|>-7bR<`e%$*E-Ta8o|9t3!d6^M40rrTi*KO*cr%^4%>E@d84q(X*tLPsCU^<_}x(h"
    b"Mii~*J~Fqb8u@$HTxH&v#dF^j7IIdzvK#<>i<5E&;pg;!sAh+L<t%L`+{h&dMNQZ{+c*Y-u^*joU1fv99&Fj4$Dm"
    b"Jbtj=3feb2N5gpZp2<-7sLSvXiw0}6Nt`$#3)^DXCYG3?OM{6$oca7lWk9@c#+?~lD0hf*bvS_G00ORv0w_;>2_F"
    b"ar$8&o%E#@O|7OKf;MMvXzkA{b{B2FT&mbJnBesYB}!~!d-o+CLEjBYinNOzlfR{g}~DJMyUXtt8dD2UWPoln9cV"
    b"<`+pnvKEe2IGO?sML2b|X<#>=O*C~4pSVG@6TL{(()k-e3S3Br}G3Cow%XE|eF;hr`-8LFuLG>uJy9QTbf$J76l!"
    b"C(FFX(j#_t%ZIq&i4j-m>3<9ONo}y$8Es++0Qh>sXhg>=*jcts1|O>|E0p(j$MKO|PVVxo6*LJog2gzY3kx9&EKG"
    b"`%Y_G1g@VST}`}Nm-_$V<70v?C=WGmTPxvm1x#<#{hq|!B3#gGPglavd!Nw`Rbt*~$Ii+e5SA>oeAbNpWvocn4&!"
    b"8NGBb(t2t2P-JlCKp^#S}1S1e@20Myfz)O)%Xaab2I!ijdC4DrW2M9tkv{3fed+e96}bNAVEAp*F25;&!>exGmk`"
    b"3C#h%dkt0`1<55h*u{6Z1WlzZmim-%E$-b8^I$AfqyOG5{7YF@7MB@{4Uda+KIPsNPCd-tx~nGKmm`*8=Jv^;qCq"
    b"fS}aCDchM5GYvA4_ol7e(nl1+M&Zb$$^;qXs(vLvbJjJcOfcR$Kn&01x`wC_nQQUs-nNOE8k$+K`{|1I-*tyNTus"
    b"do3&lA6i^++bw#az?UMf@H%?9cmwgYs@Dt;hOH%uTC<{2p>qQiNQkL=2$Z+SK1N8>-{id)#Y3+S@tVdmQ`X9it#Q"
    b"*pUuir@S%lRUgl}!_Koa+)nt4L{Eb#S}%U9(;;8SY@!dLf5%qE*5kTZ9bQR%e`4-iI)7~%-AlNG&o4K6qrESZ1fu"
    b"YNYllTOXvb-_4#H`7TvH(&OOi?_*=1YI?I@4<6_-8I^QV5zu%h$mdi4%-!nJDMAbg8g<30xf>rc!q=!CtuiruUN`"
    b"m)x02k~REv45jD+|s>+1e5I5dFO(CXi7Ak>ens5A(o8x@(hF$eoOLX7S%PL*iP^UhR@5Y6zH#OX1g09*t=%L(YbN"
    b"8caA-N=Q(w50pWjwxdFdpeB1E*CGMMNFiv%8%$B<jLJqmjj?6;425NZUVI1^!D-yoWIRE25!nf^wO8htGqoGs>O!"
    b"}+762@ny+LSHfftGR8`nj=HhWP20{1KqKR&1^8H;D%<LEeSNL*uI&<$s%Ml09j~p_`2J^g99WAt->B+Ebg*k0%X6"
    b"R8L&;;ufkO-!*G3*;kwESt&0_vNYf&uA5VNZUG*+(#@ITOKAyjDSoth`(LV8J3ZNTBi7H=v|<emSg~Dr5H^O38|V"
    b"H-zkT#ti}1U==3StTVeB35zlw1aUc~hf`dDD_HsM^~mdqnO`-zSx92if{AFPxg)Lyc18}aSN&W@wJ4a)$kpBC}{>"
    b"AyP7CGppBUE+~y;=`G}&xi;2xAbhK{6J-+e|lTywMq)rpZr}$@Ir6FJ=#>?R&+@g?6+p?2Zk_+jupk7!gG!{XHp%"
    b"lA#qv4!(2Xbk?fO}E2bZbFG@T|1bUQh&Q3#|)7(6?FQUIf8&105_a^My>73W#c`^d}`-#zqJ7~!5r}FopKlHvV*^"
    b"GAg@CXq;p#6OH9=bpOrgHq>+d+@cVaM9TsJ>p#{^_*N7%whY5<WrQmChHfp8_7D-#tci&GEYvM~|Gx^~SqnbBOox"
    b"YNjUPdH7qXEKOd!3)vltA6&>@6ga+yczA9H6u%(8wj8x4%1in9&z>x4Tr@|A*|FTRvzOrD2|9S83kh_mKiN`U+Yz"
    b"?0FLXZHFiiG_ch8+3@c$Xk$s}C(uKgZgh<{XFbphmJN5g%xKh9Ov(>^IbCqyOzc>g`zKVVQdjXtc${=0YY9s}sxg"
    b"DGuEkgG#=`6O>a&T^SpkB_@7kHCIN*fdQ1T`t#r($T?V`>u)Mc{0);i5F>iZ#nV9cJ0tjrj6-fhac8qLf_O!Tz8G"
    b"-*%Evo$n}Qow=qezMD%MQcULjhJH6RejQ(lfF`<02y}zc-qB@a9L&Oicr#flf5OZQR>J)!OFgwPxRH+z5HvV__Er"
    b"A`QUmZa_PUUQNlenK9tDyf1W`jd{XLZ4U<#{Y^8E^!L)yG!iTpl^Q@+j3!+G4s8?J#7iS_X$xVb+V8h!g91EcgkY"
    b"&V9+7HerHp)Yu8*yb=DAXNd6deqB}A|0j<BNB~YNb^V<+Fx(=XhmNCzs}59AK1k<sn+sI$)9j@M#zDHZtse@d%%p"
    b"D*3}n3xOAb*TO|3%WCs~kJPq^U=toI2o)}d}32zjn%@1CN(!m~U>n3oGHTwYTCp}fOO%u8kes2+fQ?TRXMFoAExB"
    b"<SGL7Zh8B`H&c>rg`Y@7a;skkf|>><l|CvIpO_d$0XK4Z{^Rd_kdha#H-V~fAFD&@UBK_<>9c~%zSK{q1U5Q)<<J"
    b"pog{kIv2b5-D5v3fuW$TKrF@Camvb>66T$m`<J=Nd<|u>qyk62oxXV)tzI2Y6vRFa*+e(+}eN+$ePA27P$W4Ar!u"
    b"@U}Kcf6jfm&J0tFT`;hxiX0gE!JXEXQX==k3W=1C*a4l&C@Zzigi_k{{{BH4)HXGE`!P`yViG^l0r8<-g2#4Yth@"
    b"NZi;|?D-RR&_yfBWEcV}QEAzb!}u)aEl?D0`>L9-KRewNJ$#Y*;5iNBrs#J^_pdIrPoMKA@lY<}Pw|8OBBr@05B5"
    b"&pqg~v{PxSC_BHT0A44=1<Bkx3lUr*gQem@VqBpvhL8H-Xu&ep}SpO&p%rqw|D+TI-Ntlao1)i+l#mwyOFbh~Gqc"
    b")NOTAB@8njbB|!kDTLi>?Hof#b(5(krKkV1i$c+A0AD>zxdADpoo4wZLE4t=SGcBRh0kjvz+QG*Bq@`AIcm_4)>s"
    b"oX3QHc(7Cn@aVNVgR%apS$KKUZzBoVM7vh%-m)KwWoq1hpyx?~fUKKD~aSa>R#gP$S<X0Bdy-A}wfyYINM<?xR(P"
    b"1P$w||yN2F@eNF2fV+CTvDVG~_Bau2c#*KGjr-LsVx~IX((FjqVit132Jj`ZC-($?w`h^$71r^GCrj56Jgh2|1o)"
    b"nwC%etC4DL_<!Q~d~?X<vP#?Qko%&QcP7!E`Weo2F6HqvB0Vi~N@gbPLxZ3nOR-Kqd_FOZ|BH2Mlb<6+rjY6>PtJ"
    b"AU{gElCnlV?ug7Ej^hSE(~x3kKFgQ4gCp1(<aaW|J{lYKB4^I0Aan_qeRH^6SSm%bE8IFoPoRJhb+>4npjkAF{v@"
    b")!8z<;F3e{Fi4)(>Z+Lx)&T1&sJ&>pU*|(V=K__(d+3{?^649PAL47EXol=_<x+%HA5lFJ8<vDdRd&H@d)y{^vPe"
    b"cd&><QY++B0xxX97{dPG^-N9!G?@Pot>vM7k@c{}fF+q9><H(_Blt<t`7EHL;Yn)!hw|Da?Kb<Qss#}s>bg)^C&Y"
    b"Qo!P9#<_AFMj>R}p~TF1@D5ab9|^vaJvEb~^ZaF7(#rTVpk_d;4<BKf-VlwiI8Dgf{Uz=OW-}xcsU&5%axLV^9bC"
    b"(TP@Ps{hJ2&2JIzbG7IC3OJ;MCDc7(pO5Zx35VP@gqwI^AMiPpv4HT(kvqB3z$+;{7vXRD{NSiB4)!9>nW?aYUgx"
    b"pgM8E!=7$SfAkL(peke8#=R~|(B<TBbm!*2S#$(j5z^My8&KWdoIG9K-5lbWD>XSd=^%6~AtFhKmqe6!R^uJ(nw0"
    b"$#|_jT)pntA~%ruEN2}LRo8m7xR7Df?gBI<w|{R1_toeMHK<ei%`;T;x}Vkv}!XJw&2w%Q^bLPR^?T|e{}6@>1C{"
    b"Iqp}r8@F1J2_#N1v`$w|eF^?~I<-3eyoG$5prFbK2rwH`MomMS<tYe-taS~YnYq{<R!QXshiC{1Ix-;iEzC!%*k("
    b"Yo8*5jF?4}|;H&bu7|{kHwZEvj1`c5r1c?1jK-pGFane05n_2JKLa(Qqez$=&Rf=crfdQ-%3a71IvEI2u^^X<)q6"
    b"quPvcU43iUDyr)o`^5Xd=-+>@|6c#S{%^jzH`!#OFpc_}sa)_tryb1nMP6KH@st|nW!Y~f9uyV}M~asTMju$dfT_"
    b"T2`E!F{2js6l?Fapq7aWw1^BC{)JmL${=hlyfKFmIv$_x9NcWYz<^t$rzseU?lDHZRd`V?cEzTiCa#<qj-H`kOj^"
    b"I(r$KG)s{y}jnTHy`%H@JkM3REHzaB?bG&M}bIP%I7`sfa)Wh;B@^#=Utx&;-lkLdGitNHfTP6n&P-W{nZGse$Jf"
    b"Ye`_uMs9yPS$QQz;aC}aseBYmKgTzmtm#j;9LeUBWrm$xfJcT0=Kw(Wk$&39qEh=C(`n_1*i_VP?PyO=;u+<j(<2"
    b"o^oE?d}L4^37}qFuWymJ=U)%4F~g;+@f-Ab)$-lihax#JBsj8T}r-oVf_&b7W%Y8npk<rIU{6_uZlz;^h(e<)DoI"
    b"ElP3^C%z9U!w#JHcbV-!iRZNLFIUFz%C7Jb4_$j!cQ`)#)>N4gkHmqBC6s?F#2~&Fp(+o;uQYiUJ|TSkc``E@i|z"
    b"FO;Ju>oE#<8%74%U&)qdX;@tpk8T|;>)IvcIqLAdNcM>h<0m=DDde8jxo@U{)W^NM|DWn$kw${`*?d8nqzvoS8ET"
    b"MemBMPiXa5dwj`oel5deASgYcL(v>pV>h?@xE{D2LHJwN?4F@tD*2V2KXPP^vDLh8%1kT9Dn};E%M*oxO(Ou_T94"
    b"cCMxi|j9po-0K4+Q{RHB1Shk#%_G`C}<w>v`4&A46Qd1pI6>q^VOe;Sz5B9_Un||c~m}Pa0`00mYj`fgVGf2o2c2"
    b"cNaXeK@juDDHpygIdFif86t&7gC>^|%K4KaIond2yZ=5{~La0MLR*?Ks8v3;wL2{5!GFkMQ|^(sqh}<#DMdVStx+"
    b"CsBNO_N|#TKHCJ|`ypNs8EGGc@p*6SO7{H1O+0Rp4<3#UT8O(Y{qvM~k(YcKCH{&aN4Gs_Apbiq;@dgkWS)oh^TR"
    b"9t4-&AJ@op)>eA#=Jk^MaTR&E#J$oclYg?!vf97x1`-G5O(0=unap#L1?)9{VG6WXz{vWa+Kgj}vr{cFFu+3dt09"
    b"q^j?sx8Yi?@+v_#)|l&pY16IY=rUKBbLs!4lYrJkC+!$T)wzE7=GD?^P6Gc*Ua}pSe`MSt*1<RQmhXtzwW3_2p4#"
    b"b4<t2B;5^!JV2E%*3ghv8u*Vve9Goz(pBk?ckNE+Wzi*NEwO2~)G5lQ_#maASPCB|qemBOw!$zkc<CDM;BV5I;3B"
    b"O>BL%-VAdaSFftNT9TJ!tMB;v=!}-g6(nV{FPI{$|%FE68!Y+1QElVOnlV@{?ZRiJ|<|MCE0~%jqV!A8EV{+rtg<"
    b"<d3@$M*jHiSNUn3ySNHc-eZHl0Qom`Hj-PHQOfRI2*M1N#(|=3%nQoI1fAg@JNY-3;#ikk4i{ox<n^Wzzgd^A=zJ"
    b"tLF6%C{g#*d0XCMsod%lBZ3C<lCuUt<=f1DK;6R$)6hX%n6<YSFEKZIZG_v`RlIQB$V2t^=161i_xFXm%u9}D?Qs"
    b"-KRGKn~j<m2Sp*HHzS@gk#R;unGCa@)I6DhJ3ZNekH!~T~f_!u&$(UJbMp$u03Q<`P&}*euqLn(-y5;MRCsMN$%t"
    b"i(;2ftyH2&0Ov3=oU)h?1-}7q}5f6KMMjq8W=wMk|gX?&+PuSsnuw+}4Dg1mtTm&+)ev58bdEvg_Qsr$S&u^myBq"
    b"{IrtM7a0;R717K~zsBqqGm}&3w^{C@8*XVqHGC|C7=h;&qs0P12hnKhlDQ;O$aceVz^Hv0y=u>5v;=ZkA#6<N6LW"
    b";#rUUtxWxuxZU{x`<?T|8!J2~p<9XS#2k6~7j(>1@oI{o-DA}L)zHFyZdP^@FM#=CLCRxNJjF+Gl*$Vek1!4+vid"
    b"u4|1FBI>3nV*vXT53&Q8@-A7*LY_IR{ccKK_RKbev=IZZq!zT*0iQHWrp!1q93<_)%(e;va7d#w@A#d}<aP8!B*v"
    b"tRjB%y*8|m;>hDzKbgs_=Gbv_k2X+?r4|lQ=CutZZF@CbylVKh4?uNYm2PmXK5d8NrL@QE11!Mx*653vN_=K3ivp"
    b"86zg=N(LoLUYp7P!gMeEs)k(QXcECj|01S*TW+cE4@SXmE@-l~iZM=bTS;bqI4>`+Na{mtg@5Q&^NIUTb2b14Nqu"
    b"=~0#%ESCUpnspi=`$K`8A!(zAnP`)&*zdFy4>vInTiO4aKN)Q@pG;n)s6X#TOPHW(r>0-<iemWB$s1&yM-EEI8Ya"
    b">m*JNP@H~9^295ONA?|OLE(&r8$Og^Lk=xnMf?(fgsu!=JXUq4pTO_lW_A+)_KcYZweVYgEFQXtjbX;BA$E-Olb~"
    b"-2<d>{ZibVUJ>TSs0ICgvBDfCO4T+trfSHC4E9&)2qsX{#AQI~G=pdHS+)}${gE({S)hchaW^0%bNZnENj(VqOHR"
    b"L3Plo%s5iZs`&)$%EyVl%IR-LNMt&brU|)`;tvs>*zi!&rlr$&HF^JJrz@T>sd4O#hm?fLFh8PUcmt8?lX_S;keB"
    b"Re40-65JZkklfK)qReUQF^Q??Cexm*9>)JGM|Hf@f)3Ltp99q4D;{LbOn+d<|wn7Vf!63VU<giVPZw1DQ@B0o<jE"
    b"_UbfHl>(NFAp79mc()k%WgzilTZsU8|2?z<%eI>%E@h6a23((D~il71P1!yOySa|IZCv><;-@E1^`4_T;TIkidPH"
    b"T4ZZey$2(CAHpvcv?H9)VEM3@u)AI#&Tx`{`gtYg$*-wDOYzoa8aF7v{tWN7J{QC(e%pnhU_}1Dq<Hv$8+w9dabK"
    b"ldPd{Nk6<=7A9O>vck^QI5Kidue5XrQ@hyiTgZ2uPWbiR5e@kkbm?!HTSoUZee@Xu(J%-M+mV8hInKjA+V7V|Sez"
    b"a>^HuEKZ-YBZoM0K?J2xE1z~Y~~$*_@7zTCO$&mp1!;=NdD9_TA*p1%AH;XSm+dsa1`-Ot41wp$9Vrq;wgc?n#|>"
    b"<IuG-%^iup?KgN&hVF?_rrFuW+1^G81ARRYWlN~ZUDB>2r4^979??Wrvg8nb`t1JwD-VNN1g1}h_TlFd7ek!wLh{"
    b"s|2u5}d8ZR6TrP4z@lycfd0*wVPQ9qYVQZM+nAitwRZTi_>+K5RhiGCEw{jK)9U6V2;+>CGzOr+Qu6{0--jc(>#a"
    b"Xs~--H?7a|o;S4ro=H9On22cduC9k4Tyi{fC*cuwr(U8xbvzHKPReFOHHz!5N%7Oh_=;*S`igN$F&DW-dCd!6`9S"
    b"^zSG7<-m3d{msLq%2f>Dg4dU6NZk9Ug(bn&j=&C-nf^MAcXypsY)N>0-`#B7i9H^gbSGfbghzsp<|qc~PzCFQ4j@"
    b"?N8P3TpMG_4x9PsUG}(8|p;rpoh;ttfstUcJ^E<=*Oj&L%h=#ZgIR6pPjp~0vE_T6|JFq7yOlNPymaTOSPb#PdK?"
    b"o$bRg8OZ+g)n-ff^o=D;YUg+OBC&fvh1zCSJ#yH4DtaPS0!N~`*l<$7<B<(w85gUKfy5e6Pfa^zZdXPV?>&*w^-R"
    b"JeXNAXdWg!80_dic8uUpJY*;Q_9@>vD+njw+`k@gpfpaZnu5)@!iy9rK3Y)Zz-bm^V_0ddEif?^XzL%pzRQx}A`p"
    b"cb+-K4`8EMV>%ml(vb=R(0+WrkN8-9c@=iyfYvql@&Wv=^Op(LFOt-|^bEi`AA7YL#A#0cNVG&iW#ew{3E26qnrk"
    b"|!&WQIyI){8Z{$(@dYN_ZKZ>-CC*3#R73)sT1K=nG}-};DSTmycxea7{<_JU{e{O)OM$^UB1H)V<MORg8&Kz^2Fo"
    b"0d>M_g7Ym-$Yt3YJ;A9dgmO)SALpykD!0IjjW}p9#%lmG2)f_t>Q)JwckxLFtBY3l%;|5`n}~A5tOEu+YnFI?)26"
    b"%%-3*UKl$?m!ry(ub9d;^r91~#O=~H%>#w<j7ZhgSwk?D!;BWp;deqQlr!1ad6fo8bT#J$QrzeoR{)Q(uXkTK=@F"
    b"4NOl!X!g<m4h&3rt*9&;I@JgZ~;dh=aTxd?-Ns^~&r^7tx;DFIk{7V{p8GP4!)*jhcxEwfwE#c0BKVfTBFwf57Pc"
    b"Z}c}tray-GM&+6*FTZU|4dFC}6}C}arrPQ>;qO{<eW{;y>Y0Q?yv89ZSk4s8V6PSNCzv-}vniD7_0HS%#2<1X<9x"
    b"UP3+s!>!a(SS>a(*Ap%*gZ_ETUjVSjoY0y731ekp<HAfM}4IPql#&ApA^iv`a;it~iqh3H1aW$(4Qeu6zbC;C|o2"
    b"IOAO*Q2nP_mAkt5uedT-7FYxn>nSOfDacE4cq|Ug;uG1HE8hJbSru2KgH7z=V5$n1|FtC&fJq96R*W_KQ3`NFnSH"
    b"`xUoL7zXoi@b!$qu&LuuW#!>+sJoiSwTmZSYP&qCNd8_#rPIZ;EcP^p24#|#IR8Gv__4WcR#16aEbJ$lb1O>>R&5"
    b"Lm%zEydvu{pRdc!?eDi(5?xLSZO;FU%$$+49piWCxU_6{VmZ^@VrSFkgj<&xlv4ZuN}>j4Q{f*KdhuL~98<=9g7#"
    b"@D9a=MCun)9SIvr!v8(y+MkVnJZa;ieU^WFImzLhss+RkDmd|&=0CHwlJEp~Z`lyvi~G*aR0n0ttOFuw$E7{iR7a"
    b"<$!<WwY&2cg0|2ZrYOZ<H=mn#t;Qu+<27F;*V=w`+D_Y0b6A1f?0p}3FV-M_Xtu%15scQ5>64lx|O=yx593-R9RI"
    b"#%M?F%{8C%YVwv?VcX4o5rUphjn4HEXjiQ-TNifuB{zjr6i~Jf?o-r@TK=6^h118KJmb$=_!Z6F0kp(J4?^EJrRp"
    b"`#XVH}OStUxCxlNGUOa6h;Y7mNY|$P~aSb}3b{qbo^QFv<O;m3*rbgvC?z6NyIgt1=q`fFkZJ{?gLVP#Fo9Vn2e?"
    b"N`Roj=mssD9`Bo`-a<^@u8@cvrTMJH?~AdyJ{h%yCIB@<+{zb7aFrFzm-98>ya&G4U_=i|t)a`ab(K;j0?9^-=!a"
    b"`peb_p=Wwb78Bm2V$(0;;XV?xPYm)bojCT2^rnI($)^Fk0`ZJ-E;|nRCquchNdWy-o6g-$ezdHSnfU$&%VI~WJIA"
    b"V+habMP%ichVSax@QU|hwYJ_F4#qeCaslkhzcM+n!lEB*k*`C87fw8IY5YTI=N-}7rPr1+tucmVOOr4;R<{E?3{e"
    b"5S*YlKmegU3*ZJRTN(^A$f?4lPlox@)2wT%{V23jYdGcWL(!C46j;9Sq$<~1k0{Kv<OPch+-~+)DCEY!((B{2r)&"
    b"Ri3Gti16v6K7o!bO*3Amz_uIdAzWwIA_q*pi=iGD7J?D376?K@$u(q7}FZ%<8j0Xr`>85`+IBUTxE-di42Ot+|>d"
    b"4RimVEa6>=PH2F^+k3qb|f}Q!E!?Spsoayc+z_J)X>dx!)HbmSH|gjDqzAB42CT?KzR>iT^Qs;+bzD-_y;;H{hR!"
    b"E{(fOe=?+fJ${2UeO;hWcz|?(-*tHnajt#U3AWhp<l8H%@O*DbQ6+I~!YTl#^2FxOHu{x5u9>V)x@FzwhyV9oGT5"
    b">XC3BuQS>tVE#Hnn*W{D5@=NzLwAWI9O9Q_toO&m5!UXv&D%gQ{7gZSS_EY#i;xgkV}`hs(t-ZG<~riV({j&<%Z+"
    b"7MUwpn7p0_dWj_rYDtjst%x0U~9#5Zt&ASKI9JAM8VC?&QF7{oT5HwzrWt{&CDNo(<x;o?8v{Wiv9#0r@i)k1^SN"
    b"5y!yd+;%UiQ$feU@F!RH@OY4~j|J{Sc4E%4U*yzMO-20Jkpqt%9t{vzgEGTC^f;v~(M!RFnOJ5Q%)R+XgLP7Ku2N"
    b"Ch)hF_22dEYWU`<-<b|FoO=^f%<4n8$T*DDi(5XO0lhzIbRQ>6&g+&-n1W_7O`47e3&_qWa{03j;ZR^Scl76K>B;"
    b"%dy@Qre#Us6W?7T_B+}g(P9rktEK<GphJMR(y!w|4bI0UWAV`2#};W@@m$4gEzX$Ndp0<|n)N@?eb`qF&o&GrZed"
    b"RKyac<kvC;ik#D6A@*&!Hz*9Tv#5%>35b&vg#hKyNnBQD#vVuk22@j|1T7>`nw09IFU`lPT4_JwIfbU6IHEuO2HF"
    b"XJ$EP=@d9@W+o+xRzSUEOxU0^<g|$TC$PxZM!gOGwvUMZ}KR{l}9*IkN)DE$a;#ML2IS}G?!6#Aqk4O`bq%LmE9J"
    b"3%n|QZRmr-%lo3Zuf5=Dgl!0&lRyKBk4_d`X#4z0F8|nht2QF<J^=kYN_Azu5;`Sb*owQ$@j0DM|v@`Rt&+?Cy7_"
    b"C`1s?0@vG*_3z{b+kv_EwB*rRs^r`StrQhu6ctkbbIhXI)^9#vb=$0~6S1Ml-3?V_jc#r(eZ;2hKHWS&w|S_9W!4"
    b"Hve1?<XC0sj|D$9HFr>7hhM)*IeVC|;kkcs`)cMtPK-XqxN^l+8*k8YEbyO1G{${g`q@X==ynbmCZG>=ch%Og%T^"
    b"ur@<4oC@BC^B_UU?s`4a%HyIhtJ7ejxqO*WS;40thXXa)xAqnYdv5syg~zszwGwm!cH^-NuLx;!+nQeIplf+24o*"
    b"WeC5t5OuqU_UH8eMgJ;+h7XHf+2U?uJ;DwO40*uw=$3yW9!$q1M(ye(=$$cp=K2HIq#}ZfjxERTGTr1FN3GFCJ1)"
    b"=i$eCll@E9qf=`s0t-j2^Tr+nW{*jM4vIY80HN43g>oVz%vks`oM=;NPb4h3buKx#s0XW("
)

if __name__ == "__main__":
    main()
