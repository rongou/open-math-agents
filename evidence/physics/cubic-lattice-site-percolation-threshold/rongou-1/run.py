"""Site percolation on Z^3. All verification arithmetic is integer.

The block census and component grouping below adapt Ajaypal260's
lefttosolve2/open-math-agents PR #283464, 06ba154 (Apache-2.0).
The action law, comparison inequalities, integer arithmetic and all
witnesses are new here. See README.md for the proof.
"""

import base64
import json
import sys
import zlib
from fractions import Fraction

import numpy as np

U64 = np.uint64
UNIT = 1 << 32
SCALE = 1 << 57
PAD = 1 << 32
BASE = 10**6
BINS = 3**5
SIZE = 512
FULL = SIZE**3 - 1
XH, YH = FULL // 7 * 4, FULL // 511 * 7 * 64
LAYER = np.arange(SIZE, dtype=np.uint32)
COUNT = np.array([i.bit_count() for i in range(SIZE)], dtype=np.uint8)
SUBSETS = np.arange(32, dtype=np.int32)
# The first bit is the opposite face. Side faces are x-, x+, y-, y+.
FACE = [73, 292, 7, 448]


def symmetries():
    masks = []
    for flip in range(2):
        for r in range(4):
            mat = np.rot90(np.arange(9).reshape(3, 3), r)
            if flip:
                mat = mat.T
            masks.append(
                sum(((LAYER >> i) & 1) << int(v) for i, v in enumerate(mat.flat))
            )
    g = np.array(masks)
    assert np.unique(g, axis=0).shape == (8, SIZE)
    return g


G = symmetries()
REPS, ID = np.unique(G.min(axis=0), return_inverse=True)
assert len(REPS) == 102


def neighbours(x):
    return (
        ((x << 1) & (FULL ^ (XH // 4)))
        | ((x >> 1) & (FULL ^ XH))
        | ((x << 3) & (FULL ^ (YH // 64)))
        | ((x >> 3) & (FULL ^ YH))
        | ((x << 9) & FULL)
        | (x >> 9)
    )


def flood(z, x):
    # Synchronous expansion within the set of sites x.
    while True:
        y = z | (neighbours(z) & x)
        if np.array_equal(y, z):
            return z
        z = y


def pop(z):
    return COUNT[z & 511] + COUNT[z >> 9 & 511] + COUNT[z >> 18]


def components(x, rim):
    # Encode the separate entrance footprints, then the entrance boundary.
    remaining = x & 511
    code = np.zeros(len(x), dtype=np.uint64)
    i = np.arange(len(x))
    while len(i):
        part = flood(remaining & (0 - remaining), x) & 511
        code[i] = (code[i] << 9) | part
        remaining ^= part
        keep = remaining != 0
        i, x, remaining = i[keep], x[keep], remaining[keep]
    return (code << 9) | (rim & 511)


def census():
    """Construct all representatives of sets reachable through the first layer."""
    # Keep one pair of first layers per D4 orbit and every last layer.
    codes, records = [], []
    multiplicity_sum = 0
    for a in REPS[1:]:
        images = G[G[:, a] == a]
        second = LAYER[LAYER == images.min(axis=0)]
        stab = (images[:, second] == second).sum(axis=0)
        x = (a | (second[:, None] << 9) | (LAYER << 18)).ravel()
        x = x[flood(np.full_like(x, a), x) == x]
        b, c = (x >> 9) & 511, x >> 18
        orbit = 8 // stab[np.searchsorted(second, b)]
        multiplicity_sum += int(orbit.sum())
        rim = neighbours(x) & ~x
        codes.append(components(x, rim))
        out = np.empty((8, len(x)), dtype=np.uint8)
        out[0], out[1], out[2] = pop(x), pop(rim), orbit
        out[3] = ID[c]
        for j, side in enumerate(FACE):
            bits = [s for s in range(9) if side & (1 << s)]
            cut = sum(((LAYER >> s) & 1) << i for i, s in enumerate(bits))
            out[j + 4] = ID[cut[a] | (cut[b] << 3) | (cut[c] << 6)]
        records.append(out)
    assert multiplicity_sum == 59662495
    group, idx = np.unique(np.concatenate(codes), return_inverse=True)
    rows = np.concatenate(records, axis=1)
    return group, idx.astype(np.int32), rows


def entrance(group):
    # For each canonical incoming mask and orientation, store the number
    # of additional closed sites, or 99 if a component cannot be reached.
    powers, perm = [], []
    parts = []
    g = group >> 9
    used = group & 511
    while g.any():
        parts.append(g & 511)
        used |= parts[-1]
        g = g >> 9
    for trans in G:
        m = trans[REPS[1:], None]
        cost = COUNT[m & (511 - used)]
        for part in parts:
            cost[(part != 0) & ((m & part) == 0)] = 99
        powers.append(cost)
        target = [0] + [1 + FACE.index(trans[i]) for i in FACE]
        perm.append(sum(((SUBSETS >> j) & 1) << v for j, v in enumerate(target)))
    return np.array(powers), np.array(perm)


def times(x, a):
    """floor(x*a/2^32) for unsigned x and a, a <= 2^32."""
    return (x >> 32) * a + (((x & (UNIT - 1)) * a) >> 32)


def layout():
    group, idx, rows = census()
    powers, perm = entrance(group)
    assert len(group) == 544 and len(idx) == 7942215
    assert np.all((powers == 99) | (powers <= 6))
    # The least significant base-three digit counts offers on the opposite face.
    sizes = np.minimum(2, COUNT[REPS]).astype(np.int32)
    codes = sum(3**j * sizes[f] for j, f in enumerate(rows[3:]))
    key = idx * BINS + codes
    order = np.argsort(key, kind="stable")
    sorted_keys = key[order]
    starts = np.r_[0, np.flatnonzero(np.diff(sorted_keys)) + 1]
    bins = sorted_keys[starts]
    rows = np.ascontiguousarray(rows[:, order])
    plan = []
    digits = (np.arange(BINS)[None, :] // 3 ** np.arange(5)[:, None]) % 3
    for sy, per in enumerate(perm):
        faces = [int(per[1 << j]).bit_length() - 1 for j in range(5)]
        cats = sum(3 ** faces[j] * digits[j] for j in range(5))
        assert np.unique(cats).size == BINS
        for i, costs in enumerate(powers[sy]):
            terms = [
                (k, np.flatnonzero(costs == k)) for k in range(7) if np.any(costs == k)
            ]
            plan.append((i, terms, cats, per))
    return rows, starts, bins, plan


def moments(layout_data, p, gates, policy):
    rows, starts, bins, plan = layout_data
    n, b, mult, *exits = rows
    prob = np.zeros((28, 28, 9), dtype=U64)
    for s in range(1, 28):
        for t in range(28 - s):
            num = SCALE * p**s * (BASE - p) ** t
            den = 8 * BASE ** (s + t)
            for a in (1, 2, 4, 8):
                prob[s, t, a] = num * a // den
    assert np.all(n + b <= 27) and np.all(np.isin(mult, (1, 2, 4, 8)))
    w = prob[n, b, mult]
    beta = UNIT - gates
    hist = np.zeros((544 * BINS, 32), dtype=U64)

    def add(subset, weight, first):
        hist[bins, subset] = np.add.reduceat(weight, starts)
        for j in range(first, 5):
            add(subset | (1 << j), times(weight, beta[exits[j]]), j + 1)

    add(0, w, 0)
    add = None  # break the recursive closure before processing the next link
    del w
    hist = hist.reshape(544, BINS, 32)
    coeff = [U64(UNIT * (BASE - p) ** e // BASE**e) for e in range(7)]
    total = np.zeros((101, BINS, 32), dtype=U64)
    # Apply the additional closure cost, restoring the direction labels.
    for i, terms, cats, per in plan:
        a = np.zeros((BINS, 32), dtype=U64)
        for k, ix in terms:
            partial = hist[ix].sum(axis=0)
            assert partial.max() <= U64(SCALE << k)
            a += partial if k == 0 else times(partial, coeff[k])
        total[i] += a[cats][:, per]
    # If J is chosen, the miss probability uses the gates in S intersect J.
    assert total.max() <= SCALE
    i, c, j = np.nonzero(policy)
    assert np.all(j > 0)
    for bit in range(5):
        assert np.all(((j >> bit) & 1) <= ((c // 3**bit) % 3))
    u = times(total[i, c], policy[i, c, j, None])
    out = np.zeros((101, 32, 32), dtype=U64)
    np.add.at(out, (i, j), u)
    return out[:, SUBSETS[:, None], SUBSETS[:, None] & SUBSETS[None, :]]


def check_link(q, gates, table):
    """Unnormalized sums for all auxiliary configurations Y (denominator BASE^5)."""
    den = BASE**5
    shift = SCALE // UNIT
    counts = range(32)
    hit = [
        den - (BASE - q) ** s.bit_count() * BASE ** (5 - s.bit_count()) for s in counts
    ]
    weights = [q ** y.bit_count() * (BASE - q) ** (5 - y.bit_count()) for y in counts]
    avoid = [
        [
            (
                j,
                q ** y.bit_count()
                * (BASE - q) ** (5 - y.bit_count() - j.bit_count())
                * BASE ** j.bit_count(),
            )
            for j in range(1, 32)
            if not y & j
        ]
        for y in counts
    ]
    assert sum(weights) == den
    smallest = den * SCALE
    before = den * SCALE
    for i in range(101):
        a = int(gates[i + 1]) * shift
        entries = table[i].tolist()
        A = sum(row[0] for row in entries)
        assert 0 <= A <= SCALE
        for s in range(1, 32):
            F = A - sum(row[s] for row in entries) - PAD
            total = den * F - a * hit[s]
            before = min(before, den * F - (A + PAD) * hit[s])
            for y in range(1, 32):
                if y & s:
                    recovered = sum(w * entries[j][s] for j, w in avoid[y])
                    total -= max(0, weights[y] * (A + PAD - a) - recovered)
            if total <= 0:
                raise ValueError((q, i + 1, s, total))
            smallest = min(smallest, total)
    return tuple(u * 10**9 // (den * SCALE) for u in (smallest, before))


def certificates():
    # Each record starts with 102 gate numerators. A byte per bin
    # gives its deterministic action (zero if absent). Other entries contain
    # (entrance row, category, chosen subset, probability numerator).
    data = memoryview(zlib.decompress(base64.b85decode(DATA)))
    pos = 0
    for p in ENDPOINTS:
        gates = np.frombuffer(data, dtype="<u8", count=102, offset=pos)
        pos += 8 * 102
        if gates[0] != 0 or gates.max() > UNIT or gates[1:].min() == 0:
            raise ValueError("gate range")
        default = np.frombuffer(data, dtype="u1", count=101 * BINS, offset=pos).reshape(
            101, BINS
        )
        pos += default.size
        n = int.from_bytes(data[pos : pos + 4], "little")
        pos += 4
        items = np.frombuffer(
            data,
            dtype=[("i", "u1"), ("k", "u1"), ("j", "u1"), ("v", "<u4")],
            count=n,
            offset=pos,
        )
        pos += items.nbytes
        table = np.zeros((101, BINS, 32), dtype=U64)
        i, c = np.nonzero(default)
        table[i, c, default[i, c]] = UNIT
        table[items["i"], items["k"], items["j"]] = items["v"]
        assert table.max() <= UNIT and table.sum(axis=2).max() <= UNIT
        assert np.count_nonzero(table) == n + len(i)
        yield p, gates, table
    assert pos == len(data)


def main():
    if not __debug__:
        raise ArithmeticError("Run with assertions enabled")
    assert 6 * 8 * 7942215 + (SCALE >> 26) + (8 * 7 + 31) * BINS < PAD
    d = layout()
    q = BASE // 2
    print(
        "q and p in millionths, minimum gain and comparison without retained paths in billionths",
        file=sys.stderr,
    )
    for p, gates, policy in certificates():
        assert 0 < p < q
        table = moments(d, p, gates, policy)
        print(q, p, *check_link(q, gates, table), file=sys.stderr, flush=True)
        q = p
    print(json.dumps({"interval": ["1261/5000", str(Fraction(q, BASE))]}))


ENDPOINTS = [
    450000,
    432000,
    425000,
    422500,
    421300,
    420800,
    420550,
    420430,
    420385,
    420365,
    420356,
    420352,
    420351,
    420350,
]

# Only the proposed gates and action probabilities, never precomputed moments.
DATA = (
    b"c-rip2UrtH8^>qE5>l3BSz>@CE}$riAYwr&35cRWBnqO~P!xL?d*kdK%UKZ=&vGAjQ4~cz^{|U#@1mZ)aK_&CBZDB2"
    b"LMjA3A08*$CiBlbeP-Vu0D1pD2K>`h7S8MbIZPHVeRw5C7A~voF$RXwL*~lDo|7ym%fi$ORp!XT(fc+|mxUw3_b!u#"
    b"=iQI5kcE${?Eh01KD7w%EDPKATQx-%Mh<8U!<nuh7Ry4Dk9+@+g@YPZNtT5!{BO%;p`%s$8d=Cbn*`%|MtP^m!kri9"
    b"ZIOl6wQB8@g`1+=$H_uYg(~p=dG|fm%fdgezuzVcCp$-MmxWc=A4`{ozp+oOm4)<gGg4*Y$srSV$ihQ&4(^qO+jmab"
    b"FAHstZ_AK{jW4Z->3!?d6UOhcyu&J4SnttB82{jB&tW_hr8VI5qjOBw$-<30hr#cgJ<|)ObK26a2V~*6HYqUvV{I=T"
    b"hUpJXfVw*!+6vR1_F~a)S(tG?VHZr7<7pWGW%mAqvT#0<4Abl28V2LP8*cu$EVQ^02EV6`M?5@ct{M-+0A{1(&|Z=K"
    b";QbDhZo+t9m`k8Od;Z5mvT*p5B$&R@6RyMi|K~Xm9tUnd3cuIoNWd{!7%{XiJU%b=JOO{7_9^guzjggj%fiZ4d+w8k"
    b"E27`Sc&*0YggVb!{BaUKw=)8!>+V}F{GNmfA7MPH5#QkRk%vFP`@g<knJEkFetrR;>r?a0S(s6`C&2S_HfNuag}--|"
    b"WWjVIOE1X6b1NI{k%hxj!eBg)`>cZZKWugnrn5u*jZ-lGO*PKRLa%=+!sBPt65w%iayJ+buTbfdEIjTNavA3T`1q?p"
    b"t$zrT7orvxMLy)82No82XJr59-=pfEon2l?+uIlZK-k$4@KWw!-kE|As{awnBLtd8h{$v?xLlb!3kycBG;{M@U3jjp"
    b"+%q!C-!DO><{<BqinQ6<<|TuuSn>O}=YPn%L>0OuD7dGj2o*l1U4(g(L9S$T^E_QDB>%WnQVM0Nm81}8C7IBp<h*~m"
    b"lJhe#Knj^s_G`fZksnr8Cu0}RhlP`omqLN&DO46AB^M!3-^vBK*F0Zxo|V5}0tJ^qdCAzh(o9TbO@x_Q?%$6Od6E$%"
    b"FVmv=xmQ+AvDxqv_@NYD%9Bi3S%KU?0QlC{xqk&8Z1N?`n^MK45+fuuj}VwBk<3<Ca_$*SACd{>l1cqa&bKnil?f%I"
    b"`P%cVDNsCPf4>BZ<$2YT3kqyOd!c4o)_a5nRxXgtR4MsKyPW%1C}XQB85o&l1!Y-9^`)VeRkTE^Ya3-5Tl?xunUxJD"
    b"Sx~l;^9pkApQ-70$?yZLzSuIog}Nd?Bp1De!%KMH2TMzkC%Hlekej^RKlnkGR9jn+m$Bs<sk}>+qFzd|2>CEVexV2z"
    b"K9yU2QOYuQzGT$YG_Tgm{lF}cTvCmV<^LL3zIMXWGS4Wy{DkoerBI7TN=1YvHUUZ{=XRuXRp&}5Cb>v|Ls7>5-r+=w"
    b"^s%8)NN5y!$;ymE<X<9`OD5zZ)IMY9CR=UEsPeLm7PYdn6soAcfL4-$R%MxyUzSx!X2?s<voeAd?qlbskW`WnwKIxA"
    b"tgNGCi{g^iHwq{#$*MDUfgNG>^`pkllWhJYW8;N?4J+hFy;`&^E30jQ%IXU!svK<cYXE_!HFlole5LY|i`CdgCCjy6"
    b"`6<+*f>kY9(+Ep!q!hHvdAV9)yDZbIq%tqmj4HFTvUV9LtjzP90ELx<GF^n~Mk-IT7LAmm-j@oas7QvYOUm12?IP5)"
    b"kpe1fY`l<UeYGhDs<BJc%34d-SF879SYZkZm*u?ih0?MNFLAhB3|7<yHTL(3AZ2~*ycu1&0t@nzp<+Z|^fxRPp|TMo"
    b"RpQ`LbIJ0T@+6aTDJ&QPQ7UvPzeFm@HmY@LD*5|FkTP9L23f_d%vXEhqpC885h@#}XwxniNJfBMSynt=1`4O{<;Ke@"
    b"%Ccq^Z2owe&|_If3Qc4c{sVGne$>x$zXm8SnNX6kwaACcBx|3s3ro(csEbVM7HWwQ4Xi9LS+!9pWqDp(D{I>O0&35S"
    b";L2x3_;Rx%R7tZU0{KfSXGJLO`q(;81Zmyjl&`)7$|r&pR$uy-jOZvCXxPW5RQ9ofCVgx*M^br`74*K$m3KJJL5Wu8"
    b"sWEs2B@G^xNmg3Vt23<7wk#K~zEoyx^~-YMj7=(Um$kOCzNY&?q3J%JhSPneH>}X;pZtode2ty=56-m19YNN4AwT~E"
    b"RdhMH@S1PluL1IU-Ew{GVpI2^aHn0iWkx}#ohq86faXi;SYgR>8C$jFA0P517uS_vmh&VFN|MYkDp_HtUE?)+HqfTV"
    b"E-IN{SaP8PTVTrXACy#Ipim#Xh|)rHUj>x|kgE?h-bEmjjHr~16tgm_Tyn7*8>rtdE4MPCa{iD~V@dtTm{F^dRPph0"
    b"p%PcD#ulg?NokO=OKSBrUSC#~v7z+=Qh2k_kBqHG3N^Jdp_P?OY?qnZ_OVs8%RqU%3`*)_10{WIUO~)-1|#ynp&lix"
    b"o+2QMc8P)V4kswd%0RA<4U~69w37@BW@VtBmBBA>WsOEs29>N!Sq5rbS;Z~_JxNB2jigYutc<7_Jn~eIq<|(PDWH5!"
    b"N{e;99~}>cle(~Di51!qQmn&Sc;iIz4rkG_T%^NU$jU&`R27ixeHE_0<R`|J%@WH;Sb}6WP}<*6lCg_PR=7Q;a59Q@"
    b"I4RX#5xM%%Ms8>Z<T5r;+scKzBAEQxL7hH!zGR-<jvztNvaF_Lo*I&im1R(p<nNs>xr_~pW^9G46__H)eE9{M{EQ7s"
    b"%Gf|IV*}+G8z|4%K%=tE{=V>}EMs#FnXy4h85<~?a{wAz85FWIQw_=5Wo$}$#s(@S^E5BZN+sv7Nimfy!(qyo;Z&?V"
    b"@|3SU3iP`22=ut}sP^Cy&u^sUm*M2|AyC*7sWV=dFUxXs4(hhcg{+*Hv6&i51}Y`<G?WaKTUmF>K+eic4VTnGNlWT{"
    b"O_tP)HBvxP^`&r0UE!Rb(!Qu7D{Hi*uDUGqHQYs@Lb95>2vkT0ipsKf85>u=q^?C-28x!{)hx@Pbjva*FJ)Pc!6T-8"
    b"@QA5BMF2FMB2YGX1bUq!(EF?iP(w1%c73@tXGIJ*-3Qc@tlx<srsfkt3MG?jXKbLqxi6qdGAQfmK43`6r8eD%E1B*q"
    b"*H)IVu~|xLY+QL+Rw!AZry5(nX|pMZ^Vot?slI^0GPV|zy1<wuYu7HTBl#C;m&>-s{sq^hfL_<6)TyxzYGt6_L=aQ?"
    b"L=diI9vd$<#cc^xNLE@$6`i;Pa%Gv6Yoz!}W;j97jT1m;$-rQeDMgZjoMdGi$$(api;tI8Pkkuc1Z4?SjHEPrPYNin"
    b"v9*{Y07WG;6ix)GXJt_CtgP2Ys&w{aE3Cd~qiLix+O}FI<K_Q$1pS<nRV>3PS!@MGr|yf_Y>H~^ycF6f>2H9dl7Vu`"
    b"#RlN&FT)jI*DJKX4DuVPV!Qir<z12D8z(G*icx^-t_V=>WP{XGBL#HpeQ`?aiU8$}6i~1C1=Q|+0fY6vO1Z<SU&+8Q"
    b"Qv|?h=DvWkn(gP6OsOH6`IAaEl1W`qhLSb%(5U2f61><TtLTdcg<nK1?s`=DE89PQ7WH0xmtUf#RIJ`=@;V8w-1$|("
    b"YCBo%-3mq1eL%@FT(JsP*}gBnqHIGeufBl7CH123Rw&!|RgkecDmED8zwn}LhO_kdeHDpNx3Y|t`T|X{HG1tDDMr4F"
    b"v!6^dCD%)l_v)sRWR511`TDD|wU(?_hqK&nf&xYNW2@K^#ME$iAE%_<eX6JX^tB@hXgZSmC9ALUxTLO=WTTn7SGXu?"
    b"=)q&Tu(H+}yFmK^nUfe1QhCCso<PLC5sNMb0qFf((hWd@T6b~14J7!Z73b|i3{l6i$9j-Wj9X)S3uIFhJ3MeegpBYx"
    b"SGprY?uNn6%aB0Eft0%(BnX8kgUsQ{U{rRJAw*8y61-vv8MPhmVvJ$L^Tj<oFop?;-b>do;uv0%Mk^R`#231fm=Q-E"
    b"`+b?Mi3oZADA?6R#3ig#&zl4xt-sx!ZxUp_9tZ}QNO0E^Gb)+n5TB9EeI_}y$=5moXk$beuxKsX*y8VfecGcEymN<p"
    b"BpSnLewncpjiKV-jdn(3QFs(f)UMRi5sekdPMV64-Hxu4Ohw!#+2_Za2BJHyL)My#QH#l+>zIl$=@^qtQwiE`-AmL|"
    b"g8$jZ{F7-M@htYhT+?JCaLgl-X)>8U+4`VqHqju2;b)pn9o_cj08@m_=zO&YQ^Xy<vT8ij54-;1?`lj5YI4Q=52ghF"
    b"?EJD5GlFd3Xzj$zCYG#pzQW9=dUd|yY$ig!oe1w{CgOs68xqVU=+0h_lg%Xfict++%_4|}176iMOD3MT9T{YnOcMW_"
    b"wv#1BC$4Eak0n8!&c=0MNmy|&yn3@Fc!;op4=aM0A0M=o6+<*TbMP)JhT7pS60nkqO~?Kn!Ad5>>RV1{i;z>jVtm;m"
    b"ZtW#;8SG$mZ)3AawgjDX{8KDjf)DmYC$J+(+hc*A>=?pn{R}sD40W=R$03dgnci>18IFiMVnMh&M~sS|-X6)3pjS_W"
    b"|8XRERgZ6NIT7U5YyLi*7@|w&?3<hzYDJwPmAJl~FEz~lxdE*6wS)U}18~<<slRi@SisBsjkqxkcru29Cu7lDjc2#x"
    b"#tIzv4Ed9rOs=XtG?2TQxYA-?D0eg8dF#N<+*ID9$IXK<5#sG<o`8wChY!5$h6STj!*+MTg7HzCnykV45hjzX?7{lk"
    b"d>(VHF_uA`&gmA3Wl$bu!YXqi5}L*nnG3m_#ZM2K2Qs=^S8r(^ly@@79G(nD;mMhVsL#m|T!gF->*#=sxUDy>zJ-fX"
    b"kHMQW@EAr1i*Ym_LpZlNTm_F~4Cs9{4v(YeFK!TnXAmEA=G4M7C{uE9mW2=*6?e0jg^)WnrqU7%F`AX?f?5P2N7~)$"
    b"Wf5fV^{2xU3kjo($#juLZbs>!TE{|yFPobYNBA-ZdY>f;A>w@Cbw@(Tz2e7RO#~smt)4{^LFS8}S*;=@441A)P(p$R"
    b"UujgIkl-^9zsVqC7`OH>tV_gD4*q>l60xYuv5eY8tl(mO-&2;g(D+^J`dik*do*qHyQL7B?22!&6mrL$e-UmO$XeE;"
    b"31JzC&sxjzv=pP&_Eh_9DaI~0zHDL{jc#sUd#+_PFLe8<L6&h0cxN0nQ+8)E0q;yE;hh@@c;|+^I}Z>`W#4yz>Y4j}"
    b"BpapvnB1EbA`jCWydZ^Ko4}(uDMr2iB5RXk>`23$Q)Dpey(H%b8H^w9MOG$53HU%V0dGkr;Vl^iyd{H@-D2g93_I^I"
    b")5@DW)AiOcs~BpQ$u>``SQM+YqlQ(i;FRR+a;rE-omr-pt>UQ6p&xHpttG&R)?KXDlHZu?SMWp#V7=MG6LG)2<Fw?7"
    b"QLNtm89WJUzoOP~o&>+$C2IyRg4{WKmY{+V;eDBSwt|rRlrgSm1u^=`pA=OHLh5d>ZC@eC{ABY}w=3jk{r63}R)}F-"
    b"ys;svLJZ|nIXsFlLh3{}U&<G8GZVM><crbsAr02^C1}vtnxps<eCMRIQ~43(_*)<5@neYX;#PtD7^->N#&l~5UUvd9"
    b"$htj`J@(Bz>o_X5YPT#K3#NFg*HW7RyuJnQU=xh{HcGo@6U|GmySa%?GRe=Dy4eQeuGNz|+e+|8^S`XHjicV%W+Arm"
    b"f)lR-n@~ao3mZI@5^`T{nlp+Lqe;yUw523C>e}EBDmTA$P7>P%AvHXic6LGL7mk0pXD7i&$2`LAB8U;SSB2O`^P0`|"
    b"ST7JFR&E_)1VZk!b8F%R5`4$~U~54H*<*jzkAi4oo$awGK{Rgz_n^069+48iCq*z%AnDOqQqhaEtkUHx6=SH`>$}vi"
    b"7%#Z=cFeen$>dA(PZkwZdGDk_^XLHl%9Z6obTGbr(74fbG;d^`agFQ)@ox17iS2_~Z>Cys>|+=QB92?z$57oX@*?eH"
    b"QFs(9aNfRRy8T+>)a>3B9fU~3Q46X&2)Tbv?RUwcA(F!!c*dcjIr(9pyMq|D4q6-N(4Kc{$Xe7Pjta5qo#?QEaK5qO"
    b"xWfkCmCE6s4p)eG-@biwxMIVS(U}79Bi;76J4*11?B$IdBgpi=z1um)P*WFw#vNk?)xS8esU$?AcOEvaB;+Ord4H@F"
    b"gzR6t)v{8Mxqtf>|5lRVlH*$|R|+Q|?>H^298UU#v#81!>C1a6Z*U4H1+h&UJ4Nx=u!dcz5{Sq1m&aBSV;7iRdsZ1q"
    b"UyZ8MqDl_^;nnsPRWqnf=O4ALnoT^9?bxkqHbqQWo!}gRPd2GL%6ToB<gm40H6dbW|FCs6A@|;GoAuR#@%Xp4)vEhp"
    b"!}pmDsh&vxC8d}y0l348vrk+$^T*x$Gq8pq_Na=PV~se9gFE-Hkw{nF`QWl^08V^+FLXUlpD>y0<Q7W2cr|dJTdd&f"
    b"wAJg~j?;Y{CH-oO(c?Wo`qUI-o=Z&+)l4R{j*ahEGn=UQ_&`X_Z0ZExZ<~8KdGG8xfA{u0M}D`~?n(60;Z0|{KcxG5"
    b"HriOrm-7f~^0-zwSwF<vtyY%6A!AxKk8tw-F`q^rF;x4>tD1N$rqdj@I@b=ykG2>#u68&XZg##;op3U9&m-?Ti|M$o"
    b"qC0ic`CGDY^sUQA0p6)u-8gFTb+4s$vjn&AJ=|H(ms8bZ1HYaaYvA`_QN1Ysg?bLLo{k)_+O4IhFQ?0KUtiB;vgHJ%"
    b"W&J?>;;JLR)lVib<a|6(e>30Gg8Qkyl(yO*^u7VcTviQrZ;(jW?7J!6E0O-^XbA0fjy~{PR)SX!&5ryW?u{|mZ5hV)"
    b"_T>!P^f1v|jHMjye8)SPT-bW*ARkB0$JN;ve1dVecIz(rB$HF!ukwAQ^gf$gk9@s2{c1Zd^p)U)veC)DDf}k2|CuPv"
    b"Eo!rBY!OECnW4|V3R8K1I&6C{^23;w?8l2jiL_q!Y*9M@qi>YGpC1;?0Oo#~G!x0$>OYX$u(SDP{|WT&A#dmS$5DOv"
    b"KHS^T4>L=-AJs6Eu79K9jR1^Ur`}te058s;?7Ec$#F$;LOG^Smi3z@c*aW2Tdn~@=+Q<)kYxWpzB*CAH<EAu<qxO8<"
    b"zN|6EtZClwZsUOzd#12g<9NYBa_QE_>HNi2_Z|+!n9ifdy$h7!A8a3U15<hNpMJa0#1HE=__$q@3G|f|Y2~IEv$eN}"
    b"SJOC(w#d9MW}`?`(-z_Yyhg&XPvQymli&Y39puaT-<iMZpcH=Jt4-DhWeMi?Y=1Q<o2r!VWZujT8y1p&q*)SuS?u4X"
    b"S(YGc*60<%PFV1*$-%*iwDX(RCxes8rvt*4HFxA(d48lu^8kEI=VpI5kLForJz_LZqOT3=DF~rCQ6{8!NFcu2F{NQh"
    b"I{)ChxsxS+*s(9|R!Y+OGhWZX+ai?cwA`aoi$wbD##t^cLy78NC39OQ(!E|pRt^m%*vD&)4Sh(Tu=89M7KjIB9c6?)"
    b"5p2%+UtE}!9{x07RI5mSt*FFat&-@Mn_BvZyJ7e5FWeHIL%#|L4{jYwjCqjJwe>w(H0k2&HlYNoQ}FgSne>r<UmPR+"
    b"u)7zyy(2Q|8CjWswjD_?cyG6{ZLY;GZ?$jdggMn~@T^@D?Z3<YaeJDRIkHPs`y5*E?8U1Nz8p~H)x-|rr1!t$MID{6"
    b"v=M`1I;QaZzq(=>>BSl7w$C>5iD2~D7RjBQuo|X+i#nz7XVl2--5F!{Sj5@c`68X<IFKDha~3Doof##i=S=ii)y0cb"
    b"J?+rCE-Cz1D>BY@Wup%N3p&s>jlX2Uu*%Wxc~933+7g{ZFWxw=LN_ODxlppN+Y^CH%Ei6;6V&dLM)*TC-QO#NW#QJx"
    b"*L%srJxQkrLNwXC&68x|)kWr`W#O#TG4S|oyAxw&;p!I25V?18^^*m%FvfOCf-H<1wYH5c9MbVAMDyA2Is`-Ro_Vun"
    b"VeHpBOJrfqh=UNNS997t_<ZfhRUx9U|0?@<7=Nut5QX=-@fe7<dlEK(14O^oJ~JMo-8xNzh(5>u3lgD@md+5x*SqmM"
    b"_*@^y#LcoW9TP2uD79BR;B}|=|NKuDc1$_|QGIv%?||sO3ww`3M4e}t)hJnb<jP<e|Ew+v3uR&V)(2oZBx|0+c&27?"
    b";Pd}JXaRLMkWSqQQFu||5SjP(X*NXg-FNs0#y`}pCq&!1Jv;<;_B-|(ru*f*M5xQD@fe8Mn=ASU#((oz7DNNyda)j+"
    b"_Y-p{jDOf$5k&5JRA~mkXTs_vc>H(wjWC>(wh$ubQbl>`L7thy_?t|b4bglPg*DP-;a@E-!StO%8^JvB?fy}Ce14N9"
    b"jEA){6(adwFO7ofxF4|$-WSoYB8-3CZXBZau8KCp-{HybRxsYcHr7z*F_F_>vhZlv12De+$xGmKX<J4>1YeiTJ@ENj"
    b"M=as}{p*`T^dQ$J20r&{$W(~vTe200=dUNvgGfN$VKa#6Yw9}tDEz)Lub@t|{{_PDf4}M>e7?(VTljsSwl;&P!1tf8"
    b"!1&lnQ82z1+4UiUZ{i^Wh8e9aA@Wc9%^xEFPGx3h>J6y}@{xL|Zb&_#Z=@b!D5M@x6Sig`@|YeYEQHiU6eIQW-HI1s"
    b"MCd@kBlL~b1KPPfMDiDGk$k_rh{gBw+yYPP;D^gz4GDNeQG^tce}+&yg_LqeAEBxLKcv7JUcUEAXzuS;<`%Fo5cM-Q"
    b"r6jZEO==PvuA&z_l@}oae<(s7AKO1KQcr!!MIBBfKy9QRTF804LT7lTjMO94pa>ROmM>V!0|1xz5MPqN{9=A6<-Lu{"
    b"d!PYIJRy-vBp1BFuh5rg$!^8-np!iYh-5`by&s;`K?z7bLPG)`P!3xwh>(zrkWel;&&q^KaANVYtjL!qC|rFZYFSye"
    b"zkE=VzkE_TU#_qz3FYri7Wc?i#L9}wask}67$P9g&~gw|Lb)GGW#x;|s`^sRu_=#xy481v2lVS!yeI>+NR17OY;Z=E"
    b"NY==$IM5uar!fRoHF-=0pb60u(4;BuLp$g38c`86K<a_wmkJhaNv&`n+9CA_?O<yKe?{0Aa+HtaR#r?aA{Dv#0{KQ!"
    b"yaz;uy;L&#C?z$3iq35@CRK6rnC8yo<(X8#2q}V^R9`?z^<_{hf_A<<RZ<atNG=LNEh1S_ADgRSSfSE=sUeVh+SS+^"
    b"xnsdK*>A$v!2=D@#7V6#gp(quTOHUJDxB16<fwyCNtV!2GE--cjeL!*wUrGkSyp`&aYc+4hq{<6#c*k2WkR{Xd{vi}"
    b"H&R*xjn&)wD(|C|QxZ~7p))*6xf?=CiNiB3oZ$iG&hUU<{r>^oB&+cMN9slqRK43*YiD>R`v2o==*v?fQcv%`JhgUT"
    b"s#-En?sW=HB^N8pKndL!Xo~yLHe;*9id4TW7jC~m>9Qhqw{qbW7QC`dX=r7j$jXIlY(2KidA%==k{X+(<dTj~chr2-"
    b"y%bz4VLEg;fx$YQswI~>)CCw|?#uXHD`~;L0ET5>=#y|#xVF)K=RTo^l?_cRDig_MN$4KU=)Pry)C0x(y#_<-0r@x2"
    b"^oP^~`bO%3qLM)|lvz=vo_vIqvL39;cc3|%WNh`3dbCQU9xxbE4`@XZEZN7lO36TT$)xi2Wi2U!x*_$H4IYaj^?>F`"
    b"y<&ZA^^tnTCdPrjB?IG=Oske$Mz4yh`3^KNq&pV0R9+$kYDfk@mt;-5BA`5Ypi%vDKPW|aEdN<qkCK5_RyM?VS%cTU"
    b"OG4@?Zix(x)B~Cz^?*v^6VMQ;$0^B$L#dI+cn0wQr~2i7eUZn2F-z72si(lTl1ikWvWyM%nz5B)3Ckj5gYuKH)fqgJ"
    b"DkTGBkX#Z{59ol@<7<V~13Dn}RIfa$ScYTj!|4vcr0PpAOe&zpG8|CCm(x@-&_uG17%oyb$$CNRaZ2(g#nZPpDRtJD"
    b"fmTcEs3Pa_`dU&4hF?-wjno55sxN~g^(bwTdb%vBt5cSZ4XH=!6{*M2aOKe$+?Ohg(3pLO={ON&Xg6tC`J5v7&&uV+"
    b"8J->|g7oF`5S02nw(g$cwA)3%Dmx$BKtn4F^g$6cbjAjT_VTFjNnKDX)mItT*q8wpXw)gozf>btR+3p|z48eDv$95w"
    b"l!~3Ya!zV713RhJk#GXkbW$q^TSN6EnWwg7peMh)8cEh2sizUGNFAhJv36NIS`j5T=KwUcGAPeh20H8&!SxDtp??{u"
    b"%g==FDMvek$_u(j4}(Xw7h8dPNIgPrq@KbJjS7AZLn8HnK9G8Z{<yESp17|-e!<!>jg;!%7bwF<N<GQA4!tj)F-bO("
    b"xi3&EBPn1^?K04OBqh(JDqoUync>t$GWxT3MT*qeCB069m4wt&{W^)hkb1n5ka|ElQV-}GsaO1E-ePai<fqU^Nq+-q"
    b"g46?=AoV~=NIj+^q@Id-Y>u)`P{rQyQG0iv;ykZ>jowD(K3JvohE`?SpwoT8keic%!H{~S@h!H>FT<6xmCI@ix{gjZ"
    b"j2x+_kzWy}Cfim^-0B9j+8(1mQcvTNROzl(0OP2>^xokl^|#on_lY3Y<7Jj1S1XKs@QD3H(|x(0qh+3Dg~+1MYb<~W"
    b"*;Vgk3J`Ido~SDUfoP@oYu<u5LKYxGhG#c{6(ZywPq_OGX^cdB4@Z&47Kw*vd_saycrC~rUX$QM(uQ_IGKi|P#jTMH"
    b">gtfR^+;CUQI<e<#PDTQy%S`{5Fra6S|4JFxP5IN`7p%jkpnXm7}><s`!3OpY-$vBG0{YXqzSg}FcERZcUv?wX^Qj+"
    b"7<tU3sYU$0Y4uSdvMt1<H!9?YZ2P<z4MN^mZ~QMBWNvn8k0mO>T^-N0MduNlnoJ&x&J%>~9y7^Qgfuwdw#Zb(J?eL^"
    b"k7*#<gTG8*Dn^l;UJ<5Z>}#bX$)*xC<KXg*rV`v&)U}mq9N{=%{CLx3V)%xLNYi9;MtJfnW(Bl+S9?ol1?IBlxBq22"
    b"q3obpt(i{P+nqz#Get<3i6<v8McftR>c%qtu&kip?3odyh2tkXW<O$ny^3sRKbrw3{&{QWge`Po@yy21Z_y?lSwiH%"
    b"mE|W`Lav{4*Lo}odS__d6qW>^(dC9KD}qF_mxr+8h=?6sQ(19Ta<k>ZtYpGr@E!|RGI?uGV<}sROah*J*+TBvZ^s+4"
    b"gV8r%+1=O@yjtj1ls%b#GSKNG`yo-=jV)q7q)(lDdyp+9R*dj7XG`fW(+|Al_#<P@Zl`ek%_qILmv9;*k%t%E;WV~b"
    b"<=uzoh_Qx?XN~0q;|&k@M>uhW|IBGEIC0eeVI#M4l8Lzo*0kj$lY{&^{EsWaM@{Cx;)W9Gyam%SH`MWL`+b-YN%bGS"
    b"4HI&M_fHAIBxuizEgNAHe5uQpy;wGJdi*+9ESvK9t<8D!IL5X~+XKzxsF1PE)6L`2y3147na2xGb`5T0zLr=y*m{cj"
    b"TC($;N2AR*5YxwR%Q4@;8}VBRi3^b`HxeG;LhiN7-E46&O1ECU4VR$SvzprD68zE7UAOUYV(h=0R^s90B+IbQcnqUY"
    b"?VwtC9K&Kn^_qAbC7pihtc3{qt8&mx3lX>Bjh(|RB>1J>fU=08cD`MkU=b^D>M^>T#WW&dbg#V@(`@!lS<=WNi<lv7"
    b"xyd3+F#PW=VT2G_wYlR0LdcB_UEPleLT)#yFrEl9x8MEbH$sBfJ3F8)5kXAcg*gxr<hZ7<ZV}N0<~wr^5zTv*F>J7<"
    b"5aBMq5^pKwzV7YZ!%~d?uj7Y>mST)G=2;8NVEomqVaqI&33xJ@geNno8PhWAkr?V7QQ3yXn1_>ZJS3gbh;d=(NijNY"
    b"{=hn<7#lfYUM49)s~ie<A|?1WpAFZ^egxffU?Z}h&7Gz5_L9lOtjg{_WHLGQ#+gH8HW5QLBgkwj?*5MFR!&$`cRtt3"
    b"59@pHLu0E5Qp~bwW|d5Co<7)%$3{)2dA;Th6Vw_vYhi@|Ji3}sP=yGxlYhEHg;>GJ=cfbtLZsiGCoTCx?t;b@w(uqB"
    b"`xkzz`4W6Bebkg6PHwRAjN@kzPe)FB$Iqa6(?+taF=h;BpTt^9FZw+2gN-xZp!3>YHfel2#+7Y0Idt`jjn3Qpa@-$s"
    b"&f7-wCI>lRvyGvSp4{k6Vaz=hqSsSm?7`~np;R{YCOgC0&X+S__6HZcWb%5|=OKdJpJ!e3>w+Y@WxW<FD@yPy?1T#y"
    b"LkW+r=PWCx@>Y3#eoy;h4MRko=s3zDdbA~-&fnkn#Y_88;x@v+ZlBKQh0Tp}V57E2UQcxhz&E&>{Ldkgwzxawf@1)F"
    b"?)Lf#j>%-7C;b;Yrt|+Xv8_-k0G}QEb$X>9{BYNH5tTOcyGEt7uIz@<e_*XEuO)YxR+Ltj(r5PeXz3)uc?(AdIfaw)"
    b"EXM?=EWwg}Pv%z%#Ql$EU#KF+W)I2gUL~9iuxw{qMM_6ix!tL1I5~)#7*I8bK6ocn<m|~}TKZIX4#po$Z4go|08jiQ"
    b"Y;Lt2diQ~iPph-h>B0Xzte!-hcX{gJ;)F#_JUh!Ji9XW!>bx2e<n3B7g*B4sGZPXB*MU@5_QQ>?ne@o7Yb&_<VHeLw"
    b"*LO>zhgnTqQ!@a!S&;C1%}n}Loh4J;U2wBu*^S-9$;Z2Uk8+O}TmxU*yJu6aOxzaL3MVUubnja0A$|7Rmq3pIJnp3X"
    b"WRKjF9bSI(cp{ki#oM+v#$=gxCTowOse~Gz>V%VY7s;tQ59!C!cNOY7a$5Awh^^~{p}wQr)XlZuDKnpX&bZ`gx_>=i"
    b"&e03+rq{bj`%S*-?wL#m-`v3Qd`L$|q;>X`(j&)ZbgIur-^SLMQ$K^UUngYMm(rD3F`*4G<|)sUpBrQe`gQ$UsezQ9"
    b"^?t+=uV8#}%Rc+OBKe8O4|MU8(vO?%>*npt*|~q^C~q;g?(+K0-kbTT<AfORhxCJ5ZNB=j(H)=8PVfoDxApJ8$tM`E"
    b"+4WyLA1OU~1CQ`!quJLx3w+b~&ze~;_syXEHnvX?nlMJihf0J=v`_8nSA}W(v9&o@L~L|c@ajgQBzkohCr3Xv%B|6N"
    b"f?pc{T?U!rA3;W*%lzOkrEfhJzG~=%^}o}3cEcxvd+Bv<1+dYbz5D$cfHA)@-(LurK*t3>9TkwmzjNStn?@LOuV=Ne"
    b"MrnNOJCp7;4ka$9on78IiB6r&-XA!STCysR6_`ZF*O}EfFol2c*qEdyY;-01EvZQgA7#3~Y&w$uJ+!`0(=`6JiVL&E"
    b"PFRg`XHJNp2nJejeHTQcCs(t5gEHyx`xYCTMf0xw-gri{ILdbWlwHB0M3sn-p~3NjJ;SmsgQfKTgU|TQO&G(fr?zeG"
    b"h6S5+?%F(#^4OUW7(#Qd1;+Fb2_=s6yYvXjq$`|`?;&x*8V-rGliZ_^H3+)c!Vl|V7Sy#x5<MefkwZ%-EOcAY<d!LX"
    b"ejgYAP&Nu)JGg|7p@G2kMA$F^cXWeQVGrp<v*oM8o(QhY_MP0SJ+I#)@Aa)l(%WY;K7~7SqSyk@a49|L#N*7?CXA4P"
    b"opkFY`q7>(j5ai<<;v7;ZJr1wz4vvE$o*aF4euL~!ta(jd{kQ}Y)Z{LE^VcB{l&dcwQJAoaXrSVT_$a3({^Zknlr@o"
    b"&BgX9{OKG19^E0D*C1@*;SM?UftndtJ33*5U!B;{QA%@nJR21mPWFD@l^rRif2SBDIyqsTUqq&MlG2^_U+C7^86RzN"
    b"d{}2Gy>01c|0tSs&xu(h>LGpmR*;|z8+}#(%-k+gIx-<<Vb@&I^X{zanj5EM<do?4yw}~DuaB0}w*J@mcVnZ@Q|?ag"
    b"CZ&5Vsy!lqR`9vV!w=$72E7r>!qM*@^ng4vllOgP;o<?4ev^d{Ji3gOg$MetoCweF<G^FYdB!Zr4SUxR^30xvW<oxh"
    b"SG^{!AQ$UE2E1?O_<!Jc&guGg2IP4CJ>_><*yH9{$SWJ1I2S%&t+EjE#@<BUhg`FjiE%4s;U%J4k}OOd_!9EH0?jbU"
    b"QS)vfo)7t5S*_srM$XNG_b;5A_gua9-s@nxyK-QBWNQ0AWZ{-KajW3>ZtV%VVPDWN$ie!2C<gMzI1NLG%0l0Vd>H@4"
    b"4sBriT>XMzIucHeh4Gx4y%@&t<j#h?v)y6}^2Q!Zq%eN&!V#MwFRS}F82^@GT*w2v$r!u{a?fri!*pMYc7?j;P+uS?"
    b"Z6TQ#|El&KAcw8Wej$u+^55n#{yOMocz!#21)iT2Qx$T=s-0*E!{N<5AdfAwYDIYe$WCh@*R5hwwXL$SCvgDkT-zZA"
    b"rf*5oLwJ9M;oaadQ8yLFAJV!r<eqhH`5vCXj0zzq?De$6@cfCyLy!|zmD>vbj;B|=hw<7~+6;MUyIsygK3Rhg{b9N!"
    b"vB5j@xOJ7``DPo(KrY(hY6<ZEqx;wFmW9p}E5fk*D?i8^a~Y5dkFPVEK|a}vsz=~+$5<U8&#XSt4eC4}crfq#ua1WI"
    b"`}NuY)5+fS4D#4o|8EYAZ+-Afczx=p`|$YX_QNn-V0!~{(zfp4Lax~u-sYofa?H3Ta?DUYam)zg;F!s{C_h}$BPF_`"
    b"*NDMI=$m6EC@qc|_{lhCT;vDG%pAe<G=ArpK`M@n9)sl5y?{pfP$9RcAOirMIcC~enOneEK=O6vd+dfb)-+>N%8>|^"
    b"l009cl~uq)h(av5BJ<Wrad%uyIjC1b#s+F|%oMug(i#z?nqvm^#4#%-xqwlImBcYqjeD}umSaY0%P|8waLj;mjv1~k"
    b"$Bfp5V+IVwF)Jh){lPISE*UMTzKUjSpd8Q#6k*4Jq9r5sX?27g7>$tghg~AA4k%gi*3`A03Qu^dUF%UATG>WxXQ)N2"
    b"Ec<{KDa$|F<sVkgJFm8t)np%O$0XE9vige&xRM>>m|i(%dURi1!Yhe+s^v)<Kw}V)n!FTEIc6%*9NL0_6ugD0BO-=W"
    b"gNj3!WaSd!A$p|ZsNkg(=a?yCACbz9QX<Dppb4$6#0bm8eRVMk1SPjeNf#^Y031MyW$Z$Lz9J*3+z)7RDozoMu$t&L"
    b"pd7YIs6oXc6w&H{7PLAAxF<xO+*N42%vH@X;~Ab~rlR^HR71V=gl<C>q1%8VYiuot6`FI*KzYDQlrnHYea3=7z3NLv"
    b"NhuTHfHEudbi+#MC>dzjF6)SH(>twB&s`Dq_8aPpW2TY2R`64B%=F@Pji-atHCj(j*MKHY*EHH<2@K3JV;UdF3@G84"
    b"0i8K!3{5gNP@7|>4A7_P-eDa%X6j^Y<F~RNIc7{n95Z>S7pu@E9SK*uyVg_P`vS%d^(vDNC(|&Jf9^gu&=bc@Bgq2e"
    b"L$?_^V+*tb^q~fptal$6e61xLH^&UftyX~2<(L5jaLho_7f*qD95bLE$4v1Aav5>VfMGahz=%0!pls1?ny);vbmN$5"
    b"{5G&w95Y}rj+qfkrd3NWZ>|EsPs%X^Wha@Vd0Ey=R|FWq%dg<q^MPUHPS-$Lmu1Y595dCDONV2I%6TBe6tW}aIA+Cq"
    b"Up$o@GX;(=O5&ISttQ45w|XVvo-}p)p)cH1iEclD!EjHQ0dP<1cskJ(_XKqCGpCwkrpy^?aep>iWo)3=j7@2qu|XMS"
    b"Y`Ro3HYhEQnHCvacNabytvsr;42K(R8BUKJGkL<5n#*u3O`u+S@pM8O8OIEi#4+RRiG9R3nB?-yF%xLZF*96QrnKrT"
    b"8I)tD5!8!g_$75sp<XJy7OBYCs2XLNr6I?RuQP^GMOoGu-B#ZG*#M(-)MT6_4Nyi@9PsPGLqOSqfXW=|MeD{((Zc1e"
    b";AipjYYbK{9gbOf#4!Fks}=h43~E$P%7I>MY`Q#DUqBx<Hu#CGY*ZXG?Y#V!%SK8=k_Mi?hf_z~6DVt_m--yD@+%pX"
    b"7RO9$M2ucIW=h@ptF$slk;_|UW!d<x42-f}rb~+=`-^z_rGF(N^e-)0$@((0=wd6b9>)xnDaTBU^<}2PIA(mUIA(fm"
    b"q<|)kltPXftI*Va`Ra;*vZKiUIvg{jn&C8_J)EUE-3Q7@GSHzb0<^$N{9=1Jjh15u6miTzsc_6V+POGW#4!V!aLj-X"
    b"95Ya^IA)ZdHbH@+y)U2-j#-({W9wyoS)<L#tg>sQ^iX}3w;4|TkS8_tMPMWxGhi@|nF=c#h+{@8*%1WP*xjd^V`d=S"
    b"6DZw2wwk>!puCUGEUmI!#=S2CPu&|W1pDW!u_+}rc0eA-taFgLH4q_x&78U!h`0@hjS5AC2zL9L1tR3WvacdVf{@R9"
    b"ms%o0<|d7L{)<TP_oCx6R$27P7dVnZCDz4XFht0}dfyH+MBI5NfHxzMF>ROmIffXWH2t^njBFxm+k)<lY$_?F-!hXx"
    b"eApTrU=oa5?fKoyq$RSja&n|eON+iYB379s5_2|(aZD2F!J(Vppx(&n-5V;R-rOlo!v8^iIaATiVpNE{I`r>gRLI4A"
    b"Ea#xPDI1NCL32|!<;7$)hoFvMjzx3m`<~S%n2L}NaeX6AMcg$p3s;$n(fd7zKQ$F&)Y2I|Qwdsq>^G*V1iv&1d@xNW"
    b"%r0KrW138E>Tt$`DMI#zdJkucxB;6F&tL|ioOy$Nm=biz@#9~a5`4C&C&G*&vM0@<nb|}j)#fTQn@YdGuBuree%J9Y"
    b"7qevY*es3@ON2N+6jfk}xY;%bpRj__*uk$Rvc}Nv&a*98Gl`5O)<V`y$~Wp=U)Dup>#6HKSr_RRwVjr-eK}2YqRiO="
    b"_|DWvfSpW^{UiMjM}#;WbiK|Iac_yvJ8{IAyW6gooM7~e_v!ka2%<};X#!3RAz5{!CnttViLAVoBPAx*df$N~rN?EN"
    b"t>Jocu-&WgaO0?Pm)vh+rpTUe-@ai2<h?8qBA%^}48nxm<LkZVVq(;O*}<=v7`xqFgkZtwZ=)E#m;|McP??wnzwdRw"
    b"4mMBls(yGoESZ3JCX?{a3_>z~)-Cf;Vs4ndxp^G5>W{X=&Eo|x)<5`w3z38oRmR{#Znx>zCgWms|F}^daS2N9vjVsT"
    b"&k1<;4G$%_)U6YE9OK@~3>!Ry@E?9|H=aT5pW)WTA^;a8RzWOc1rL4?^|pwk(r3NCMF^1=W6^4akh^u#r^|#Gt;4C$"
    b"AS5_?c9V#Rp}I`N4-&(Ogl7*%62k=DtZb(d#|iXl{S4wb{fT$X*HValHN8(*3c1Kf>ba#D#V$JxvlL@{_GFK<OeQAp"
    b"5Vy6=CMH&`<zksljk}t4krW~u9L?U7LT-5Wdoxmuo?Glbk`!ZKotum&qxi>JPsfwV1hQ`15Hgt@w*TBjD>mA~c3x8}"
    b"Cv5e))s9vX<kllpUtR$I#x`a+Zy?q1T(e%hc)_3ByN#^CMkn2*yemZUEA+c{r9!-*-+Q0he2jTL<=R&MFu@;#&rP?E"
    b"qdE*>TUaO3<f3_(tflmXz^~_Rd^x{euU*w97;ji(Tt%C6^p5y8F}A*(R)d>ev=w9KB9r;HF%+*_=v3PzdehK^Y81_}"
    b"9q@uliLt<1$5&Hn{3DIVt+F#=92{Sxid_!9f55-91vH0|y1+q@$~*PZc~-?xVijX2r(zssJ3c9?VjBPBkzv<qHrl5z"
    b"r!^f%)qQ)y#h#6ZR$b<A@5!>8)u4fW9QCU0gHaA_)II3cA%_4w$$8sWhjjk7@kvrgHoC-XZ@gmwzV@C|gkw6t&0$c#"
    b"QUHE_w@=eb;pBmgXS*vUlgs;UdRo~H8&l`S@XASaaQolCRZig_occxT6i(Ky;F#@{#y@klV>730%G$I4wJL#lhvog("
    b"RuN;**((#Pgp)(gE~r^WN=F{JDXtn$_IWgYT~#SvhrxO6?91sNII4|vFy4OO^;6Y6S!)pI>D6**4!v)9bti1co3l-;"
    b"C(%}~KH0c9VFTUxr(G7)83VQ*s$s$in8^yOv6xQowef+gCu_{<1(B{v^u2N42sabPw<BBIxh2u_AD@2amcnn>vOiHX"
    b"0MAMC6xX~*k4t^#;U0|lX^`E?J)C@7J?1y}Y$|y7yT<N0ba2I;^J|5Z&8v;>S1XZzKl}c64`+PIxL_xbXkI=4MLdrf"
    b"YWdB3b3NjyfvHmm)y9~AJv!d1wgjKCZ{U<VY;;zuJzMLHq@xyfYEah+n`7zUv#u{^%=9&{>t;|p7X910o--a+?cR%e"
    b"zMKSG>AZSUddc=BuRMJ@$Bz#<?itPVU%c_8=R>;IutBxz)0~zm;nnH~;&b}@G^?LMwTYVGQU4)b^=9we4V>|%T&uta"
    b"!vtA1c|#gV=^OTR2QOa^<5DAYFDboe)4qz{G^az$W>(&Tc<8Ic<GjU~a8;EL-Vf=0*H1L}p*aG}^h!RyoSv9zPoH31"
    b"*se;5kCa|nWrCS68+~?ZLoeSH{uXxSlfF{gi^%v_=!6Yf9(_}o#^1ZA(_v94u_9~gJ5d^cUPS6zKQ?-Ad8M^}QaZJQ"
    b"{Z)T9dcDPpcK%89`%WRY4cX}F%C>hKN@;%_yBfeoL!S0|5|G00T+6&)quir=W0{Ro`1jXY{Mp!(HMAX9&^V1B4$f^4"
    b"WTVMVxKjgD_#?tQU2VcfCoWn2q{(8s`r*cFo3hdLn|H1^O`=;~-{B&5!UjLMVJnu>Hh_0I$PIJdAruDrass9cgPPf~"
    b"`p#=xr`Z$1kp8W$gPkz{%pL6DP{QWsy3N5kG&|<@-R3msL7VZG&4ck&!L>2XrS#BA0p~(;^|@}^8ZweTJTdrNNE*Km"
    b")#JQ`jiRrU%_O;5e_Q?F7EV~)xTpPEB+)kWUsh_#MvpvmInmMy!+pJ~g|g8<ENiz3&7_ZuPp=KjwI6f)m#`fA>iT^v"
    b"TDf8OGyh!HN=hFyX}u%djy3<_-xtDjf4Y0iH@0S@gZ57eYAvO`1qb%D8A#o(%DK}<N>2#|$0FEh%T9@hBBZo5{m_xN"
    b"P8hizY1&pw51BoAV7vCbHyLl^+byOk^B&>tov;s^Yw_Ekqq|RT`nZD^XE^!Bw?hoodRw2sj!xLa(7*3?l+q&}j;S0u"
    b"kUFuV=AB3>J>b2#ZYL8)*AsF3I!S4XYn|4eo$-K1u4$dq`ES40xDZ8igr~nmMP*Q<j-S}kg^eZ!{k5`-l#ai;ZC_U>"
    b"tj(o>NnNG%xuk>^(RQqDm1cE}meL-#PYmp4!Z`2`r(riKO<KkJ=1-S(z0yS_3y*&?g@CV#zKgoc!U_Ld)JGQ9$hkdE"
    b"76wt5hRed)sjtS%!d(Z)!{hd~_CsLT@5lSb$-<6;YY<#@_<r3mS@@`XeF*kC&uRznKefnXIs|jwTr&@XssvLY;Ofx8"
    b"UGVv^F+mWN#d!A(g0;*x#IAs#sMLzfW#O#}ry&5V!-JutW#Q27eIa;jXO(F9y<vy<!~3hO$a{_{#Uc1<(g|l6Uwg+q"
    b"K-Y|zkq`hD(7Qo0ygpO_0aYN%6@sYd$DWUY@$K}6@$Y}~8%$rd;Ubuh_b2+mcuZgShVlFSEm#QkTzLc2_hI@~7{86b"
    b"XoD;q)ubtmzr*?c5U|y4##9I#V+zt>x@`a#K39L)EePz2AoJp{XlD<>U;&M)!}zE%kKui1YR1F!W9J-%=Lal(2#?z="
    b"W<U^EhgR1iNNmu?_wat_-IG^CaMiE}@cN!jBcaX<HeN7&c-Y)jS$I3D20VU#W;l#bY=Oaep0?fx&$E*5!uzJY90bo-"
    b"Zr2flveM0*@_xsOTVcEvwnamoV;09ipjX$rHR1Qx@puEDyXblpg163FSVHg?`mQCszv8e)5Fpm!)js%KtAI=h@?uNF"
    b";Q41`uR@?$+M@RGxq4M^LNM2?O(F;|bH6nTe*ar*3f>=AEdqX@ZOv&ADE8)+?LJvJjxi5jpI&_sJiZ^?5{9*#wmT>b"
    b"uY8>h!C_&$=)>yyrs66Ad~x%z1wSL;3xOOYB+oUwc@e<ZcSI6UpM#{#*|zS0FQO1TrC5Z7Hh?elUkvb7$Qv27vdrS&"
    b"0blvFE6D!Jy#r{Hu?vhs$nm%cO;T7G@I@2_d=;i$5o&uQ%ZCpjMW)}7ya|jvkM;TR0Yoiw9aShF7JRTNWG_N(e`zYv"
    b"Peh4?96bTPa5+C!d<_9#0=)vhKuMDGDKW*MKnR-8^+MGHd}#p%ve60(L>LnAg=_BQxJ1AgPz3k_r40B&6au~w#Z0q2"
    b"Uf++htQh?Sib|%6`aUei;{s}6+<=^9LW$(Ul{rz0fG>qU=SnQg@-LK=1_FE`W_cf&c~(Y1em^9?ZThY&pQ(ZrP$<=6"
    b"niVd~1>FOp5H5x&da1CNPy$9sC;@!Q_cwGzOeh3=amqK~E7xSj(NAceWJE#kMGG=E;1+AYfWZhkgnkJ*Mi2M`no~72"
    b"1&J`V1$?RIAZcfmJir$)4B!it7T`;xvTQ)WSFY8H1HRZl;J}6G(BJ#m-)UF*XMhHPFG6mQgNhWY27FP9>Um|7LE-8P"
    b"D5}2lbRmkWFWImHQC!T81Mp>2T7WN54gp`f^A^ex;0x6^;ESh*WPy6sS234Jy1Jz|dcYUZN^%)mnXj#t1%|`8l`i0m"
    b"D#^{Bpmg2r=^gOJ*Icrpy^+x+?LFlDbbv2q&J+!begc}KpMdfntO~%FI!rSKzF>6&d}*4o4Fve2^#S-|871Hg=%ZcM"
    b"Bj5|@wfALcz!#=-hg0v8HQH`zY=AFd;664e#SUj_0=|Gz0=_`$TG^&_QOTrUB@=Qll<UegGj70_3PMi#1$@!k0=_^g"
    b"0={s40KVw*5BLIV1HP#L0AEG}_yYd{zRCy+q>GnOs<fOO69#ssSbk|&zaZeN6lhn}e}FIjIbZ`?y+f~~V^qE_zF_72"
    b"R2ePci&t&|UqF8xB)!nCia20X<N^dYKEM~y%>f(Jm;hfu=ZyW+1HLr1GOC<hr>SI8+p-LFgZ1eb@P+@RfG=I3K!yf<"
    b"0mB2nfaXvjTu;kzDxg51OaWiOXaHYjxTIcIWm)NL&o2-70tP6{hFDUk^|Xrs7?O4cj1@j$<lei%&nUTUCxRHihWBnA"
    b"(NC<hvoim`N!{{8$f3)dCw^Ah)!1dlTVR!SBV|;G3H{Qp=>HHCKPjJ3qZ%9h0<gZ)2Yi)Z-hz&RFHo+%gsQP08&kN`"
    b"Nzo=K;{<#eE@Nv1_>y<2{?h}#XyXQamDBAp|8+&meDGM76G2MWmx0j$z6hfPeBs6o_yYO>e5unF0VVamfbjvoSU*>X"
    b")2IMnK(946Py!#&aZ;C6-Wn-j$nkRN%zgcQ?J{k!xvx?Kd;v`WU%<!!U%2LgFP`xMz8KoRXrK$=%b=T}fRf(Ve}FGk"
    b"?e~|<77C=@45y}0And0Ad?|CkpwaHWvITtc<p5tmPk=9Vwyol&vb(P|0bf4{2dT{Qs^w+1;wPE9&mTz{58w+JW+YXR"
    b"u|4ttUo+5kW<bb&YkiZAG)5+#HO)X8Ta2su(H99qmP~l;hXk4Tisc_bB={dSDn=p$iGGVCZz2P!1-(~QLNbUif<Jwb"
    b"42p5L-64hud1~_T6hp-2eYUC12xP2j?YoB|MqB%JiD6_D|2zG4C?lI{>w(NNX^zYco;uB>xy7*5Q6o)ai2q%iNt(n^"
    b"ZL18+L46s2E)8R#5*$gIGz^U=uHQOV1C19rIn=*kDnefUUdhf>#KrpGyk{y#KM+Y-reduBMNf`tGO;LwT4<U~2Ih1&"
    b"G0i64-oEpjX*R{Sr^hoz$dPJqXD~%vugmP=%mDOCw6%aKLAS=9Kf{#ZEhf0SGqZ`*`nDUG*;Mec2jOM`c!b~c)n>`0"
    b"%lY%(EI0Isp!z$O5b55cjT1}AUAA@Ibyf`3*=ErkRvghPqQ@v!9JMhyekv=4@IQ4ho0Y=fUt8qJ_GF<U7mu-HsOfjz"
    b"`mz)05zC#Xb0p|JpO7t_7~<%xuR}R8)a!L?+H#VJOp9Q1P7+;5n);G!!Q52AXCXI~81eBD7t8(HkAE(~a=+HJT`x?6"
    b"ZhG}P3zOhs7`GOdL7Z9=x&X^2EFbN(#<Hn@t%Dw!2jE>6JNlW263H7*S2K?n{Py`$tod59)1ku;a3R9KR&OOP<UX!)"
    b"qBAZ=XN(^w!UqyVc!TEQag0?bno96wVna$bCZ0@&OD=!FGYIYg@k2a=dObhQ#v%Z(dUm9PMI6QRdv(epk$#fNPA7!O"
    b";7BVLA>__k_3RxHgt)u)G$(@0&zxKOl91qjpFO>a7%I?Vr5TY!tm@jR4v|AgF5jDJX@=|@6m#Fw%p_oL9Azm+mq(m#"
    b"WSLB6r|>seW)qH+n71vnsqC>I>`5W=dvoh6q>$Tx`y*#kj4n)_n?Q=Ot*;N(A|+@$zxZHMg8zA-M=F_2EZFs~E}2Xw"
    b"*>I*>nJ~U2FzQ-4VXs!T=2-b*<dRP)F96TE5*5x%q}Pv``Gj|zo^|@%h6-#nxp&yO3Ii#m+r5AaoB78&dHs(cfP)>+"
    b"nfz#8Z>;iNer{&Kp5WGrwA<B?q1G8x;)ILOt)=w6sdEn4Fd59<@o#NNwC<yE9c@y1o0<<iW$Vj{dVF$`Z8UGatLrh_"
    b"BpPi_{behqkqbxDDVp=w(afrp7(20f_ZTXPW_+tz)6SPu*M^Z`mqWLm_S#H9b6#6*!v&diGsiwxDuxms_qqxz#!>Yi"
    b"-KkPBjX%P6*8-Z2_6l^jr~R-Nn|gepGimH{YcqQ`y2$-Yuze_T;l-b9`w4VvqD!;`8*R7xg`Yz@|H7ZFNJlp6lC^Gw"
    b"V*tLUW<qPnbbigokqs&Z;3mxut*^9!*WWY#Tjg-_Vy*XeE3YLP+kMf>QaW|0y}463dG>XSyH4r+t@Er~I%QLnLG{^H"
    b"0`Zt0??bDIv09DCPp%S9ZhetpQ$<Sub8?$yRWTMhVbiv%xxZ4+caNRzSPhWs?VK;tH3pBvt9i0ste!HVS`K}wQW90&"
    b"31e)C@UNc6A3np!$;An)R(Zz(m&J5&JDhMy<G(wc(XxgUhWs_(rN&}f{CrS%S0~K>Uy-+K3cs@WQg=5KM*C~$+q-$P"
    b"mTha?)Gdj2-Enei%>X?5^|s`iNpuGB=wJ6>oYB2vRrhdGl6ii-dk!tazxJyYPIih2np7*3ejDtb?%~U6H8o_SM>OxS"
    b"Xv;2-3@Ti>;biUhyxJLeR@P3W&kUXNybc>>L=hY7jHIg^Y`3NENIEKbS?#)U)Z8)8Cf3c(Qf>!)>-lo}W~R)pmqBGb"
    b"IAmH+N`HH}`l2Vz*}Z0&iDw{w&wR@+&uCt&mk}AB$>gqvBe&G2Iqc(YYSiD%_p6OAt)D?n&LWcPOX&$S673r}<4wo;"
    b"4sDP@?VH<XWdkYQA$E?)E1bla;=W!|x?1lZk=`_Co%xwM-hsG)xjV*NjIGH`|LpxlF!NijBp;en&3SKgA79S60d}}g"
    b"Fy5%=`awRM`Bz`Pob1a+?fB*?zDabG-nT{y+2|dYn{44?`rn<uj~Ax#(@$RbN5n=`gcIk9Quw{*6aV_L(MtCBX81|z"
    b"S(9fy^k<`HtJD4bp9pGHX%ybjla=}JsYwlUA5Z562e8q@UYoxJB+-s%Z$E5g!f5xUx^<()v|G@6@5Uw!msYIM#%%OH"
    b")yu7M65S<mTbDpKx>4M3P~c)(LN|$O!bW!|xV>s3rL)HJUo>T-sW($@Hcg`6)ZKJa?1XJQ{K-QsrSF*6+Z|-bn&!vx"
    b"3G(G+ym)Ed%#Jm`;~u+aQhNW57H5N<aSw5YzQJOw$6*Uzu$2DGGl*zz$8tKed0z8i{I_=px;B^6FVA0>hJ+FuamK-r"
    b"G=8|*UsWY+bSknSR<f9Wuz1?s7Hl*lEofkiCxUw0+%LCu!X7P*wraVUzA!v%awr?!`BzBW&`kR2tu(VRJJx`U?O0(?"
    b"1bg^xl3LlZu1#C@ww07VF#OS@a8K4)FZQ(X+=4J|-Qw0x*rm}vQ(B*+1;;y|X~RZ8tX;6Ujg)R=zx;Cq8y#@;+Kh-a"
    b"eq!+QDQ%rFPV>Dz+e&F>+V~#r+VhU|U69&t0ZncBRKL9wHiy}U(f%A=?c{2&4kPJ3!;yU*F4EN`ZT{%!gf$t$dE8M-"
    b"x8YAWiyTScdiAJgq?EpSVbrlsG$(1o_8Og}^wp<r@XqadkC#55*g2EFGAL3UMRTr=`8GZ(gZiD=*{2H|<)<C_y^ECg"
    b"od^V7O&HvNU+?WIrQdGvG&0(bRVkPr6)mNGK5h!{wt&9jz)kEXrFZTgyexm-Dt5+rAtV+Jw{8kaSScgA$-=)6ihIk#"
    b"$7^Peg+wB5w_%Wg)Br%zmeY{zp|bD~b|*;A^5pNC1<6jSvmtS+Pd$@RS?H4aH+=48??dqZd7ti2g+!xkW{_a@;;{&l"
    b"wT`5_%!WhFGne4=eJw&DiR;{m^NEmLl^l~G3;Qpr4T(`rvo4H;#HcN)kbrfx>2^r2n!djRBw^K(o`lcszBmvPn6`f!"
    b"3cs(-i$r+6Ip-`Sab5ke{7+f9?9_Njin3Yu2P8se`PCRK3zyd%4&(2ea}eswj-3S4!SA{g#*-QHH;kWmx99JW%=EN5"
    b"Oy8KHu8@=!7q)sGBs_gy599ChPhCiYa&bEe$zOv#7*KE53z3kp^#*tOLl%;b=`j9lk7FUBi}QRqOs~)DhA{qH^S;6J"
    b"^?I7a@9EEO0!di+(OxjzGAnc&Bx{LV!u!WBx&h;Tb+#oWXl>g557c>R`U;pnw=En<q{`sWhsUX=cVPUFL#Cxbl2wo+"
    b"JZ{{p6THu@*;9D_rSLH%R<)`%4gQXY?J8}Sg*kh(VEDxD4J30hCa-|$LT(L%=~|u86rNwZbu}blwd%VQ-k-7S03>iN"
    b"dE*B|-jgUu*7`Q?JUmWl+z%4As--=H&wUV2{7V+De3eHMllHv~b*-&CAKq_$;|NUWs8KAKPWS1XV0@3HOi1#&5)2^8"
    b">*$`l@Vt-zH%RW<_tF&-w}hO_8CsIIe!Na4N7@2LM%n_}k+#0$w2BU^zkACE-x*A@OF$jcRxwHxp&J;hScHWqPjn`2"
    b"Aq7AO{8uDx<-=>fleWwYIaG&iHMKJ~$cLEFMM+x)U@Ss&(pE844OP@zK2XQXTto?J3n_jHlq^}^C_p!(6pN53^c$AI"
    b"q|+a13svqgN^6(+1|e;kK-@zCl&65S#RhqhxPl^FNHX%BjaYD|kYrM23W0J*--L1old=d^leUQRK-v;0+S+75(v}$l"
    b"3R_t<X)CW?Ru4N>Ai1EeB;?-1RZ*4;7)&yxMP5Alk_%dMLJp@@vVVB}k+$^i{LQeWErr!r9!{$;+T%yNtQl!bnHy~z"
    b"72GjJ5fX(WEYMX@V-rOs6G|2}wA)3aK4}Y-5z#}bw_&BEEoIym*eG*Bsgbs{gE|p<@;0mvX$zD$(iW;MX-lDG-RV4p"
    b"63K*0&Z#;)HRi8F+CrdY#1s@-dC#|UK4}Xnx`+AuCGef#3>5g3CX|!5<lj0W)Fy2aMXg-yDMF5BODH96AxbhfSHAix"
    b"LZ+6l*-EkcvMH(hqJBNn7SJ3>#L;TA0a-@=;Wc&FsdokwFna71C>6Mv9>E7jC|O4<mkwzQXyPMFJJME(JL2U1AZhI*"
    b"%W!VNfO687zI><}l(c0C?36K+wwT6B+9LHQS-Y|fbjaA0R=ZnCW#mEiNL!_!v5lOx#Z;sBrC-vP;oj`lBX+7Zy(by8"
    b"!wHOXLvJa-#f*fs1@tl92g<a=smr!)LJi3R<0Eb9f{@d{WaB1n0Xb9+DF37_P##EIKp&(n@E>Wb)Ja<mxs^wz=A<p$"
    b"$VgiykC%;ju~pA-F{AWQYKWKFL0P{+R{HPn>nNF}S6>|ec~3HgQ&ymS>Yn*4Ib}u5&dE$^yWUkq+F}|dX-l;)4r3;5"
    b"sX)6@rAFr|1SC>8-G^z{$2L4%43sHpOWxxOPiNAW!i;U4q%Bfg(w3$kS8NQHu{9k$l6uP629#XtbRO^@Y0EfBTg?AR"
    b"TS}JHjUi*}zNC(px3Wx?U0F6XX-jW@b##zyAkvnma4}F$NLxTR@B#nl@+oZyPiO`mFN2=~E>_A@1f@2^S;{W)f2Qd^"
    b"EjCVoQuJzQoEh6VNn3_)q{_U;#(s(!&a(0;4Rr2`@P7)t1t>dEATW+b>SrZwmA>R+b6=&;dZ5e5cO|WQion2l3u7j2"
    b"DW3XJH1}oXq%H6tX{%IfY)v;#=z^W1^h%~K^Nkby|43U#+~G6|$-fe53+PPR;;7w7sqTuXL)rpA1!;@^^+;PkO}nfk"
    b"X$u(4S$g@M`_co^qkKvR`jA{+cIxuWKWR(Z>m*u}wt&7#TR?NtRzV8&NZL|ZQvM@t=|bAVN_U2{)M{+>XQ%UM^r8Xw"
    b"^VQgDY=SaE(iSinX$$B;+5-A>vSA3)RvEr0RSF9<zzE)x(idq97?`xB$H60Q1eoTZn}AvPH}sWxmX)AGKel`bB={`T"
    b"EjA#V_-I1i1KE`6=lgbu2<f`)%nU@tUEbY&IMNJZ_U*U`X=eUm;p#q!1o!CIb25@ioLMCtgJja~k$+D{vWU$Ohd)HJ"
    b"1fe!FY#1WM&%eo2hKPG$|85>5ka65G=LkcLQaf*lF|r8>8j!-srcyrblbEzb!uFXkO<G!P3i$lNB!=)lJUhrFhC1v$"
    b"WT(j(A~O2)3zISQszeXmB!}p-?anZh9C}3vJrfN=My(yy2Mscx+J5RHv?a3ZAGa20ON*uz&uv9xiF@fWozPf;U0~cF"
    b"XdLml=|+Dvj^giXwck{P9Q{<+%2dQ{fS!D2Dn`9L1DcqMF+8Z3iD@!1c%|)L(`52g)!vwCHgRTmGr}~Ra&NNZIkOge"
    b"{^(98W-Z*cLC|%k5ZT%PN*Ghfb)O+^!4#uyd$C3{#n}Iryqm%tNbKCdU=(v873AM<Dl?g2KYcTinM}UramJYi;K@T4"
    b"k1&fDjQeeW3d;>`mDr*(%MGjjKW8775UEaW<*|g^OZQtmWyPXGUQi+{R`B=Jozbi~B5CgDbF4TjYLJN=+n009@mNK6"
    b"9Cgld!Jixva(?RBSsW49byUrv95Hsfb9GNnFuFS8i;U%E()5i3Cyog19x{a!M{QoVZ8RsD@Y>LMF(;Wk627uGM@qPM"
    b"Sn0`;(&yK7KF;;xxU`M7<%SYt8gPbUBIL_+JOdMP8N>@;OoBE&-u)mZ!MlOiwpcRpIni-0mQ0#NXAd$Dz?l_;2AfBa"
    b"ZKp+Z%-51jo|^oN3z1{Yr^&dGTmJ(u0vDsm$|ihVf+k)Z>4i)1XqRb6@Hoao)<0rAn;7B#z80QMO+RCnWx+;Y?y!im"
    b"h@)PAu%BWPFGz^3X+?+-ug7}>2od)PztKLT39>lLVJp$ZqIa!ZEeHu7$(OK+F*LvK#m7V}I=@e310shQ-10zoB8Q%{"
    b"#c!FV84~a5W@Bk)(&PBKhnBvKi;rVXEPXk@x#U<_CKI)eJnlgXksYhnT_lCvW|3`NNHNwZDk+$hp#3s!-jfo1L7j(Y"
    b"WHQnFuOUukGWk~{$0=ks;XQg5pUkEXPZ|2y%7l^nq$g&TNlzKla5ygjKjnHem=`aIMV{F4j?>o59n&kY(J|h>dnyFr"
    b"(NjWpS4gDO*I!Giuz~j(ts2P>z<cZ+;lLkAS^76}=En+R26`Q^#+dbo)bC;~rKM&OJ#2hAq5%n&Yy$B9y&a#~oTGbp"
    b"Iy%~x=H$5AZnE{|?Afzni>(;jey(w6TPb}t^x*@F<{S<=Vor&%bL~@GP%)G_T79EkZtgj_d$?T=y@Pl?LqK!rzW3OI"
    b"OnUeo7oUo3bTRb?tr$v3r);cTF^!*4J*aQROuAm@iNDco^z}s7cJw_uAu{BPJ<ZwM+<|59gbf=&{$`&^Z%Mvu?!ZRF"
    b"AKN)OET$VZ&+6b9faeS!oZ^^7cd686Vx<85`jzyFm6FMxwVqU~98OlVZ|PAviFV{n+*dh;9}zX`no~Gw*0RU#|Fd@="
    b"U`=an0DzM=Eo~Y?T55$-4j@GkR9t`pEs9JF1r$ZV0V0YM_uhNq7R9UL7Pq)?FWln(af@3NMdRN3(^Ch^kZsZ4=RSsv"
    b"p62U0StrT&N_U6`E*@+xO%vOMEv;nXPVQVZPG;dnJbAcyrbVE@#iqBl1r3%@7(!L{B3|#B)wVJX(iXM6Ww}f+X=!8y"
    b"OByWeb#A?tE4gGM=dM*McxW>{v5J)F;e^$wLW97nLFcVqh}&*@=d5XPguHgyMoQSGT(Gf;7H1?ATdGQl_?mAUR80qN"
    b"HuE-AlM-+Do^`Jl3+9^)^RF%?x=PbJRgVWLuH%Q<DoB2}2p!u%!K!)hd)p?8nhihjum%@vaB+E`8uI`i&2L;YP;h9k"
    b"Ur5bl@d}T3D{BEfemqZF%Zu=scPy&5l&ERgomV?Xygb_eO&uxW=6u4a&OGp_*Y(<V&iEYB=^1vZV31R-5IY*Qj80u-"
    b"5AcWu51QJ$lePD^vayd41`W;(vQH3n28_uL0C)ADThpPPi05(G)qw^TI#jW#8zc6a9yhZt4PM*qGpWaBEDR2@t(OXH"
    b"hEzZ6=uX~i)Vr}`viQHM3feJ4a%GOL%rO(3U3X)*6Tm%N)(dxX#=XO?={PCKwH;-yPRZhpb9ZJqbFr%nMT?wc!CtrL"
    b"o-!_`xX{c+77yII1T~chQ2vu{w~)tzyPcHvUAWjb+nUQ=XfVdyWNUpcHuZ3ix%H#Po8!XzH3*;_KR-xmkPgg7>Qr)N"
    b"G6WaAIj&r+%aDbOUE@LGhbNU?lSD0-Z(HAxi|tLa-`y}Cgx<Zj&MjIDUM(?qqrvLWPoBGTu^#q!o4Ch<dz~*&a8D9N"
    b"nH~)AU@{(b=`_V777W+9yuwpTV67c)c*cU@PbZgqF&QCgVI93<!Qu<Jo3|0?eYG~h-WifDy_4!UGUD8JG@ILq2J3H("
    b"x}_l4QKH%wiU7*n-~Xv1PJ%ca^-*Mkg~_k^K1Q6#k&FBLD98)T&IS6=U_gKRm~Q~}vAgkU-z3rLi-R1LT&z<Qwv{qk"
    b"eEGx(9X~E+8T%>3j|R?dIzIE~VyhjRz4E7lSAX4`0bJ}Yvzlu_COBtwa8Tm_N<XRns>TU|E}yn~G%?}?kGQa=2@TFD"
    b"cPt6)2Tngajs?=-VU<ban{qMlsHm8x>0rd+echUIv5yI@?>3_WzfyO35Erv}d!|iLl4#k4*Jp!hu!kw{*j!40wmXcP"
    b")8Ih=*;Ru>go}8mw*{XA9}PCG4UrOU&0bXrNfPyF_uraODY2Sx5QV0KCa*!)769*$>M>i40-|O!o41q_M;_VqZ|Op;"
    b"nmcS#D}eL5TKKi1!Q_@57_CEulYOrsty6#^qfhfNfIqa~ek&{<9A5h3ad<4K2~s|U)4=di_cLvnjD4|v;@Z$4xXYX1"
    b"h-w6g>bpFG23Iy%g0@n^eDf}%Z94FCkiGua3HC9N1KBRw?HCWp7&+{Tfb7%Np;4-#f8^4Es^QC%Lm<2LWR&?()zI(c"
    b"$DXQTj~4D@A&a$m%LLWXiyaR6td3nH{Z&KLhd1Eo!WsAA@+TkMAFUeBaQqB8ER%=SEY&dZh7__`*XrzrpT9Y)0c5sL"
    b"Ox+5Ztf60mAT`#zE(v)nO#ew=$cFi@f!x=^@FkGV@;UStE`R0iS~$F+<F!;ZB=Am?Rl^G8P{?`pcG(D7tZE&4Lw0MP"
    b"Wz!X^;fU03khKcF?AuK>JhiJ6EdOk!oiM&Lf_88{+#bcka<*=p1IvGPzd2;MDxRwh*DvG~4>DVu-}i=GR|aP&EI)i5"
    b"3VEtj)-K4BJ$^&O^{%+IE@ZU^G-NGQ4HI1dgXNRc{2-%+Z)gVBw^k1cET22=44h6=kKyzWZ7V=l>#Sd0I6U#$5OP(C"
    b"y{+N$6AZV*a(9g~g?v{3%=IwNrv1Ca_3Lu^99;gfv@IO}@6|?FzTUBb4Un^H^a4&Fs8boTTf&N4;Plj#HIToWIkOe~"
    b"9lLweu-w|Ld63UK9=8)RU(EL1;CeN9<O08EO)3ee?=x!;Ijun_hQsCWIgEy!SL9n39J-D(g-n-i%Q<j-JEz)q$b+q4"
    b"4?m}~#bq~)m(c>odFk|G`2BvL0^#yHMpNK=TFp8E8L!xZYWB;7I1cA8@Y(~%8?{;ths=pPAOm(U<v!%Qs<fDLpkNuN"
    b")TTr>w(IL3>P+6**sdRclr7s;k_CP>tk7&w6^i_lUmwk`8x@!BLW;q5Q6=Gk<&?_)8MX`kmSYV4TBqpuhRypLySkQD"
    b"G|KPG%SYMDUSCLo*D!y!D?4um3Y2gQ&AVHo&<)!l53}XF0D%0A15gF1<?jp>m7|vPnpN6tmq>HjE@pPN>+2urSGJ4z"
    b"7LK~NSQQt_RRIggPYBHSkg2?>AF2puOTHoJ&w~_)?Lta{?E?9-U6N8@yO10>o2sq;60(}hQ1834>k#VQTGs!%>fM*R"
    b"x)CHtE&r0yP@G#vLnKGYzuY{@&UXD0az1QVegt1hXOa{AE|Z+3@N5@ST5Q)>iVe$^?fP~qg8euy^S;`W$Zr}pR<R=X"
    b"ZPUxyda?Xvo}Z;MD%)@Pi_P`DmUFUQlm@(xRvK(q5mFcD!ghV#U~?ca>OFR;v0X?GID#q?+f^vgiCqk~OHiV0SN5Ai"
    b"CC7Fl1!udEyxA_Kz-$+i@2Loq8xK-6woCjc*e*mv*{*MJlMV`R<D<WVPT#K`el@I+ue<Bq5>#go8OyeV&Gi}ZoB$V+"
    b"8{0*}JvNms<X;ZH)XyiJd9qzhxc<59zP?Fixf)igv$FgewkD{9NGY>jzer`}l<oR!?rE27{)0jpR^oi~N#}nmQcl?}"
    b"@n6k$2}_9WD*0M281+MzDBC5;JK>h(4<*klCfk*dvL*i0Y}ap}D8&B(wyVfF#!8j#LNuQ3DssdAYuGNNG}$hs*lZV4"
    b"9t<m_Jb+Gx4Y_pFkZWElrc#p1N-$#$QlyMEWzgM+lv=|^N)tdXRkjN&p;|5nA(scXOYqOIU5J+L`p4KVq@>xd;@o*8"
    b"%avjE&$3;N^89XAaZ)~%G4)f-H}HxKI{iCR8KMDf7bsi93eoI~$5MK=RH8}SauG7TmMq(qGvQXj*)F8OY!}dAwhJlp"
    b"31{Ba4^ldYRX!QKv~1UJ8@871Dl@|hlyv$Qpn2OeQlbQ3eg&2}+a)O-whPg+U4>-3ia`C4rAhsiQpia8XS<NHWxJ44"
    b"+m;1IV!M!1-j<P4X1hu}-Km!CDuaYupv*xh<PY6>ME(%<Q~WgKrJ8-}FU!e|6ih@ZUu;*2bOeD?>j*+L!=o!3woCG-"
    b"aW?Q5L5qlH=hy!WI(3oKu`<dYbo!fW`LDDkH8y0)-;xNkD7ioL>HGQ{*{;Io{v>|pL5c}SXxXkj&r<#(whL$g52At3"
    b"V<Ufv?LssOO)Yn9SMiU_qH=q^tPwm&u6yikH(T?0Y_+g#7g89u>$fNEWyy9STDGfPor)Cv?5hYN3;&AaGUu-Vo&I3R"
    b"$e&}okn(_;=iE}t24^eZ?u`bpT}Z*$E@Am$yM#Z3p9N&QkkVwk^32`$yQlk#!*+p^cnHcMpF>+dC%45jtcX9fEtmG4"
    b"$G<}=)8spkWdR@;=^?1UnC-#~%yuEAz;=PsWV`-)C${{uT_q55shQ8ey<1Vn=Ch=nvt7m6W4o#n$||r1n?G+y6yzQS"
    b">VYIva4cD@8bf91lP}I~P#NRU?aB;P#`7_r_aEwwTK3+w8uiBDL~mXF1dGO~l5|Rnj7MXr%O`c4qA}viwVtnH$k8{Z"
    b"OK66i$GOo$kKxX+w%)js;f3|>)?UU)qb^ED?PjEjt?mqTWy(;VP5ahN8Smx)<}74-qffVPzsB^|rMx}NnM(51WA0q0"
    b"Kl(quuQStM&*sU-WM&*S%qkFP#z}@=T>XkkQ|I@+dBUVYRTmB)lc8>U`cE+#Zzuhj!n{$DY{4PSTle9Ca7QeLGEQ4*"
    b"fyIb#n>D+_lA{}+k5=hjzPbZcde`TqgRU$uV(m+P7Hg{Hgm?8@tORNWE8UirAh;8@&VrRj-TE?n7b{H+kf?@i8M-sn"
    b"B84qS5AM5MpDpJ(xm4cEcE{fJ-S$7WJINmBX~RySB#}NH*jXQ+yD3)3mF&ND+&-O5;CG~=lv533aqeH|c%n$;7Z;AF"
    b"-j}(^K8`P1i<{h^<EwY_weuKG3{~H_?*mSZc<=3T6*=+X%(=uQZj89q?d`GL1i|FAfn#tF)NiG@BkrNMq1nAzxEB^T"
    b"7xluu2v>Zy6|N+2%=F>o1A*BiTUR`Wsug5D6ps;~Ot>}--$CseS#u-4L)2i<DPNuo;eXF4gcm?f2%W!(mjZUL-Fcmm"
    b"qb;k3?IGm6#pmN25K7GP@xt9iEI7=GolB%qsxjRF$|{l7M>k0D@X7*R-DQF~qmy{LtA!_?u>VK0n6JKk`9jLji?v>D"
    b"AZ0wOleizLz_zmMULlp(np^89lS;A)@b6B}0DC61m`^UFg8dt%lgk9l*KaY<b0xX4Z#jBlqKtO$H&AkP*XBkSC^@g8"
    b"VoMdOA-Z@(?*&vty_SO~gi}g#|K1Vxs5puH?2(tKOsc^qNoy(-?D4s?kS{~8-y6_@FXL4bkB;SgVV8pEu=q;MnibiG"
    b"uOw67&z;Xtqr&~Xy71G)3pON87s$}@ma{JkWV}9?qO1g7#HO*^M+g*{`Q`ZOf&{^Q<<c&KH0or`g}H(>ajhOzBK4V!"
    b"_S-!5_2a>$7xUlhr+|?!u7~MoNK#+l8Y*-ptG0YvNf;;bOkHPK!Ij+lap<KAagsf*ezio=;%B$7JQEF((92?%iq?tF"
    b"u&TLMB-plNcTB68EOthQUam-k?T<~S893wnVuE=FuH?zgqZbWmaA4%CXND2NvqWeQ!yaOeD|loW4=PxkzHUf^c<!^d"
    b"Vt~&X-@!oaMV$8t=8D&eV%iQ(F(TOBNgLi7Z5Fb<D^-_72s_6OSSi^j-q%+*#hA&s)p@4Kn2XKfMOHB0EKJ%SILSB#"
    b"&`+AsfQvor6JG<w0@G8&&wzOFcI&Ma6D~HOYNDk{0A=7XVX8@n<n^7%1k<dE?FFAqUCEfPb0SPrz|~fp+nKqN^)|F#"
    b"YZeb`n`I)E2=>t#qx)Bi2kts{vnwSCGA^Wqn^z+q*CSh)#{+uxjmqYUBKKye4W)sCH=pZVl+FXQ#yOv`a3}W%Kf)}$"
    b"h{3_5V=Mv%OIgMi7BtxPhL2SCBDRB<$(3nfZ>GF%X~fyN?3}wL4W!EZ$yTl;GQe!7RVo<v_&~2JQUXlo=vGM*rT2Jr"
    b"#ac@EzPh^BIu?+Z?gm@aV8MSnpKPQ=oTrnuO*%Nee{J=uvA{YsrA^gD(T=_IFIHnRn!L62ua+co91d<&O9uh+DmSV}"
    b"iw`jFj;J0Fl(C6swo3B!d;OcXfr8-uM+e#_ikx4B#ncECJh|C(Ta9G#U^=}+%|OBNt~Z+3OcsZBAJMQDz~?_Ra;oJ;"
    b"ps_7EwWUOb-8_TZso<oI#i2S<!e?u@)H*TZ*W6?6>ZE|9met<Y$pr5*S90u}@oi3PhuEcnO?%q!wxfaZ)y;|a06%dn"
    b"et^9@dCS<LzI}wyybpfDfs1Vqda~BRogDYy;P(!3k_IblA9qL)nA~Wvu`a=$WE=9Z?rDi<oj#N5(xAx;Bjb7sQvAg="
    b"s2&X(81-^=bSFJ7AhjI5h-TB{UOOfTjwQc4<CqD~@K&yJ0{E;h&s#V-;~Bdq88|7(W;0vpI3<hQV$EWlx!73Vf{xCK"
    b"qJ`EwS2|}%j8@*SAmd^WU$5;gixwyCPDzw=G5zh$I?J<Kxifykg^OM6Z#mC}1_?LsEUnMQD(UWasGlU-p5oQ5J`JLn"
    b"re_-T1HG#GKW#vRq>)wr=gP%CfbeUs(PDGwo;6%!foyGpUqddII`io4h8dCyO-*;WF&UntC;Pk205@YEopehQS#eI)"
    b"a_3@aF6;DiPZU*kU3%Svi^Z6aJnTV(4sMU;dUCNNcKifS8q}hco4usOGv83uD;>PGGam0n14hQgcyA+)hh4pH-ZZ%4"
    b"`TAL-2;rUe)fY9Q!I0o_;}lXNa^4<75kO(9HeXQ0f>%*n<|s13oJS9=eVB{~bNdYSQIIbdzMSJjgL=nK4D}75p317l"
    b"`6i0kk0)d*x!7V0-=WH^&pGT_;K#+-dwRI~(O~qp*$Mtx(FWh0?N0-bZT-3gaIqC;19t~xf+Mz9KQ#`Z-09^f8Yc)="
    b"uyt28$@-OE>Wt0Wav$xx(<;!2GjHW|Mj#FDK1M;)BvIo%o=#0^&}T1U-;9gJ84X;~j0UfKDC;0DHf8<0^q_RG;0otq"
    b"b0%XTm~Y>l2K}5q;=v)pnwwko3myfM$N3%)krIM7H+4edB>v2+Gehg)hjn7chbD__wX(2oAtiR%8TD$BByvJ$*KG-K"
    b"X}kJHEi)v?F4bw!iplVfyY#db4Q}|S)@dCgjG8?&sdWnIHO{Jj7{I$?rxL>yB%NehIh>1qPB2{^p0(DEW(eD4RpTLw"
    b"-6lg~9xx7z2oVmSmkc5Xg6Q_t(Y8{eTKDIAZIeVdy0rh+lZRB8@zGf|9D8mA1il_PBtqcJ_d_=bd=Z^vA@G&av^#{l"
    b"YF89P;Ook!ObB)bPOS@pul{>iKme;%U^57G4Q~(vfv?rE=iuj7Kezyw=X0+@;LAwo83evgSnELG>*Htx2z;$tycvG}"
    b"*^oLA_zG{h8bVz=m-s+fOFjyNkkjVPHz4rUHf{j~xQ5=1g;17oQ6^k|lgVN@Ts~M10j>%kT0-FK-rb%M&JxaB0b#7f"
    b"?wuh_)x*UH0$leJIzS+bb6y64ug_On!19|cSp(xc(K8sX$Nq{FVL5|iC&TjhURFThYg33C;Ig@iK;Wx!tu7G8>IC}0"
    b"@*6CA4<Rel*6XIK0jj%jy=VQe8U((ct$7y@!LmJ5VENPt4+w2d5h>vMp06o@<xdkFh0{Yj--OebG$SCO)%c7p99o9!"
    b"LrBZr*c2{bYr{GSd|l~l0D-TC?^nP$=cYu#^&>Z=z~vY94~643POXCFKN+lmK$i223^@IDnh6BHMjc-Vr|;^J0D&*#"
    b"flcA>X!ZU9EcblKOc<x5?N$hRO*j(;*K4V@Bm5o<2QHjG**yY6T~`+Lhs!gE4u$Ym)~^GHeT2pk-csJ44#%;ODiHXp"
    b"a$z<6T;Ibo2z<S0<`3f>O2@(P|9n^pm-nW}!u34vau@<%4_`&W@|NC8hVxHO-T}wYUS9x*iqqR5@Rii;ULk=mULL>~"
    b"?^oap`yC3DzsHr`7%3F+MU`jZOI%3$Neg_H81VH?u4ACEmeFrj`LzMS%2knHC{nP7{k<Jh*(xPh(1t2}!_G$xD^P)G"
    b"_C6aJth$%tyA|`pG(*3dX2|brIeT14-nC2>xR$@S-kf4so(;R?fG?!jz?Y<KfG<^O%pZ|v2fkqI{SJKnP`tkGzR>UH"
    b"z>i-eZ?>q!fiJ2wfiJQYfG;Fp;0q}Q;42sU>06}OH_z=W3Y5(>`w93`5ff-Z60l+4{-E*(zOrx2R1V-PC;jvt_{teF"
    b"l5Kw|(G1`V(IDU}@7))w_kBM`{tA5Q{TBFAH*6{o;0yWP-iFGpmZ@(A=BjvQFOd4B*%ba(F!^r+UtBHlm7jK{k-!)8"
    b"p9Q{<e+c-3A)_oL+YSG3wG87@T|1yZJvyyE+f)NzKku=>r?RGU?7paC17GSLb@p1$E3WM4*o6STzJ{E~?h8Tl-<JP4"
    b"@FmXcg!3N;zBJQY0Hx_IlsNE(6o7t`{9W1=QXYUWMB{-kkrw#MQ6Tb%fUgoyz*d657bp|$s;~}H83SLXK|cwLZJG)4"
    b"2-%>lfUn}qbrLP`rAfe7K5u^DTHvchUo|dYz*pJ4U5#jb$f805Ux*g?(gI&v;7bd9l>+cZmI?5MXgu&m6d3qIO4Bqe"
    b"J>ZLz$IC8S;OlP!zBqsSjZ9H-a?X{{G<*NlyLu&<*BSe(sbo#iu8=Zs*ncWzX88iXkOBZ-WPyP%M1z4ZymYiHP?`=>"
    b"0kx|#2EGcC0;IG<&i!tM7WmRg#;rKDTvEW7poAJWQhKJD7WgV@?dp#MU&!x(FD$qGk;MeQM1>DoQhF$m7WgX0wv1>%"
    b"$fXT@{Z_jw!E`=?5=`e)`oI@b4uP+-7jjAi_$t459)EkijA&S|Nb$3TipnkHrU{V99}F2O9Tcc!Ynk)sk|`D$A3(Ig"
    b"mv&n&wJf23&|8p{bDvP7j>~0inw44hZY}UtvL~EK89*Xh;H#vG3C#?-;JqSc1AKv!2EOv|A}AZ+3n}wluv*}&+;tI@"
    b"$n~=JROH_QzVf=+nrrqLyr{rep>D(F^BWoz8~8#>0{Egz=pZF2!-G`WoPGVtgVaBG_N4)RUw`W9KIE^%2gKzH#MZ!0"
    b"-M{3xT;{-6{;!j0fiEraRS@6{DF*OG{6$w%n)wJiqD6s9^eKX3J`to*z!y@=z!xVs;EODUCxVdD1is2k*Ztr622B}k"
    b"%cTKgBN~74i2XBiT|HH1StUkEcJ4-$<kLHDu1E|uvc;&!NQ`*Ul7afD41Fq3S&7ORZy)wSP#Le{#a&HNZ?tFX-f+|#"
    b"gA=`VXVgD7A61f%`kswP<EW;WIyFJ#B&#fEu3^YgTzKaNL(Y5kNJ22&8RX7qn;2f$eBV<l;Op@x<AaPeu|DIr6VsV7"
    b"*6K2s>CW-E6s^b1`i6Q=eVN|6lMWvohsjXSrTeTf8E;#t%SFr^ee<S+F6OPv;lw`2{Lp2sk4P~;y^w`<uVO<eTxW|t"
    b"HbnC3ZKGo>IqEnkmSo9!huU{|#`3}>7v6ZXyoj+aIx|^HZ1JhMS1cvjvSvG+l|cQ^;!br|g5ch*@n)<v>S%i9L##Bh"
    b"gTZA-whRsG*&&K8<0ZFV70Fg$|Lyc&&sLCa-PZfF6R4XL{+q~75Sa9C+e=4EV61imodm&g4+X}Nq47Q@Z#gnv*ruC0"
    b"93{5-%Of97Aa$)>P$f>Fz&tMDIwu~B7*)-a6A$JMJhzRLN`=gv6UIpe%R04>=f;R9yqUg{n;=--yvZ=!1LZcHIvMxS"
    b"d%Y{VJMKj|E$39h71;WnoqOR*GI7{@7CsO-8CLYbW2muK2eSs^eixm#<7w0climV6P2BtDgiM^K*4N+Ugww!(ug^gq"
    b"z!ixI#S5U0E^wK|O93nU3eFR9^v%_#hX^^3BVFZ4C^0sF<2E7|^o}33hDf7SW4f;7%*a-VZUEIJz;UW>kYIP`2W@m$"
    b"3p+FjOe19|Jv?$VDdXu4nX4cbSk%i2|09)H;u`5xQb{VCT#Y7Y0MC@m+sI|q<hFHE$z_7>|DCYb<6^r!h)H^3A|tNn"
    b"T*?WJ7`*HQ<;0seA_Sx4=(Mo3zLcETHQsC-<$(@Z7TlQf&>J1Hd@ZFUyUbh4r{W}36nTZpr2H6)cT^_W@M$xf?}#QJ"
    b"K$G~6JZITwFTNMXL*m(dC1&v8VF+JIrdJd#6UfjV2VVV8Amh2qa2tUaVf!F-pg@652cQ2FWHp8vah(Ne)W)tuV+Cnq"
    b"-)X}-=rb96Ee~1gb1^&rK0Wng!P{ALZVFw=+B;(%gmDu83~xW-YT=>>=Vw)LCC$W6=@o`ZE;sh~7fA{8Ivjn`5J_^x"
    b"+c42FaBEO)y@~{Tvyb!Vil-&~x<e{gq`|}0Rj(L0<1NmMObuMgdRV0c2GQabD}scE&baP<pD4o!;fF@kP8r67=VZtf"
    b"LmIpr)VqZk;BOhDg<>zlN*QV)?jZ&qyBiu2Y_d)29iz=czbYa#NrW&maoA2t3IO(Zbc|hy2{(2`8V67<HYpbyZx%+b"
    b"wOa_d*sCkkYJ*t73UJ5-@!+**+$j?&QD?h%m`Oai)a1wklO&P;`|vNO(c&JuW9OQtfZ3f#>@;&FJ^!;=Zx#=ZqZTT?"
    b"t7T-5QI+CBry)~fD<ue4#U54ZT`0b@m3cg<va*?(d7^0itt~(rDA>|;$R+7KaC6D(BNpytGjtKd!i%t9%b#iyC@?)W"
    b"z``O<LX6(}ta6~>L0h9%m1%Ivi`Zc4jC;*_re{fmuAh&_S-Fyx<bpj`slfR3;T~0_#IfglxK(Jdcd*4fYZoHX^+;oD"
    b"8u&c4NwSd=({}k*u%SV6lM6{zr9?=R;hd_mU|{`Wp4Ftp)rDufRigppRE^`+qs6t?t({Ok9!%aIV`6Jfj+cb)w+$4;"
    b"=x-cmn<%Q_absc)E>>x1?4%mb_}f7>=GF`ptd`7aQZq&z9~-7u3*i0koOG_`MLb>ogjJi1^`6r0cx`8VjN!XIb)<w_"
    b"<CR0}q=JujmDkxh<GX4M9%`4h;bk01v7>?X=)QIK0C&7GcbUC2KFe+14f_PayiT?I+usHHR_UW10RE`HpM`@v`Ql`o"
    b">JI5(_+BQXF2QcG>C2P4rzQ8jJ*U^D!M>SijOr=Kf&H&st(OY!bf~<+5#aXmPbWG$<8z<JJ#kDHPt&RM#4!^rKCm;x"
    b"3E)@GWJWnD$gT1-BBu!967SZloRY;C^=mG0=3*7r)LiBq3)Z=}xFzFaPp957keve;mhkV%Xkg$XIwqGAwMV|<$TK94"
    b"3-8Zx;bPCn?_B9Z1Mg*lL+f*~HrU76^`pfZA)FKSW5KSQmp?Y(Vj|IiBMoTKn=vugm5bf4I#nff+1_f=z%>@|-1aLP"
    b"a<O_NyRC0X17~CWwi_4Q(Q(l=HyRvfuAJ}A#j4=%joi<HW+{^wy3^o7qjv{90;p9d4kUY|g9>Lq26}R_Y7(7Qo;27r"
    b"AzUSNO)!fgyl4<$YZKya#M!m*Zg+1Q#60<^qPhIN7jA1rgHXNIV-=PpGw`lb5kTobFu1RXlh{pgoUKR)%^Lfi@-gC!"
    b"cWPkZ190Z!;MP70vTG2ti4P4#rq@^b22dFzdMEhCgMOzjPgQcU{f$Kpm5HKP=UN@|ix%_lL`V6hgEMZ`Q~bFYJ7ULN"
    b"e;T}Dv{4CN8z0JR1!Mvu(p}Qnh3J3np-tnvU}BeQ8=4q#+TQ4Ot_cnFqEi+H8gZ&v%(4rlfpQ*h*)&7aC;~(^rNR0O"
    b"SX47E_E}Vw+blz}$-jF{5EpyqS?x+tEa<r3Z(MUOb}~@@syPk9N7@U5LxfjTJ`4yR2nKdtd?iFm`0K9WhQvv{KkuC$"
    b"S`Y8p+ICrJDzG_jCu{-m&kZNpw1@{&ll&gHloE<Q|D9@?A*s1k%xJ}AoRS3|Y(<0dyyfE7mLzW7@^R~9;KoD$C1C(x"
    b"<Meq{SUh;jzBVd6LvpEkQl)Sj%u1c!vkj9mV)n+yZD_#WUa3+<h|uZr_D>Nsc-q+$Z!0B?(lXQAW=Ph9Dc!#_Ks#PT"
    b"q3dj&!BFU0zT`R-x?(1EfI`=*h$&F$dT_N9l(t@(RDeR)v(ERSxYf_G78JT(5{sZ<)%LYN6t;Aq1VW)}yj2SPT%6?@"
    b"xO~r3YN5-1RR$EgYA6{{=(3(BfI?TVr(5CYN7tzig)aRw%b>J1psFX7v3jR|QA<`Sm!Qx!`txikXwAJn6-rm58$5u^"
    b"UyYmxhYN1jgM!wSZ9!1zav9qd%2!sy7em=<gjp1nr7FMlgo2hu?RHRjI#j_P3SFO;H-+VcCCgxZ>w}uW^%xdD8kX~N"
    b"?RZ%J{Aun`=-T2_5lT^uM}L6jqc7D0mgBkZu>56p-$02f_Q(n-baj4k9j^D&|EyqKJ@_x7&~>u<1XzBUi7S+{Mh$X@"
    b"<rz27h2>kkO@`CMPF{i2SG?4L0@nF0HgNd9Dg`AhrI`_2{?fXYQ0Q78D}+MVUGt?d&ixD8!u2!RdJHZf?h^#ZFWg=Z"
    b"%RkoJ3kp}O!tTTA8}3P<(8W2h8cvT=EZ?ebNCEJ7T+{0wEZ26$R2b*sX`7(L6<aM*y?*T-;P;Fg!G_aEbqt5nR`pfA"
    b";qtGy4}x;m`<I{K`~^`)P|mvPJQYr_Il~ePT}dBT!q1Jo<P3$b>FXN7IJrw^!SA<9R>0+vexu-ePF$4?g)Xc?dsyDd"
    b"JNw}L(7oH>_$r(EaOn0n2?|}c7v3$T(1mh;5xR)4f1og9k6P$LvQu5Z`7i4#Bv(*NHN9v;SMCLh`MHo^NI|$N=2xzY"
    b"ofQsCm#zNeYbt%_*KF&mDY{>m$!Fd8{QQNk?7Eb&SVGs=S%R;#_=OX?vaVcpe+XSah5S|M`f;Cx{pW-(DsQ2SDzwm*"
    b"EuEN}I{7YiA-u0bSHT>%UqCG+htP!-lB@b9B^xl|tK!PqKuq{Qkzah1ud`qSD3rsNixGi-W6IEi(sQ}SMe%>FuL99?"
    b"*+0e4YQ20|AU`Wc^+qKA(XbJuAdu0IhMhy`%9^gqrvIzZg_W()Mdh7JpZcxP1#fw&sRS4@>#OR+MAcnTP|{<46S`Qc"
    b"-8h%`HCZ4_4@17<UFuq<_<5}%pDF^+0t=+_6uS8Ng^c`|CDc@*3;B~m7whXj3e6^Tv9jV~WmW5s-PcbcBVTJdM+UX5"
    b"f3e(zE-ZIYi~p;&rJs8(|Lkq5HsS1_66YvT_<i?P=0cZ5bA&D(^n1uZ3tc&|wV$=UUqYq|FLdSDmifQzzNl~a!}Hem"
    b"zPAm2ZmJLRr`|j(kzCYyb(4dF=b}dQA#QT<UXa}EravllA-V3ck*srXt<d$8>VxJfbY)#uuynKSvA>;Tt1qxvzX|!L"
    b"J5>B%AAS9CtmOYj=%Vr#y7D>D3(CrSDGx%|w{2E!Dt@QBzB+8oZ`5s8TrA|Li$~<gEQIwvWGXkIi=C}fsGoOV>|ZY)"
    b"`M=b%+Ek=+sbzjPR+pcv!<ID*;eVfn<k)?&a@l?55W2ozRv^6M3tdPdg)U)MX+MWta9~iFuh8}Lw#@t`F1EU1bGbhy"
    b"<o<q+okR60g3yH&1|`c&=rYhSp$qwYg)Y%QFLWUqCUmh&U+5ASrj~OGT}Vj_U2Lt;^=}AWWdIo=8Yy(KOH=475xc1b"
    b"LoP_eMvBp}#YK85Rx5Oss?epGy&{?>bme@AwK&g9g5PCOL;e||tE3W5m5AL`{M=ea?(Qps(1n!RId<9fa3X*199t`N"
    b"{ql!6$NPo(2wgdeoBV|?L@RWakkEx_g|2^C=t8tYmj(-68kn-Te5D{N!l?*S`k77tpxvZ>J-QqTU7SA`atYFNh*sz-"
    b"WuXg{PoWDhWuXiCbC3~HLXeR`@q{j6fitKf|FF=7l(f)=7m2IN|4OO|nOe$=(1nzo(1jEsWUbIu;CoWIR_M|SUFApU"
    b"!Zc6l5)?`3D(!6<DP^t-Ddo(jB`b6Z|8}8EbBG%aNdQ?=$!U;sc)hG4$y^bQ;i?KQffP35IHHk|(chY~_fIBs{b#mi"
    b"O@1P%H1vSths-H&dGh`OyXjwMG5(Gu>t&X|w!Cc1#k?m~vPJ|_NF(Bp<h%rhHzLTtOXxy!-jm9w8#AxIuadw|kdhX<"
    b"iY$SYpwLzBBoM98rI`;-h&Al80%(OUt<Y7jgf1lSkPGt4c3whPiT7idM#gbr;m^LrrFoE&6d+{I--?p`+nu`F?!Le5"
    b"ZiVC@sAaJR3tdRTgf8T77rG?*hAhfM=t4AD=t4?g=n@x0=+bgkn!rew_EY!7UvXSU{sEy2DN&&d$xY}&N<ruXr73hF"
    b"<>Us9X70WO8hNu7DU#4tf?fAzf44%S!Sq~d@3H%+k`6keEyvy%f;e&)_cI-ic(NvUXt@^g)axF*xG|!@t{UwOL=<f4"
    b"UANUp40Ud7^aUhFP_5t8D#&DhzY$a0Ba@BB4vwCKq*3FlrK~{G4Emm{-5jBX#<JNj5E|S*5JjLewAIkgKB$b@YjMCz"
    b"RK}~C)&NJ{&{;!uNYqWQ<FL2S&=~4apVz0+7_sAcZVmJzAGOCr(2FLYkG)#PkfZ)aL#8m~%=LGNcVoDrBHpPb3^%=p"
    b"FKf17cwr~GOWH9M*oo0I7Bdv=aR<9KWGIN$TRs>v(x{4|>m-ac!Gom%cbGDC=iG<SnKGVRq)3<PjW*jn=nT_acco&a"
    b"Eps5%D}K3vIS@<?3(jQ5P<uB#7|Dzg*Y~S9h?z<quXDhPnF{Pq$SyLU^Pf32<uad}kOx=2#$;$upN~s08FSJmW(!P7"
    b"p4ffa7wbWd{kWfl^$_=C%HLpd)SZb2C>AG?^h*DXJ>;L<*Lpto(4>~j!Zuij@Y2xmMp%Z#a@c|`EIGQeMg<;A&QwIz"
    b"M_F>NdcfQBxx;go7ba?MBxfa1k~@c6u+pfZGY%hRrHO}iuIIp(p`kBkE@8`f-3RzoWy{gD>GcfRa%MErDVQziZtNTy"
    b"!}egs8JhUBJ@ne$zqy{R#0D~#8?cq^Q6GcT*)i0u9YG7(F=F7J(3+h_&5pY_n4Kn$Y9}7SzQOlfXT5=a!)QZ5s-KQ4"
    b"so1w+fKGw{zj#xZBSQ~um~nw4<2m|uuEOzU_1e^H9>-U2qR+$#juKNw1lHxmV+Y<@yK&-yjGelZlT39zw*LqxSv<{N"
    b"UYC<9yfEjHjFSqgv=<)WJm<ec7wL1Jo8X^YJ?6%UpD9wea1#WayC-_!GSq0!qflJNyW3v46ju^W7|#uGB{?+wy$3!J"
    b"?B0IH509aU%ylk!jQE8hU?0AYYH)AK0(_llkGMrR{*WKI5V?UrG+EvHiz&~AxM{M`n-@SmS#)SMZ#dY~JoN%0L$Q%p"
    b"d<hxv!yt=|gc9p9{Ll^}7NqMgIzSxa%NE9+CJq@LXx**`kw&TJ>AI5lrgUfN22iH=9!${<5}eHJtU}8EBllb<ozS;d"
    b"z6#Qbt8;PVW>SU<?sknOWxPzIX&p#8Gu`6S1X9j3xMJCxRA9=gW8RZW?9&mcJE>$d>R#PJE~7eqskNI-ro7^;Zj#A@"
    b"q;?lg^jyjHRU7N-g^657Pgq9D(3uOnwWnmfPOYcRq2$bwbt^Wd<h(&g9;~9g(G`jg29&pM^Ubm8l#*>I6L+Fw#8S6Q"
    b"Y1Cb6){W)!sJoz}X>bJflyAyBl}tS~x$&{4Gv5&%HhZ)+-;p;oYCtMqiJfdxw<BLk)>?C97JrCvPJ=@`_(LS^_c*%q"
    b"6R0&4rg8acl<|3Ie}0<ycGcwd0vUQY_<X29#xq)8b*VtkT)FpAv_Q^P4|r>bS(ysFuo|5WItrB7<oh#*3zTgC!+o6u"
    b"O2V|sOIN{E3Gc9nT#!JGd~DuPkVbVL!x=6}6VzlnHWZ{8g!kF)q|an*Kf70DqYe4gd!T+laO1g!ibyl$ouq}X<lGx;"
    b"R76^jPhUKRtA)mn$094Zk{Q_kw-w?f*EeQ17rBxHM@yNaILQ~qp$(#SqPN7edKHt!mAq%`R6H%2bkd@FMH<|+vAks9"
    b"j91uIOGTs|nJPVG5H0q8a@olc;I=&v?l*MC&Cw~d47~{D>C24_X|Q<4xieyWj^0=cp4f|EjlbJKOaoxt>8z16o@f<<"
    b"8)bsv<!7BG0RIqF6Olv+6Z+0eF=jGS-s@B}=3=M&yslupS$Oc;*2%^x0Bv>m72smEhOKS~l0>(~XP%o#i7L*c+nV$P"
    b"p>5U;Fo_4-QLh80TrBu`|1YMlq+}}5(R4Ui;UE0MGzDbdRCF}sVijgy-e~4Z?s`*I-z){h<I`$ZawYeK4jNP`9z>05"
    b"bk#gi@WL(A$vmqzt$b|FX^?SDVl536^x|H-ES(4LPd%Ul)4rrIbS%7xw98LaVA{&#Z7N&DNzTP@e^NP6F!Kv9yfO`j"
    b"Z#cN#(unif*{6mj4W!Fk9kg;KJDaTEZ<Puhk|wCYv=KW@1F9s6oZ<|^tffT9#QO`aM}bqVq^NZ)FkN%Au8ov1uRg4X"
    b"4GqqAACp$qp7W|(`}S4S!FK5d$7)Q*?sQsEjRq4NtbSKLS}Z-aA*FgexD(DZx3wn84!*r@0|oxC?~Slc6xCncXK)QJ"
    b"R(Wqy{~A5Sy+32~Yg&>S11c@5>5Q+<Tw+%<6}adHx2Xm2yVx_bmKQPcQ`@PvrNo4VM|ibk#G~Af1lN%gl^6QWtdlI>"
    b"{eJ&@J7?V2a>y{d6tJOT^)x#gjK1Np#vb6Y@c~`z-O2wMt#4x=A$)ec^K%D)k1(TEZrZ7<x-}iviQGCp$LbPn%g`gQ"
    b">YkR=zT`8jE)CALIi+&bUdDcMt=CetgZ(DDUMlz$xMIDdJGrUh=$ejRgs&&}qho?#e8o*y9W%jaXWNBN08eaI%iF1k"
    b"_~7n@<IY^HW7Nq(&Z9u>mkV#pxLAgpZVg$I$aC7Ka2XBSDVH3Rb1{d>BR|P$5PbGyrVAIVK5xWf7aA<Re&<ttE;cb<"
    b"F|~fQ_|BzEJ?dvQ(>|8B8gQ}4jAmOJWc|oP7;dgyY?$5q)vnRv?tNx;bd3j;?Ht54Nz^-Kyjw#qc8-uIG>iwzI>FW5"
    b"xLCyO)N^i0q7P#mj&@52o`S>X?p$ojrXfw-6Gh$jjlAO#K(*L&rGp0zR?U2Q*prKyt+?ahNrS4xwsrU7Vg|Qg&i6_O"
    b"Sl1R4y=ZV{RhP!zMx5jG9`^TEkexTjooy5$)Y-jkOd}e^#~O`LD9K(G`+QaePzU;?K2pR2y{cal6>*YQyYKk>7;)}L"
    b"=+^cD_{$54A|C}=S>`#}Cqg(R;+mch4JudeJH$7Ds(jaYm2W(Fb93-arIcVl+4WvYgBL4%KlbBdt@SKB`lW-(E$eRc"
    b"=VCJ>_ssXF!4Mz!t^r(ZK|hl^0h!=Jik?a10E#wmpVl}*(0;{;9Zj6^6A2k;6B=B6*2^?7MA&87@yI|Loa(Z%ds8lk"
    b"B{1qXrGZDl(J{@qSnBi>O`6eQexuGr5Etv0y5Bb_No3xp$C@A-G&=RAadR$aYC7U|a~fEBxbuTUg!U6V><K;xu1A_I"
    b"3y~6Cnyw*3&Vie2Ya55w!?$peVWB<5{_&4KwvZC@u=MjSG9;Zmu5epQiA%v@$6F?eeAlgO-YRRK^*`X&DnmkbSYzAT"
    b"l6=z8?`7*_;50pLRT#j7Jspz56y(h6M$&LD*2$vry>J>#|L?4{%|7wo`_6W4vf6z0dR`GmobhRF>j)Yck6p)VD<x$8"
    b";(E2skXV>4qrP=b5;|&3?cwEt5L5dvT8*iha-$%o_P}m3#MCa=?Fdn{pe`basqIa@193EYT{Wh*YSRLUja7*bfEe1T"
    b"^u`cVO9(s;KUZ_(Nx1yreODl+me}P1#MD}RP-ANBObTLZE+%SB?d~fZh^ej1SOQTrhMPM?%#JvIhUl1clM8*-2-hr#"
    b"oeeuY8KPt#+TMrD_w6tj4tM+3h1i){zormV+q<|kM9OY$T?i4fdrR6u1ngyB4~U&LWk*7c>uHnP5K}v0+60z=*lG!k"
    b"Z<~DpTo2Rmk+7WWAIHM-*ZMbvn3~VH3J~@Byzm_?zu&<25Fzt#(hZhhn|uw?Fu&f*Af}d@bQP|5!m-LQuIu9G5K|lK"
    b"G!B;kD6T$4&DxD^2+JEVjt9$kn|uIH|8VXSoUYfE4Y9I~Ue<8fR9_FGWn;n(;qs3kt$>)?Lb*P~)b^cR4C5SX6#>_8"
    b"?E0f{`3jes!to(vmcjDBbn=84*@X1Fa5^u|2x4kYwyc8FmrY*=F|~bj{NV3sS^q99_haiRFwW!aHbN9_@uLX1Ui?1x"
    b"@O!SzWWniUkB31N?Soe@xP02dfe<;nr>Dl$3@?fyau(Nk3Y>29rZU9Tc7>=hwJqb+m|FZsFBs=IvzhSwowhcD%XfDj"
    b"3D<Md!2=LeJHE0VEbqp}y>NaVpvKgkXU>De3v1Pw+QYEIVruGqJJ~Qb70sjS{O5j4oW)YlQcW*_rH1?<qJFZ^3{(lg"
    b"`Ps>{f@Uqtqd<ypL>U!QXUl0${fepmnh*bXvRK}jS`KHeK(bi&Pw`CvVnY28O!(h1HAIW4{T@?8vterJkFL%iA?v~R"
    b"Txd*<g0-yn?6TWulsc_nQ82adPR-Al+D{=D1XE-F5Yt#W(3T$!yP%j_Zm3@_l|mJ?miaI)KK$wU!W=Y@`d3A=(>%Y$"
    b")Q~(dH6#~I4Jk*M8p_PBYi0fWBV-;ALTReq^7lWWiTMM1P|wP0`q)=Yji37(^0R8>S1w2R^R}EbX>dNwR$e-rFh_y8"
    b"Cx_QCOifY>m>QCM!)E<x*tuhB*)7OyxCtwFW~<<sTCUkd^TO2Bl*w1&^tT~@LtBtPhp8bNgsJ@;@>jx!mpi70sAuJe"
    b"sZqbd)cAR0YDmGh<zGBaeomT4@~imy=O0rCrJQQGxR@GCtt_#=K}ATm;}<Ji$o#Ux)cAR&tfBJxE-j{(6JW{_7X+BT"
    b"oqZvN!PLH0N-mA9XqX!R>v36_1D5)JSs~P7YQJJ?a9@q0$S<}015^9u9GjW*96K*e4apl*L%vlClIum*&jsed)cE;e"
    b"YJy*9AqCof<-pXi{4h17L@Y>97+I{)9IzHs)3A)JWr?X3`5>jm)U=pd!7;U*FBWMrH7%xAWK8Xs=R9#OrdAS|8d7*>"
    b"s{}&^W!|v0n3@(-`wK8N%}KXX-fOvNZ_MSII;m7KHBpI@d4INHmp@rdi>Z|wrY6b_Q<MA-Q$upxt;io!lV~wDEv8nY"
    b"m>N=GOif%qF*QVsscA8_GJIpMoWA2+mYCXaL&i%ji=!4((|k;=wBL(F%2jq{Ev8mjbLua~)DR88)UcAn)P5T>QljQm"
    b"ahR>V8g|hzHKf>>8luJ2w3u4n4I9y7Y9$9SA%6>|hLjGbCemVRrGu$S{%uSRDW8}cQpkpl6k}V~VrrV!D^iXw9>wJZ"
    b"QzJ^QBMAA^WFAruX`XVIcUS!H<=sUzA&a9HQ!A^KhMIt>Y19oGq+B7VWs|s4qYhHYzju%-k&uy+Mox?0u>S%~tu#0f"
    b"&9yE5nT)JO#?+8}F*UM;Ff~xpm>Qx1m>Tl$VQR=fgQ@+M=h&Kg@u=Z?uNG4)RZNYo#ngUxkiyIJsYqeZzBuLj?Cb9p"
    b"KQ*m~6O=8pg_P$WPNckPM99C5sewXbYQpk^sUbze)DSJER-%|1qa0#tCBjl`F*ObE;Y75Unif+l7^a44Oy3t$R_EAd"
    b"10y0O9da39YRF&Eb^nL<*njZBi7u+lvU2Vr!wJU`InVKaZ#zVZg$LO+N0h{ZgySm^e^x(Hy9~r%Z|uXk3P`MQ)zL~x"
    b"NGxdTaNP?@rk>2J+#5+2@FOlyKxL>KdB+HqF?T+b+(qTgU9C0@N9DYRi~NS5-l*Nnlvk*??r~mi96iau^=i2-deQ{o"
    b"!DrCBl;fgf-O;<?P%Hb%3^~dkXB@+jGvD>S-GkwV@-KHD&T!LvQhCM@h8MQn{aqwOfmJwAb16f??)w38XDEoCt|vu|"
    b"H0q1}XDK61fE+`wGUcdf;(wKya^AyUZ7(xD(SCHaInz^btlrdXOmFlH#)@Nl>mncCw`0aqj>+x3nX%xIbKF+ubAH0Y"
    b"kAV5yB&ap>7A8YyR}G~x887PmQa#KYonGbPM$B8c%LS1yrX(wL+S?zCp<dRjUk{5B^A7JljHL^DdGwoxrGtsv$9BaY"
    b"^2axxcmjK9(r0b2I;=|Q=8MZXtV&FURmdBbBf3d7=E(I?jmc3wc>|9n=e=_Fd&%;`oc8$1SW4{KmoHyfN)lIf(<M-w"
    b"P2aa-rBU+Zt&>@4;{A3Do!O4uO_roJ+mYvU=~*gUhCbVN|1?{UW>}vh*>dJ8$H$A=a$cvo?n<@-8{{IY&sLBl_dVRp"
    b"_F;u4G_1k)(OVj{>ohx7nEYJ77dsX>>pq^yPNobZ=PB9A;`F%@i8`+2=wVCTbTUEmb=G8#41LaU@ZiXJx}T12=O{7e"
    b"^r|W_ZHZkwS57==aXfA}Cz(oj`k2m178@L78gMd&)xuYg=466%3jzmlp7Xm5S|;Q?H<>;%<PkSUjBTKga}xygtArl7"
    b"BRXo~zHr=;H?XzK0$fQXMd=yhO44`Q0~MHN;@7?@9z#)G7H!94#80QU^1$cthjxyfj?Xa}He+rVJejI<WQr6|7N4lw"
    b"?JCcOSQ9f($qS&E<|9|}Qb3bVm0l2Xw9_iyctXyb+4N-}LWxaU6Skd*1s%rtpCD3&owhG-Or(OD9xc}rX_RW7t}D5;"
    b"lY@?K0QG9|Y!#U1;&NIArj44uIE~EuCE9*kOv;#R>R+r!%6MTRHs)k~R^%GXjbwe@xlJzlk_v3w%=d3eCFXl_pGr#G"
    b"Sj$BvrEMHP|0tPEwY&HF0GTX^6LV#Hu4J6kCzX_j@b)E9B%1cL({PH^F{5S<p=9XG9k!8_jK_07Gnev4kM8KHlF}U9"
    b"C#j^g`0=yHQZeG5r<UEK5~vL)r^=}WfnTlY{nS(b#={j)P)|*K>piH$cSH?b{%6j2<fZSkxyDywe&)@?`ATxbwG|8a"
    b"{;b1SLi_Xm_3BwH9m7wcP7Jr=@zW@e&vO<0H1T#ca<f2&F1;EVB9QSyrE`}F<jj<DTe}J5T=jt0{>gM8@WMV<T^A)#"
    b"VrI^q(E=sAopN_Qfs*Lg+p&RQs$}cQp%VlN)VP!*QGzte*x=kqL7HH|*whAsG=r$H=8pPI#tU>n6@4x?hHuzQKNeh{"
    b"Yx6+pO6r=K*$d+&|LfstCtNK|b{ZO6!Id;=yYYR6ILQuP|6q|T>5MGFMDxJun*6<@bs{T^9bOfa#S;lTqT*@E+0-Mo"
    b"D$-zR>xUN%obfBQfr>~wE1i7UAX;ocVM!Ci2w_YxG03ooxOe#Omxl4+d}EIrDk9C&JX{R$NVKYv*o)YA?3J!KNwmW~"
    b"L}}!VhxQqP8D)a~&o{{=03UH_yoyM>IquFWV<zME=ZY#K?Eo+o8E+P5u6CSaoC4n4AAAeA*x5FMW*{DXTr+jA2^TxH"
    b"_O`W20CmDRW`aqE<Z(pQN>f*I{mQhCrv1Rlr{Nn-hl5BfvvkuG@Oj;#c4n@mzRQV3vv|OmIFM1vmHZ!WIJi<gxPNoP"
    b"HS=o3@Rt+Yn8yQ~QxV4IiK2F+hFVGk1<0EYSETcR?tfK|TDX&#T?3AV7qPr)&@_uc!CQyLDjThya9w6)FQOgGs!nAZ"
    b"9GPQq#nKsH-O(h<k_HdoZc^E3)iceLty003o5?C0ZCZTK+Er+<q@~XtYbo)@rpqGhSg^}|fTJ}HQWEcdvFQisVM`9!"
    b"(7>x%=RH-W1pT&^xN176)xyQ1nv`fBlpazo7DTz=5!Iu`Z-%`)T|FLn#5PyiXp7>jp0*7Xy!_8^xNV|{pL%U_4KB8j"
    b"#T-zhhqx(m>}<_Ifw(fOam^U9ajSb7wY-R07w+D#l_rj}d$PQ?ln~B&sY20~+*}k|M@r1-+G}Q=RM75D_0M+B_`!P5"
    b"RVbS2ohx_kXfVyY>1um`AEnn$vUkQ)23&Y*A0e!AcAvR@g5c~Fy1xU!zwBIW?T{?C9auwJmtdbtSf5%qMtmaeabR5<"
    b"^bF|At*0Q}J(4=rO9k<X^ENnUZQQT=-f;9H_71PG#xWjLyzMV>JS~|ijvwX(@cvtDR2td`W9p<c7i)ahVyJU0xcFfG"
    b"2^kmbTC0n`EJ?(AF@AuI22EKL*2%e8`ijbP<uo{K8<XzB#SEu&$GXtq?aQ4l>vOS&OZK?cPZCuNY1_Fz4Mx`r>eYaY"
    b"?ZUgiYCr=!t5ZE(xtNr9M5Uo++ADjx#smLKZ&Vsul<~8M4Y}A>o1SMI#)ISy4&B_CjMH~E;cl^@$rRs7?p$nT?dZ1d"
    b"(c(ksS<*d8H1z1K@$NKuxp2rS4=%=9y6uz)4cJ2CNKY=-CZY8g&scEG2<hp?#cY?F#e1cLRvts9c+ucuW}g6WBMu$*"
    b"xS2N%+SW<<)F?uDzW$DFjc5==Y#FPlLB3ku)IkwI*&f{eLJ=p?(?8cmkq+uU<)-==ahzQ`$$Xq~{ll{zd=z9v%C3Gs"
    b"5kg~D+wMLzINDh;!Z(1L{FJxWHy&8IZC#|~V)|k3;mT++qT6`C9~Y}?9xeAv5-~i}&HcI9BI8%5{An<`%lUx;Tx{af"
    b"w<;9P`(>zU;{ZzBdh@x)34%6bhp%f=jX<isVK$+`*ch*7fkqq~3;oW4G_Vclxi(D{+4l_QG^N1`J&(rCxLD@@x*0d4"
    b"frEWbk037QJK3#U5S?{!TRN$^lsLFGpi^@iNMCO@3l0(P-z6LrJPPc(bn$YCl<?{6EekmZ;s;eu53Pr{Z}n(+Xb-XT"
    b"3zN?+qy%^Av7IfFL`j%EuceeQpaV~|OcF(V-41ERWH`;=F|}2ah<T`SMr%vb|Lo#7t&ai!D)m$v+Tku$wuLFk9`!9O"
    b"!UHHq^~nE)(}1kKxOE$VKb3_VwxK~MQP;K+Mx1K~e(fS?5Sw|ea$70UdS;ilZ8IbZTe|bV^(|hl@(OBb)*lBz4Xw|V"
    b"YfwW&=yp&;>s2!bYG^ZSc7Uo`^u-ELL(^Mw8|r3nI@E+3+P=8?PzyVM+8=6WV^Ot+*46(Q{M@){DR6niw98OKb8C|h"
    b"H8iJawT9;YQ4eZp{E#j1^Nk-_Lk;a9ORb@aTe?AotZko9Pz_^MPlX!V{uwi&R;F__2C8DIBksZF_x6v2!}LiGP%Gnh"
    b"34|Kjn7y5#GM02b9x7rJG9#hl)jQc8YGt~;+d@rif?h4Cp^bVO0Lw?2i(z~(9Q@&W4DLPxmJ?M&t)UI_bcGt)+08<z"
    b"a<$(37M716ZwD2z0SlsG`Im;ig6h|mu%%E#i`;kxuJ^_#7BH?OHJ(8Y&7$#GSpNIlE>I<FKhG7GXSofB<-6S852ru4"
    b"e^ITWC9$A3)?r>1INTFMLUnB86a%>Yhl*+qt=)eDsG;dsQ)_5Z{o26w`&>({q1CohYiL7nE`{X>J@$Z_*i3u1hBho*"
    b"t)aEEQ)_51>!~%grZ<%EcbvKU4lFm};A9vlyMbCmi}6=$Xeo$VLrbZo*3kHa)Ee5pB|YKtH3HNcTCK$&;e4-YY7On!"
    b"oyl<e!Zm6Qttp|_(1wMpHMDL=JYk%PU1z}WC+n#-G{cP};Cg~!wT5=1jaoyS6sp$H%+Dvm@dRJBhW2EFT0`sKu+SPB"
    b"@7ufTdOxvf+#i{*zG-L>aVRogW>k2*>}Q4Q$HHF=<RjmBHT5iEL20nB8X6mFGG8zDvukL2FrhtK0vcNOg!V`wX|QYs"
    b"@_`AGT|)y}4Xs!jS~d=^=o*^I_l8~ATK-i-<NpMTWz*33-{cy8p_#w$Rhf&1hWuVb<NroO6K9)+6q5O)Ad{4Lf&5a^"
    b"(6Dl(p)pZ4g2raSkXbBMXXZDM1!L)|r(n8S|LUoB-KyGGOARa}YYL)<(vX}^*3TN6p{j$f02*43koh^CtZ(WHpF;TG"
    b"%lZC?!8Z<1tD)uTWU=7wn4dH>)~_M|qM_;jMngk#;AMyjU#+2G+4eR$GES(s+1#BhHAPx54UI3%t(LVKS~d+Wdt9t<"
    b"whm9V$1b{t#z($wdPo6e!<-=tzsZK*;^O}-C>j3TZ1_LfI)!}FiPY4L(4aIlw4ZAE7Y*&#kjq3vGt_EmC7_{k;blcm"
    b"K?(UTD1D>ubde%xXu>>pU!cI|UEUg+p;kl7rIsOrmYasg{Beb-%li2oyAT>0J6omvqM@;WzVOLaLlb1v(2yVIU3T*9"
    b"mroh~d|8nVS^n+rE60)O>p3<L&3{`iLk*3e$2oS^c7$j(G>v^T=#OY<CFNvkH8ib;CMoc#NGWM(Ncq>$Bw7uv@ERJT"
    b")zJQsh9=NzXj%<TtD$K%G>v)tzFdb~z!T1bC-o}wWd+b`Xn*vwLaU)^H8ib;Rx}z6(Q0T~4Na?|m8&;)wHjK9YiNIy"
    b"lZ9w-7Fo^I&^Uj(mPMMBIJZ1%XjmQ^8d(4h4JojO2Fjs^hHHR^W>927smwLB0_IBrS`AIBp%q(0!~P--4HQyC!?YS&"
    b"!5X$!L(BQ78=}?Fv>Mu<)6ftN)6lXvY^2y48lu(Ev>KXLLo3_-qUFoh`CBzKPB~1EjA%79t<><Rw`HW%Y8m{wjL@LG"
    b"p;1~5tt>-EO7tLwl*4WLU(nEy;z2W74eeh^sjAh`N<l*tYBjX-prH|3Xr>&7j1>E_qFh`ri}M2Dv>IBOXlRI5L(^Kc"
    b"S`AIBp_Mlc?GN6qko<cZ8lu(EG*3g5XrzXQ6iGu97xL_@_!=6>p`jt=N<%}m8d~|$(EhM1t<})}84ayyXJ14)M59Vv"
    b"LqoJ0ng)03{yQ34B-GHDwHxtHA#z^ImX|dVCD#3eUNE90CS&w+Bvsg^@--fk3g%xne~F|~a9)}~H4l}c-LS=;sEj$~"
    b"L(6TboH=eBvK^K4`u6?efyPj^6H{KJF@h9jZ7v!|4ery!2#u4B7$0*Ny~x*9yfZ*AnmpgkPG`tblO5A0G33mf?p=E_"
    b"+|XyZQGbS;9{K9-7={;iw89CMfA(nVaFu^%zPgjjKYNxeQ2A$_4)84*X@Z%uCzqJssL_x{dzs$4cZYAO&y1m3v~PHb"
    b"86#dYXO|;0j@m3(n>COqG8-RaKIE_J_2dlmp-Iz;d|OP0)*1XD9+NRojHnofd86c`roAw4-Dkp86R}3<g3rF^u|~S#"
    b"=*Fs;k_`?`tb{2^j=`rISRBO+QcAEm$;X7mJFH5mxKe~Js}l3x^?A=(j_NT-E*z7iEv6f&sIw(q(pA(M*P4{E5~wZ6"
    b"fYz)uYDj;^0aluL_?S;JwhZliFeq!l9KG^pAGVCQIqHZJTaLEbzHBX9&YkZO(wObR>d0^eY!AIzpAOw(`?5w`NBFaS"
    b"^#-KQThCTvv+E2)*-9en#L&;|XzEhOF{jzlV#`_mYp@UU7xXyf%syxo9^;s-<4PV`@JVHy?N7B(8D|HtIyiA;JSXYV"
    b"gB&mHMu>pT@ghR9ws=lFR?SSLqR!5xJ>1P%#Q!8YWzJb-!njlO8Yh`LlNJ`sNfz6h#dqMwh>sY}NZ}?3Zo2O5j?2*c"
    b"dmenmWxTx&Dl%~;(M;D4;7W4wtS~oxAgC~;Lo+;<dfwm|g~tNjJ@!xW1j=RjyPbG~VBZk78~&8v$DXK%KQ$SD?8RZ8"
    b"lpwmD$lwJ~)xPYS%^MCDV8ap#Icm{z|2RU<yRul`mr!EwTpn#BVnO%NVJC@H;hcWhG9neUANwJMNTXEqbY001yNxQ`"
    b"tnb!kD%>o<bB_u)liLnTBOTCsUQw4x2kzmd*_BBdYCNRwa#F^-J^V;8DQB8}+~1#+^U|2|F=QiF|I|7t*+_Sc^@-1<"
    b"0$YA;m`Xf5zUi4tJhSs5RpMEj9R?@JWNJs`_?=|3z<q8XH$7MKSihR2UYKbA*2>!{8QOK(Jts=WbPhYLL&<ne-#6Js"
    b"d834Jdw0rP_r>iwJ18Z4qhaliRE%IpOS9Y5W~xos^N!SJ;rwY;4^hwg%~|~^>bc2^_hX*&E1_2x&Nky$;z?UarSX;6"
    b"=ZmRfd?krmS;zAes5%|Hsc^IZ+$S~Sr-|F{=(&Y|lOOt|LJj^+qow?e(*hYfBj|mwK*sBwz*;VlGn<clqN2{!1D^6}"
    b"B^7mcpo61|I(x{Mju9x?bVFMebyj)Rn)-sNlBN^pED$764UYt=s59T=`$h@U1TTGCsi?C(={M`?GZ}-JkFE5%Sk%dk"
    b"LHhlG;K-S9{aA3t<MB(OE15k0w4E?c68b8zeg#(&t#ALKLY!pXu(m4d4B6fp6U9l+?A2K>S|_U7Gps>Hf?coo$psaY"
    b"#mD4bE?1<%vYF$j893v*oN6lStoy<PD(cLKYS+xr8IOwo-%Y~^;Yy>oCk^8PTd|2}NP}wLi<XK3K4Z%pL$Mbz&B99{"
    b"UMD*Cy3ZOTXS{vi11jnaKairL&idIbRZ(Yp{${6*nT!uxO;ps`wSy)q>TK|Va20jtw$%6?;9{$v)>ctxJjwr5)Y+_2"
    b"jrk^7V_rM1n7WdtdY3+$#)50Z8eK4RB_Hg5r&7(vO`oSy%{~SN45}0l-1h$Og?TmN)VT{P)okl?T4J6knmVeAl{8Rr"
    b"blMb^YS#ZLTcw&cSYMH6;YFmp|2V}WP;g;H3rmY*fFZ4Ozp@uGr~O)$YPM_atIL+oxZrjRm1;K5e2+>s8?j=TN;PZ!"
    b"e1l3gi|>85Y84usdF*%ET1vDtnyOOGCQLuAQq6WBO#NabB|bKBu(OE;FU%?ot|}!MjTWj@GiQm7N;SLRwMYGG84@;f"
    b"ZcFuO@jU0NXR5~o?-m~Bwo0<%$4LpcfdZ$Pdp&IvMW3f|R@Vp=d>DDwuSP0(-B7T(rZeu7p=(t$P!M?ae}1*Rh%@VY"
    b"q}NIlAH2#?sb<XC45D_7IQix|m1<_!^NmrR7%^YmafO{TezGrfq+JSl^?aYF9SvqrZokhS;MMe}_qUG_R<^qzV4onk"
    b"eWOjJ1Hi49@3D4RC-VAqUe6&}eDp+hi@F56)r$!i>c)suqo=A=v#?7&RjS#zRYN=1O9eaoo2gW@>)j4Fa`Ym$y=(Wt"
    b"F<G2>*z<^ECKzJ2#oGzsXB4-?oSgB8bNg3xQji%f`*WO<#qA&7p5)BMoM(8djI+HRbW>zpZ0DiTD&x$iuE9VV4Ia(!"
    b"uQJXeJNP8Y6Ge)<{o`D?Sid(lRK}Ufu_G$u>{O*0zV&JFIyCic11|Re_U;5OhWCE}_)I&y_G+8iQra?+k}DPI(ncjp"
    b"2k9ht?la1nTW-l2xuTM!5WaHc3^^iqD7o)qCHK+aXC6n6{P6eve))R5dYNnYX+HZr^UO0d+vhzobRFPkOZ?9RZnjZ<"
    b"H{fQwD*rXuDV8m1@)&S4e(6@g%`S>ES~y3ui<An3CagGbO3j*0?&!}tSG>$cMAcJ`2i&aB;9?DzbnUzf`v5mP-flSH"
    b"X5DPfZZ%c0V`d8`Hxp5PPrNwQOe!$DnlZvvMCpva^w?F!whxX!<fbPanq4`-O~rat+xDutp0L}v3Z~6fY+p;0<?iOP"
    b"R;-7uyEpAvS^}z>bL;z{nmM{%KINe&<ljkTJ?zD%+Iqeo?y?EaySsU)*q+la4)*k>EBn|3XVzBdHE?G82Yah|saVST"
    b"<-Hans*!ZCdyAW_hq_X;rHIn5<+r6}n)aCI#6fQn)%2c41MedCw#mdQtr|(^J(_mBl{cNca`cu~N%9-3t1a>|l{VW;"
    b"^L<oo=w>CTW(#z5$M~w)xrs&2erehVR^Ar-sn`hfm)`y&s>O`cpqllWZPzrwO1MwCRT_}4ZJBoUNPvoM7*E*-8cBn0"
    b"X@v)>*jEb&*|%<^)sS)q+{_`V|M@mX(iQ78>$f?<=BbTq6l5zlS%2k7P^MzZz`UAmjiiNxGH$m`)85x@xT>9zbkLP$"
    b"fSWm-DQMH)NLqW?h?gBqWTzE}o_09M4y&A=)R7f;NF4;KnQ;vr<4z)~l}2%&PAYb=b~4qO72ldt!K1T^Z84YW6l^Xd"
    b"w(6$_t5~N0Sw$BkX=K0?P|Y^1?DJkVYqPC{Q_b4WLaJGWCQ{7?1S8dKcgl25HS4*t2d9$>Mj+K}nhsLU_B=A@RI@-`"
    b"q?*m^hg37gB5zJLGdpvDdtZ(QQq3~@BGt^})(uWIOVUBAS%qmxHB*1Ok$eB*fk-uTT@uIXWQ|IkIZZ51AE{<zR-NKh"
    b"Gu?_vHQVKjRI|f+NHr5kk!m*95~*g#N_;rgEGiJGW@+I_HQT=ssb&TPkZQK69#YL*!Yw$}EV>s`&2mR9=i*cCX~FG>"
    b"8ueB+J28<fUoFRxQ_Y_GAk}O`AX3dTh9cFB_CTuHR0pJ*O}-M(sb*6eBGoK*DpJkb?^AKA+0>g8x$>XQK&qL@0;y(Q"
    b"TO-vhW)4!#YJ?-zOg9**X4^fHYSz9bQq2s^k!p4?J&{w*2ydjCjla5_i_@_NQq4-9WpS_9J?qOYH=T!6GxPOGHKT7_"
    b"<<^g_fmE{wFII8uTQf*CYcmb0X8ayVHA@?bRI@8Gq?)CPk!p6}a0Bl5T)#(g>%#((YW5@msb;J`QqAgwAl1xq08-7E"
    b"G^Co%oQhPlledz%_a(PLs#(<_q?&o_Bh}2W)Qx-ns{TkdOEN*KnS~Ql&6*e@)ol1Wq?*+=MXK4k;Yc+*)!@5TGu~&a"
    b"8Aq2v{%&4b)r`=1x9NYVW<>d_8S_J`8B<<?#P>33?-RJc$Dhb|*Yo8hrvDz|>kC#B@x8<s!<1j(2i1)J;9X(W?E6(S"
    b";%`ySKGDCv$Nyu>(q-@Y0Rq-AANYZ9spa>rm;bT2KuSIr7rv`f=#PN};zK+9fm-I2zAuRjs6e7D<n{-uX1uo{mr>0s"
    b"z>J9NmO0f-#)SjC+53=1oOi{4A2OeMFCn43X<yhwM!~6OTIB!<G-pC+eVb~g#XTl0k5!=G-3P>~*_RqNAK7&T|D9@v"
    b"GDso-3D)z=QO)?om+ZRt2_LCXRWs(>R5OFOC!=yzv-hOvr*zqyO=VOwgAd*nR?WVknvw6%%OB!;>r)b+g-m?2Y6f;)"
    b"S)PjiYWGE#(|vtt8%)`E5%i}aGyk8j)&6;^+51}lNDTU=R5P|5)r`QZ+2<0H=$(YbFWW6635n~jiT@q)7bT=GG&bf7"
    b"-#z-@wfv4))-T7ql79(2`*T$@^izR@&G=<_v-c!6`Ps4j;j-c*Irs-vGp6jtBlEdxMwC&_KB?uhBC^)o8K$fp{3(fz"
    b"RWq!bVbu()W>_`*Z>eSkR?V<#_ES@^u~;?3su@<zuxf@?v;R<T!GAXwKUU3tBh`%h(X>riHN&bIR?WVh_#%FY_`<3g"
    b"R?V<#_Is&j+E_Kisu@<zuxf@?Gpw4GubL5mgKGBANl0G}`IA2>m;HPAlh)7nuCQwM_o-$CR?V<#hE=oQSvAwfsu@<z"
    b"uxf@?vtL^^Bd}`rd*V-6HTyGFv;Rf{T&$X5)eNg<ST*}K^_2e@<c3u<teRof47(awHN&bIR?RRNgH<!En*BMd8U6RD"
    b"W^$~W;n5dX&9G|rNwfJqPg2@gHN&dee^E6fuxf@?Gpw5Z8miep{P)YB-{Hin*&m{sQNPT+FXEpXV`J6qC#q%yR?YtH"
    b"FHZD=%(Cv3>%2z(gu67o*REBBCx63c%?E_1hDWnP84<?h8m!w&gz43|)WU@*prh}12i2@6y#Q3Rj#4*$Qpt;bxalhC"
    b"M$S)nFCyLeJzO`+$w-<al()!8#f#ECI^=DJ-Fret-Zr@0(DZ?t1Nm1#8*t2;C#?X-Eabu7L26AjqGS!Hs<~1;<z{fq"
    b"3J=GEW46^}J~(E9HxE=)E1-8q+ycj}ak$P|o|4oZJ@!0LDY-FblrhhZobJ8+8qZBVbWM9bUL^h8Zng$5Qo-NXSH;Vu"
    b"7p-?_#miK5@!XxtyGF+`uX1?T*mn2S%z4F3!_#|dUa`U6S`F`0Zlw85pGeA$pSI|vE#;<OdE{9e%1gFY77;+biRgqk"
    b"k9rf4>6(|+Q6_(sg9~-kpxW5oTd6zrc;ATn)E%u6tHZPThGg9S&Ki6}UOU?*D!v_BvJ-Jj4&-W&vtqu3#CL<qBfcvY"
    b"(xup*pF|J7o&v^MZilel`~pRdWz!r4N^;5WTy23;wBeOtoIokDd|t;|;6lxBH}s~!MbIN|QYC>amD8nazQ9##zNny@"
    b"z>7*S?lC~%B?~$~e}*86nb>rQk045K*p|sDf=s&c#7<d)O!>}XOKk)Nbm+EyO9Taq=}qi9S8$TW6jXJoP{f`(YzD?z"
    b">X<`qgi1-P(G6Az-6>wzlQN+vzp>(CqR>-g=k+SBg|U=Lho_FhSoZ9)3Oj_E^b4c&8-<y2D$m$mc%O+RGR_F^8w@OU"
    b"t|_t??_YgSPn0Czw$1mk*n!NFhl|7x5}Trk$6_x*{`t0q*h{)?bc|T+C5wGL%~RZx?`m_nuDGQ}dY0vJaX34=_91_9"
    b"B)u|AkuQ!^1lnA$CeCFt8?5Xs&NZ+<6u3lUBptDHHi&1dLJB}U8=BH%y;Mo+MNe%bRZ6b)9JE5}MbVmDKs-}5>2g$B"
    b"Kyyn)T8XQtWJrtH*1m(C)tzK6_pgC?<~DN;h-U%m8$dj>snn%FW=Ad#(sz>CiGmZZZkH)Z=S5Rj%9Ok=ekxm;QWBss"
    b"ft9&ax57LDH`DAVXe#p(6wZ3KMHZt~x#IcevKaj<cZ~m%t)TT%<k_-J`k~Ia&9Y3n^w!8`8cs6XVa<R#TO<kv>P&I3"
    b"trM-3Txa69({5zXmGZW<8$UX*D4uT44``<|oo=q46n86>_7ZHboY0SsRLnc$b%jo%Gvgd>=_I**yB+)Kqs)O`DOvPU"
    b"1M7J{HjE)@Fg&gbV<@>aq1{Esi+aT_1@TPnawibamg`Id@vKMhDj=TCpL-F+v-B&WAfCBao(|%f-`#8w&yuz3gLw9`"
    b"zF>gdL4+of3JV@qmb+3qO+_G{`9~}P@$ATmVjH=aH1BnP5YLvyo==n~(fqnKKs>9p+GK*fKtAAZEfCLwd!~YTMyz`P"
    b";@RnL)JV;t?8O6AN6lz<%}mQjT23;BX(5Pb%S4VKp6O5R1LB#QLjZ_p=5?lkcsBRS;WgT8w1;-N0peNKfx0O=nTj2L"
    b"oOtGwl{}}Cz1Z`SC5UJ87N<Zw8#AwAfUdn*bh~E0Zm^d8`m0RcSXLu{Dy^$x(}px#reMW&s=Wg7tmlN5Af8ozupGp*"
    b"f=2lup7pJG3dA!Li?tx04R@^%;#o?gY9OAyYGerFS>0{}K|HH`%m&1>3)dV$Jlj~SaHoNhG|wlqmq9F>oYFDd;Eula"
    b"4oPtpC)u?u`c;)^cKeko0G}nhtFNyb%XTwNR5O$cj`g&2FpOobrI!Id8-C;wz-PS@w*!1OQm-GtXN47F0X}mNdYEPG"
    b"BFl3L6B@fpN6n9(W$Y`z+ht32;~4#X--yEMuF~N_R{=g#54{2KnR&q=fX`Yw?FRVF*f9~{v(-L{0H19)-)~q`#nx_A"
    b"8du9m8a;O@z-Lbur~p3Oy!a@<XLgMp0X}n1F$DPRL4$1opS=z=0QjugfpGwzB^RjxJ~Q;PIbJuG-51*s;IrjtqX9nK"
    b"lb{0l?5QIU;Ir4fiNnn!6)MwJ&n-mMEa!PVi>l%y_ofcAuoqu`Stz$y%=+CvDyZiwwb+>o3|e=K1uN<sNoU<Gpz050"
    b"UudP>vow;faUk_ABNaoc3<3ttJzfS3TD##xT^p!a@9VC>p!vq00|rg$DQRVuB)2W`0S2vR`^UhbCHC{DtTPpfrbnyV"
    b"NCji3Tn7eC;LsfyG-Fj5FlZxp9Rmh!+ReLb?ObHc%q75}6&+dt4BE*j>IdwK*sAB-0D~6n{|Feg6{|ymL0i0VBrs^D"
    b"s`J30&D>WSZy(LN#s>j|W^9tKP^N3IHGc6>sbW`qb;xoMQBS-&1B15dSsXBEJ<J?|L7US3FfeHQ?2DQ-PS>v4b6uat"
    b"Dt1Nhc43YpYGe2z(9mSM1)!m|3)u-8nxlQ{5T{tyzVAcO&}zSm2MsNu;t9~u?9bYQhPL6({u)i9S+9&yjxHj~<F9)m"
    b"E_d|n*Y3WysfhAzq?OZD#SRHK?b__ke$Fic|LpR(0V7>SRDekI#8t&E$X^NmSx%jL;Gf+K-~Fn2u-21C4qKbQX<3UC"
    b"C%K!;`Zv?DbN8l~TT4saWArDCe-8fHqet1`pUu|Y0{)rNbr$@yOx_Xj&l(LW0RPN6tR?toWVBA4mxwy1H3<B(wrafl"
    b"E#4ez52u5Fw#nZM{If1|Lcu>%?`jYJS;!JM@XxArngjk>zbrpqD;HT8qulB~rqXb=2!PMj&RYX~<}}S7;Ill%eSpuJ"
    b"8$OZvso26L`2e3K4mPs#SFw*q*z^xb(>`u{j15q+(_eVH2O3G$b?iVq^I6A<XS_In5YI;Orh|A^che%%HaYsI+B`lL"
    b"WGh}c-|lEors725J`m5^N%BEF^R62L;#ocW-5{P7Cgikf&r_2aIYza=$<CY_`J{u1jMi`dtiwT;?fqnBM^-%2J{sUN"
    b"CS7FQ$(x=ZN#}M_u>oyUJ9K8nv4wR2KGW>WbPCoJ9uigV9;{-w9k^V*i;>hZ*1T(%JNgCl+rNj;jHe*@OxX#+XWr-Y"
    b"IQVRBH3Xlv2|@5#tq}-5<9Q?atn0bU9Ax%nCxXwaTw2V*U}8rEpKa)i;Ipo=2tKQG<}mmAJUaxRsnQU9HtrtD!Do#F"
    b"5qy?-7{O=P>=AtSS3d-w&De+FvqdE@IUsC$KLnqp<j>(?vH?{Qe0I6$8u$8&c?-BHt&ZTcPCF5NwzU?5&vaWN_^fac"
    b"g3tPRAo#3WMFgMKuto40-xR@T0!IX&{WSx@XBH>Na^-|1A^0pP2Ek|hY9RRRaV-R&4faLwS%3+G&$?Dc@R?;Yg3lHR"
    b"5PU|oNAOw5JOrPqZAS1}cuxeM)glpmW@d)qvxy-HJ~MDf@Y!-Dg3pp`A^7a6C4$eU@DY4w8j0Yub7lxW+pq`0XVWMI"
    b"pN+eO;Ip0^5qx$y6v1cB79jYn-W~*>Rn$Q6ncHOqpV^ltaPZmFt_VIWazpT$v^|2)CO%E$0JHeJow@z8*ofe>{kaG}"
    b"Ti}Y|Gh-_RpY^8@e0Hfdg3lgxM)29dg$O?D7>?jG{y7Anr8h(H*`8VmKAZStHuw9dUq|rSYi|Uf&1MjM7E>R=XKREA"
    b"K6||k!Dp!~g3ppe5q!4Q>}SGfB4n>1FbLLbd_#d{pFWfWpAp{!pMAB!-vd6Qe+WLKe?ELh{7LXxnJjIj`bY2?Sq3lo"
    b"e)x>|SU3A*4~eqS&sYB`$~0{Kj|==#F1~*lK4X41e8!XypE3Uod`A2-@EP&0&3_$B0*e8`XBEI@cnhDAA}NQOz3H*v"
    b"giP`IQvUnyi-XSy&O|E{^4H)qF0QiZiPoF{xk{-7^+J4a$TU+Pqr-eH<X;j#BmM^X><c6o{~dgW8aDCnB=rG4E8BfZ"
    b"zRc)w8eRGDnI7D9eS7kK3!f36_BPC?@L4$|*2n57!!qTCT=pbI{9EuD`>VreW#i(%V{|@;&%VIhl?$ISZ{yPX3_hd3"
    b"13qIuJ`;W5?dWntCNO;V9q<{6;j{k)d`5l-pYhc{jJ`g@l70X_(<-O?`d0X?eEJY=lK)et%<l)E!AzN2mXy)W)IT0$"
    b"6J^KP{IA1jWqa%|z-OO1WyHtunY;{qMtoe$@=tZMFT!WU|5U)<bzc$y&OSa#y&GfyBJdeQd^0Yr_5Kk#hR-m3_IJW("
    b"#8(?OhR-m3hT$^|pZ#9&8G+%mzXv{3`~G7Y!)N~%e5Szg8HUd=e1_q(KMy|pTWk4Wys3-fGYp?$_zc5m7(T=B*)N`p"
    b"55s2|KKsQ(#_$=2&;9}UjQH8`8G+$544+~648vzXuVMdo@EL*OGYp@7sg{2_d`4jS48vy_KEv=ChR-m3_MgC#zU6uu"
    b"!)Jej0`|{0Y$1lv{&Vn|^gr~p;`fEmh+hdl`(@om;$IqlVfYNgXBa-i^ah5{FnosLvtMw)`RAB21cuKreD-_7XT&$a"
    b"XZqg{pAi^7!=o<@pZ%%u8Szu$v)}QiE{4xAe1_q(-yJ?9em(e%`2IVbKQP9|@EL~BFnosLGYp^o=ixIMhR=RO_^cmf"
    b"mi40MUWjT<cu9L3h9nX#`TpM3N{E&ktJdU8h-j_jgHpQ@(QMtRtzw8w`c?ZL{zRr+ZTb9Fq>^;Ku(%Pa<fR)1?;_pE"
    b"c7+!Yl5YGs%_>%8Bz<Uq^?78ZqJizXUgT|tSdl=Jw+%|$1l?Dwsd1~cv{cQ3)HiYj|Lkhs4)D*S4m*aaHPHyM+%Zkf"
    b"l~QG|1^+DbKq~lWiK=Aq&*n8<3I3U2om&mH0{OERn{s(><e3V#sXRCJnosw);)T;27w(<R3uoQCHXOo>r1i!r`tTwZ"
    b"*G68S!;7I8Z%KW^i_s5m+Dgb<%8a*Ac=MJTj5vCI4X>El)hx@1S8UK|vrQi5MqY7m2L9QY^`YROEg@ZODKD9(btL#_"
    b"6SM1qe>SZC5%AA=fqR=$M-5)CY`BHGL&u+-3I18zI{m>vt0Qrx`G&lcCF%G1c4Tc>vJ;(xB?oe6{5J5<8n<l%{@FH*"
    b"y&d>o)VL@0ck{huBZb)x{3JS4c*CB5mVW-`!{VQ<1PPu6O7ilP0yTkBl;z)IjzB4~Xm`a{;LP76ne|-Ytf4IF#}{}}"
    b"x-aiF6?n;R@R%)vDCW=<V@E-hUW38scL<W`s(DVc1WED&qwW0!ne>IDDK`X}3PTGY-3m^!km7Zr6=L+eY~F4vRFYTu"
    b"3r-1@68-1hYYV-oWj@EPg|U=lr#m2??O0k7#IrShE^QWOD!k_yG!x!tstt*sFT8D#Ke=rWVKEad7%3GN8!Ub{?x84B"
    b"QJPw~S(GFnIP7^Ju>;xLzLKTbK{7Y<=3%kBtjC2AiP)1b78eJLJvAOZQeQ0g5<GlvGeI0qJI{Oq@L907t4bWHSbRHO"
    b"LtM-ZH&Rp-7aL5-yM9MvB)!;k7{F)5kRpK3EK*Mad}e>AqNh|T$*g#1z0`}Uwl)snvsxPt1AN9U6=~HOyDeK<#GV}0"
    b"q`tb7?82EB0H4vd)&qQ2GI%Y(XSO}t6v&k1U@9X)rWEbX=+2WVCHoxm17r@o;Sr;H${ZvU!pBC-+^OT^tN=c%yHNw+"
    b"v*Ye6fX}ASZaYI3qaWHget>KR{VaR}z-Iv)4AW(q@+6N7t{P6VByVqk&+PM-0ep60ubC&Ulo&QVww`t)-JPpj&~EA*"
    b"GtM2Qy#%w{XZEFIv^1yZWz#YGFES=qq&L!cZbaJ98?`Fx4$Pu&GgYG(>(I9i3VH_LV(iF}ml>lNJ4qDJc`V~a8M#aV"
    b"@horaa1hVdEt?PGS)}HDH>N-_u#n!wsI>gfAFyXsY_hR+rd&xL?!6hrGt0TnKs>WhV?aDZ6UmYn7eG9F?fbC1+>2^M"
    b"oC5JI&L$VcGqo&V5YIdwM<>gZ=#cwz5YKFP`GI(*c~cX_vkigKAf8cHB_N(%s6vBymfgv=gJv}QWU3#CXL?P&ZM7D&"
    b"2Qpqrv{q{c_giXT(Mh&ScLKm?%7@+npCt&Q0Y201mIm<IYf~d99jU<Sv>U)@ft@+{%&z5XfX_<&YydtRwKE^!Gp8eo"
    b"0H1XgJi4SCtYr{le^fV?9o;EXqN`$0yDm;pu;Tc+r2wBD8sH1?S&r7`6g{aRG=xaiD`H*F<pO*rt6hhuAFLIU%p_Fi"
    b"sck-C1n}9WF4X`&%PtxQ@L77zrU0L1Te$*!W-#svz-MbO-U9fHH*+k&XX_>(c~Hek=5AaI;Iq;!4S>&{G1>s1b<$X^"
    b"X6Pi#A5~?z;eP!AtGmCdW-2|nn-^RymhEyi5#Y0lBO?JmBlw8`pB3BO1^Dc6t>FNlO{^aa@L5Di2Eb<yC2asc%Q*J}"
    b";IqoxE&_aZzQI_4&$5o~0r;%7cRIjlbssJV_-usmVx5{Q)>rJCQ_Dzt*LVfMXGt4M0X};+_%Og{9vLnGpTz~&1o-TX"
    b"X14})Zn87Zg?BeKlIql*3h-HPGh$QS{t8K8XMoS*l-2;B)!3DlYUV39klTlurD^B-Z%sD$m8)N$3h-Io32Om9>(+S@"
    b"z-N1p%mVn#{r)|G&nz3A0Qij8{{X;eN7Q-(eCBL%8Q`;*Q#J#9W_e`kT+7q!xZD=68`z7TcW459)_?qAfY0XEXbAAx"
    b"!?0%npPlj31NiJ2<puCrb?0$4th;I3TOYQv&Qxr_FxJXODi}FJmTMEK2-Eii_$+DWAb`)BFMkB^*}c+}0G~<yrvZEx"
    b";ItOtGY8-90H3{xtOxK}>Wx<bpPjxD0`S?;g3$n<wY;4R@YzFaL4tiW>sHtc;Io_h+W|hy&gPXURqOz_jsTzas5tkv"
    b"L%R0yO*Q8=5>eNuxdMFF)cgp*XNI#bbZnfieWP2y^u{VSKK0siM-k<`MVRZTV*NIc?dK$-L~C~de6}X7@=&K(wpWK@"
    b"fX@!*#sGZQwh^uFoTja1Lse|Til@x6Hg6Km3fX$=o7~aw=;S=!MMPB{IM~!BUAwVaa*WHH*elmu(^N#wYhMKzG?y-B"
    b"z@S}TsR9P=lxY?)XitXe0fY8LkPHmkv_1`iL2Ei`FED81MhpN3ZAbS6V9-Xl3<Cyj&<br}&>T}rfk6vo_X2}fv(;{3"
    b"(5A1e0t}k#uoJ+bEvd*cXpw!ouknm!Yn&Lc%1cBoX)*yAG)JX?W6<ikbZK#uC39BSZz-alxsL?~t-+B%V9>6#_XP&+"
    b"=*gHWt-R^bYs!<YlH^e}_pb3Vl|Jy<3=G<(pa#I8jY{?a1}*<C$DnndH9+d8VsG_03JlufN@s2S-!y&y2O$9>s?zxZ"
    b"EdtWDyL!Z@2B_Gr-c5Z1jiiM<chJxdU*I$}uVEcPLwl647&J7^c?qDQUG;wk8d{A^)BQo2is(6~JGV8GhAgx?(KcP%"
    b"f0XD&+nemQjhV^qjHH+L<^YPevEv~?(F(FX07Z*TjRF+yi1&Cv(R_y|0E%}0d;*|o!U+_hXnl#^fTCqBSOX~9)rU$z"
    b"(ZYsvC|Yx~i*CVhK2P#ml`clo>T{a|idJQM>-Q*{S$~A0g}WjYEq4n-(K@Rk6m3RJgrePUk5IHgTZE$7Z$&8Dgk=at"
    b">zj#Cv}VQ#MUw|06iqfBp=j;5AQa8V0HJ8Bq7jO=?-WAO)Ep3swtE9Y(Oy+WD4K5oLeZ+PK`7d|O9(}icq0_8^Dcy<"
    b"?W}-Mw6kXriZ*%=LeZ4ZtT?nRIRT+)do>Y?=4yvfw6I`=qLFq8MROA%6zz!)LeVs32t^~RArvh%454W2wjvbGcMd|)"
    b"hKxce8l#C&G=UaE(d?ZNigsHIp=dkh2t~UeiBL3I;W=)<W11lpt@TKRqE%mpP_#IIgrXVVcI3+AD-eoyyFEhDc=ZvA"
    b"mR$>>Xd1c*MYAwLD4MBChkJeI5QL&x8z2<TdObqX;)*+Q`?vKZLea*?Ary@t{1!!<hETKy>kx|8Qtd5@b_$_rhK~`7"
    b"*4PK3XlLvYidM@Dp=h2(2t`xmBNVN35<<~Tvk{86qA^0zOpFnVHu>pr4l7&dg;2EpK?p^w7==)@ouLRtQyfPq+BRo|"
    b"qV<y_6peo!p=h(uA{0&28KG!H1PDcQtb<UrV=s1a+v~+36s@xkLebPi5Q?_4&JUw#8X6zXK>BYUdSXFo5btLA|GPk@"
    b"e8Y_RPQ&bPLebvlwSTJ@d?bV+6iwqpUVFhe+fnSNc2rsF>048AeJ+H(&thLT<^8u~R3D>g8W=_U@1tlMKLbT$z5_)g"
    b"z8OVRe2Mf!1u8ym*k41@h~FGVqrZ-#y?e^Y(G>5vEIt=9cmEE7XPk=$Gh8i;2nh!^@ZWw2A3lw*plEMunfc$Ogw}UL"
    b"N}od%T3msZFpBmmm-TVdI(}Ic?d{3;J+VW*@4m`K(KJ6t(TGnCGl&bJXw=)@hEaS*-+h9jX?-c=4=7q0F6(W`OgY^b"
    b"M$tY+(In+?S)Ze58sCVb5#^w0^cPSx;=52ZeT<_0G!%{hi=${nIVjo}zk4nC87P|kw@1+=7)ASUp=cG#N6}C%lV3p5"
    b"G(H+*mxrPW(CDjN6pbmvn;Ddcq7h%J<uWK5>apP*U3QGkesb~nH55(s8N$kcH^$~R{re~yLzF+@q{~aHg;6w&qG1#b"
    b"qi7gK!zda?(SB_djrdnlGy<b&7)8S<8b;ADiiT0NKORM+el+V7@i+g0(2s?TQ8bLAVH6FcXc$GqC>lo5Fp7pzG>oEQ"
    b"6b++j7)ASs?I?_*VH6FcXc$GqC>lo5Fp7pzG>oEQ6b++j7)8S<8b;ADiiS}%jG|!_4WnqkGQRR}g^W=&jG}#e!`8+q"
    b"8fG~#iiS}%jG|!_4WnonMZ+i>M$s^ehEX((qG1#bqi7gK!zkK6h@y#q2t^|>iiS}%jG|!_4WnonMZ+i>M$!IY6s;#@"
    b"mTksg+cIS?(M+S|TA$v8JEh-btUuu{y}E7GDq;q6)2iz$VuoI&gA3J&Oq$!4DTi&OlFZbhZjefe{jC?eq#Id!lHY-J"
    b"Qzz;?Uq;5z8S*{z$ryd-B4rOUmvMbI!i>x{NEeJhrshC~l$e8t7A4664Q;wh+cy)9(5>;))m*8pswtqMEq%EKG_)f#"
    b"HiCvWCu|mIXjT3i0~*@J=A%JFYi?l*8rok+Pk@G&6Bjp$7tWfuYd4e^Nox$^G&I#zPD8VbNCOS+V7M1(XyF~qKtqdI"
    b"b__JM%8CP^p<TId4I0|^ammvuH+83xexa0?tk*(ke=3shIDhLfDpC>K!(}2BLzDTl=20>FudDUzMIB`V3W%!IQG=wa"
    b"r3L&-R51W%l?3W=XU&jYUNad`wDxEG07c`L>_ps>0~sq%0~D=ekr$w7S*K3{ie~B|0~GDVh6jM6DGy$@7bwZ5y1H8g"
    b"O39hsCE5Z9vT=XfOW+{dIrDy+z@5swH?N7nU9f5X=o$idS>IuIW(y+e33;Iff=Kyrqv=%znRG|z=&piHMQldTg%zA+"
    b"@hj5-K6}<U2jH{tB9nZfQW7CQTTS?8C!$T&g;7l6n(dW@QF^Vtoo)(asZG7}fI)McYXl6Mw?UN*VWwiurHjtOVkS1B"
    b"mZq@SpkvVKLQ$lmmz!dXC`rDm-%WteQdNz7#SW5I8oO4D-DStm<Pl;oK}WJyvUm_ppSUtcJV^h(Y30%4aC)JQNq~4c"
    b"<Id}<E?#c1@#Vr|aWON&YL=F`*kJg<es?8C(!rhk1AMlwK?%TT{mra5NR?!YNE6^QpT~s&pM^v%1o-T6S5c1iv{uL3"
    b"8xKlPv$3b#t)vAsY*TlVjkzEes(aJ>lQhEB1LTE0+N-Ot)>2M?byB7z>-3$wLZ%co_r0kmQ%a^dL;!qdzG7e>nS&&!"
    b"P2?PzI~CQ*6yUR?VVVG+SxhSg_^i73fl0C${c~%qhssvaMXG#&&st{sZIWfm*V-q$X*kJ3+xP)|Hs^%jR$56;EnE^n"
    b"D|tQq%pz!|M7pD%5$#4+8aTn3c2mC@IXvS{?e;9z=talq+uM)0La(7`C~ckTHQEFA?9ZT2F@1V=yGoxjm=hhN&lr-q"
    b"jn4F740$zn)tt|GQBB&80QhWM{CI%RtZpR$d^V?PHo#|nw$umsEHQbeA){hj`}MydSCUl=QUN|IsM-qPvy&Q?06sg#"
    b"O(X%AasWO%@Z=7_XO)-V1^8@Rx5EIRRe$OV@Y%xGt5W1iwEZJ7z-Ob<djNd)xQ`g%vuSzL0X~Z%9|3%}G`AAKXL$=="
    b"wAYMglOOZ}_$=jU0KjMM&O8SAY|@150H1Blo(=HXk*R?IpRIkd7~nIz1IYlNJ?iTZ@Y%FRZ2&&o+LeRPCO=CB_$=ST"
    b"8sM`<s+$0xHMtZPsB16Yc>g)TXXDPg0(@q$Vk*FA4f=BM8O1EqQn*S(tuL7<1}bt47kKJP1>@K00DNYnbqV0JU5)Dk"
    b"eD-{<3BYFo&c*<r-3T@U_^jQ7kpQ1nzttAtvu?ZG0X}=_LG3aylD=B=3gENKg$n^bi_K03_-tcEOMuVVdMv<a=V%4M"
    b"XVowNrDiA<yr9M_4P)6C!*-WcGnGDhC<gd!ar<QepAq^A0H19vSq1P}V6Y0{v&6v>0H0+=EC=|^-Es%OXU=N^0X};q"
    b"k~FBUVwbnL0PvYZ&B*|tjaa)6;Irpjb_0C&$bJRDXDjAj2Ka2xLw|tJE{j(Ie3t%L+_094?SAPHz-N_>Tme4YHKzf<"
    b"XS?(I0DSgz=4gP=_BWmZ@Y#WD3V_dUwHgNSSwWSC0H1}6j{$t<Hq8OxGjq=!0H4i#XbA9GkRtD?g@|%Kz69X2-pm4k"
    b"&#o16@Y%I77Xdz-K<5H{mJ-<x;IrUm9DHV|aS-6MlWUg)d^T}R0KjLwW;y_$oep~r@LAK=4FEoK7{D8D6|BV@uM6<m"
    b"&GG&KpUtz10QgL!(=~w4XwhVV&yJrk0{F~*d@F#@@=gx{_)M>=dSBbq?7FbS0H1B%69Mqq!}D7KK1<m@58$)j+p7V5"
    b"cI!6Tso|TQaOnr|S(};@0X`!Z765!^wN(W0S(IWFz-NQ|?*jNNr-=mMvlX*D1AKPy*aCph*4sA)_-yB64}i~%ypI8V"
    b"_FCgIz-M9S2LpUoH|GYxXSZK!0DM;QVg$fvvGLmhK6^Hx6ToM8-5vpamTf;D;Ipu~S^%GQ++PXcvp2N@@L4S{D}c{l"
    b"Y-j`U+11TYLtO6YTR9}IZ7QNxY%&4y%z0rw5YLtvUkCAQLO-)nt|IErqWULYRjh(CNp;f`=G<!x;#u+L10bF)QO*SM"
    b"j9k0|#50G;O(34J<Mlv1Gq<Jsx!+{-r*Y!h!~Od}JR6c=2;!ObtXvS!mJhoK;+bP?9}v$>qeg>xw$~&I#IwxiVi3=s"
    b"v~>sZZ1~nqAf64hnhfIE+H<2oJPW_w2E?;lHVGh}b-LyV;u+OAAH=g#>MV$7*V<Zvc$Rs@AH=hbTZ=(FOIw`*;u*C$"
    b"3&b<EjH@7?MYJga@ysN8IEZI;Dy|0cti7izh-ZoC{Xjf377YdQY;kEYh-dD0`5>P0PbYzR*0VMLbdaq$v{vYVpn;0!"
    b"mit`VzBzz;D?vP~Hl`woXRC7df_P@q=M0EvwPhDUJhM*o0r5;)bpeQH*;f~UcoyAm4Txt>omPW*_H3IB#52dg;z2y?"
    b"TsIBGvn3)o5YLDfnjoIV=BPkCYZi0^#It*2TZ4FZAfy)-&#-ug#j}52Jmc1A5Z@%8{Y0SbV`=L10y#nL`^7UJ`HzWb"
    b"Urbt$#k1d9JVTX2{I|t3-R}_3^uJj=qsxeA<=BAl3AL|@XVedgXVfnyo_!?+G71?G20j-upAX{Mn=V-dp;795>K$vw"
    b"xo7XYFOJsX^WSeG{+D>B&|`=);FZ=p-wa`BG`C6XdqSp}@<L{4ES{Asp7B34?Du`t$Ku($?o0Ar;u-accm@_0LzQLC"
    b"KD0xoJn`)FkZC>UgLuY#5;F5PWTq@^h{dxnif5l#Sp4$EGvXV?GyQVJGvW*4+5grH%Zg`OSUf8)1u|Ei-y@!B{Nmyn"
    b"TaI`}VDSu#XMc)#M!px%h_bc({@UU5WBJ3yBk{k*Gu`sVvod4sPk^#d3jBos`j|B%wBFHYsFuGbo_zu~a&7wq^7i?$"
    b"j7FRPzIgWLU0*SKKN{TrPvi}YXIMPL;u#jtuy}^WGc2BA@eGS+SUkhx85Ym5c!tF@ES_QU42x%2Jj3D{7SFJFhQ%{1"
    b"o?-C}i)UCo!{Qkh&wf+!Oz}6vPy`mwuy}^WGc2BA@eGS+SUkhx85Ym5c!tF@ES_QU42x%2Jj3D{7SDb+GKl!mgqm19"
    b"`xDN~SUkhx85Ym5c!tF@ES_QU42x%2Jo_y|#^M<k&#-ug#WO6PVet%$XIMPL;u#jtuy}^WGc2BA@eGS+SUkhx85Ym5"
    b"c=ij5XZ;}cs5^CJ!8kC^>UAHvityy;RB$UHJT=UpZjulM^uowht%(A8*Ma_t#3d$c-^(k+B|RHEUS(2AMh&R<f>iQC"
    b"W*nhNH`4UdP&d*|{e;1!O=Jx1bU67S8Kb}5($9*_WyBW@Ym&JJj|?xIQF9>Ag>&Lr^$1QpEB0*;;+gvDzd$_ecPkmh"
    b"v$bBEK|Gtfc@v0d`=8DP@oZ?~L=ev=wH^lIS!g9rJez*=L@VA{x>m%lNxZS_>F`D%o-NRF3E@R5y5HRz#fzaMjUpcM"
    b"V)O^*g-dx$8OQPUK|I?rA{)fB?ln2_Y{3~$Jj**jERu5LSA6JdOS!4b>M3n0FPUGHkN_%@E`DXhqaqdRYFRI-qfE8p"
    b"2hFIX2Knl;&D0&bQGVt6)E%u|)vjdo4N0Ga2Z1_Ev9bc{j9ao3aZ3(lGA{+FGryNUK%L$1e$k$vMDNx-)q!6?U-gmf"
    b"<`*dRQ%W2JhGZ*^&hrI^yj0ba9s;Fk-;hO%1WHNu`hzV6UesYdGg9Csv%GffwIGb48&t>;gz4Qs^we1p#U!jss3(Zh"
    b"3-S*-B1ocZIPB^pNRsF7ZZxNYlPsdi77)*B?KlA9nbVGe7lca5cE?CVp%+!4f7DtSN%x3o(N-9#m><3_UKmRiUMc|b"
    b"Ow*t$h-V8{j#m?AD!K=bcqP2eJh*x}M|j&nrq7xSi<z+|w?x8XgHdO79*ZIsQGF_df3~*nW$@3EMky@C4w8Ve*AI)`"
    b"Wi=%|Bw|l~`@?sF#hx0=Eh{b-dkK!O^qC+Ir>FMT4-iMvo}+D4;z-5%F<BboVy0@mqN2FiprGybI}#)5%eH;MKNDSl"
    b"1pe8!QPnp{DblL6v{YJwEP;uV6whQpLwnT!9%yJ|CPjmW*0i^Jj<kTD3`<2?ovaOxNQ>B|2QJl9caj+_l7fb&aMlD3"
    b"t>5X^prQ4bJOm9*LzWC0+PoR(Ktl@(9swGfu)jTMXisKlf`*p1ttMz_i5Im%Lu*~-E@)^$sx;8h5;VL(L)%n(8Z@-J"
    b"-CRIJJ07zYG_;Oq{Xs)BGkCFuR+75mdQEAi<VM7`Ewmfi>)7TBv>Sh(S+l2fbCSO>KZ0(q{=93oaN0{SSun339jWNk"
    b"Z15F2i9UFuh7Fx0w=&JmqK`6qV;$q@qXyST?P$l?kyrhn8!&bf{Z;%+%$sJDa;!V!CAIW1TfijICbyRZiYA<Y1W>dm"
    b"J?d>@E-^>4quMc-^y<|QiIXeIR!%8^qNQ&40TgY`EgeA7&_ohn_ZXmP6FqMNie|p57*I6R%UOV;#SL-+6m9dw>wu!w"
    b"@UH+Unze0zK+%?(Rsa;OR?HMY(H@WHP_zLq9Ezs*@))3K6wRS%@o9m8qMb{904Umldj)`^jdz+0C>piA6`*K-*OmZ^"
    b"Rx%<1P_&4^mVlxOh#)}G(z|mgT7_jPfTG>2ZVM=y;mT`(qD93U1B!OB^$S4JlD4}6igvPS5};^}G8O@f=DLkT(RR-("
    b"02FQRqS=6=ZF8>#C>pgQA5gT(k2w@AwmJ(aTG3(-Mcbz2P_&$|QGlY=x#J5c+B{tkK+#BR5>T`zcS`|9vpBK<P_)o0"
    b"D*;7|5ZM5VmT#&7DB4;bJwVaM4NU_S?IJq`P&B2{c0kcqSCRsX<~C~)plFgsae$%)c_#ykHpBN0plG+^#{i19V{km6"
    b"Xw&>S6m6Vwb3oBDrgA9Smg@O{qVWcDD4Jl=UO>^NSndH7EoAX>K+!xmaVQ#j&<{|w;wBu5Hq3-W(M$v!iZ)^(hoX&<"
    b"TL6mIU`Ag+(Jmy11By0lJ%^%2+A@HmHBcJ?D4K_vHK1rGYaam=ZAmGIq75<L1}NH|RtJZf7qJIh9eHjcqSSXR1r*Kj"
    b"VKks<Z8qKq6fKTD2PoR2xU+zwz3$rzP_%XqR{%u|@Yn+=THk9Niss(T7f`gns&gpXn6s||Me7+}A5gSKheUv)Z7-?<"
    b"C|XC;7J#CyQ*kJosow=a(R`nb0~D=Kj0vD<*-JeDMRUj;3@DoEBo0MWS!V%?W*$BkP_*uwG5|$eQ)daFXli--fTH!z"
    b"Qv(!j)D8|sGixy(P_*+y&jE_&X&?p^tuS{eplId?I26s56$6SkFTN9?XuCGX0E$-A$N^Ba3^Pv-MXQqoDBAR%9Evuy"
    b"^B_Rc?%ul&C|a5w4Jg{d^zneA-Mr1AXm|Cx0*ZFN;X^>tLXOXMb~cil*S5On9Lugqjd<CF6~}~fC|XDF`hcPx^YsH1"
    b"?RnKeFPA&|Mm8-0MH?rn0Vvv}FbhD@t~=fV6wT$JCZK3>4>%O9`XysP(FQp<0*cmhKo+2A23KYQiuOX104SPJa|57g"
    b"Q&aQ-MLR!+2Pj(3-Ccm9IR)+q6wRwDhoUWxI|C@%l8FU?qCKSh0*V&ZU<9COMv)wfR<*VWP_$m_>a=O0VqezTk<n5_"
    b"m2{c{C|c*~p@5<-t{wy^ns?$dK+#q`cL5a5o;?OATEB_s07WB?SOSVRRu}*%TFp)m07Z-Gu@g|V6W03yMXN2k1}NG@"
    b"<A;Ev^>q&i6fJe&DnQX>-J1c5HvbWaqIsPf3@BPoN*6%UnrrO<6s<IE6`*Lg(@IYT*@{z+jsg^|m-}Ww(P}qw02Hla"
    b"svJ<X{%dvvinc{@7ErX88OH!cOVsxT6fLND4xnhO`^Eu^cH_n*K+zV|O$8K9x=a8l+Len5fTGPbS_dfFbRLJIRdSL8"
    b"idG?yL($T;uLFv9AgK+YXq85{XZ{a1>Orm"
)

if __name__ == "__main__":
    main()
