# その他の回収成果：原稿入口と既存結果への包含

2026-12-01。F01 と F02 は [一般 grid 原稿](FRIEDLAND_GRID_SUBMISSION.md) と [marked residue 原稿](FRIEDLAND_MARKED_RESIDUE_SUBMISSION.md) に独立させた。このファイルは追加回収した成果を、実際の定理範囲、元の証明・コード、現在の上流への包含、提出時に残る作業とともに整理する。

13 本の研究 head から diagnostics 一式を取得し、全 Git blob を照合した。[回収一覧](../source/other_math/recovered_git/extended/RECOVERY_SUMMARY.json) の 66 ファイルは複数 head にまたがる延べファイル数であり、66 個の定理でも、66 個の Lean 合格 module でもない。最後に、一般 square tail、modular bridge、d=5 増分、一軸零延長障害、deficit-one full band の [5 head・21資料](../source/other_math/recovered_git/final_queue/RECOVERY_SUMMARY.json) も完全回収した。そのうち8資料は先行回収とバイト一致し、13資料が新しい内容だった。[重複照合](../source/other_math/recovered_git/final_queue/SOURCE_DEDUPLICATION.json)。数学的包含は以下で別に判定する。

R3を用いる包含比較の固定点は `6e235ef60c6eda226038e53a43595abe1f8640d2`。正式二子還元については、最終main `e26322f602db05ee63eb5fc67dc7343af1391b23` とビルド基点31c30caの実祖先・規則・空き枠を別途照合した。

## A. 正式還元の候補として準備済み

### A1. 全七枚 square と残余への二子還元

**Exact ID:** `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1`。

元の親は、有限 `7×8×8` を除いた residual square family。H1 は全 `7×m×m, m≥7`、H2 は `a≠7` の残りを、元の整数有界 witness と全ての既存除外条件を保持して述べる。主証明は `a=7` の場合分けである。現在の main に親が存在し、直接の還元は 0 本、proof なし、新 R1 は空き枠である。main に対する一ファイル patch を作り、静的 lint と適用チェックを完了した。元 fork draft PR #16 の古い branch 全体を upstream に出す手順ではない。

[コード・patch・PR 本文・検証資料](../submissions/friedland_seven_split/README.md)。実祖先を含む通常の完全 `tools/check.sh` は [attempt_02_warm](../verification/friedland_integrated/attempt_02_warm/verdict.json) で exit0 / `accepted`、mainの公理は `propext, Classical.choice, Quot.sound` のみ。これはlocalでの完全検証であり、remote branch・上流PR・GitHub CIは未完了である。ライブ project endpoint の通常 GET は HTTP 403 で、queue/lease 確認は未完了。

これとは別に、七つの base と五つの border を仮定する finite-to-infinite theorem は、[履歴 CI の生ログ](../source/other_math/seven_family_ci_log.log) に standard axioms と成功マーカーが実在する。[正確な source](../source/other_math/recovered_git/seven_family/diagnostics/SevenSquareFamilyClosure.lean) は単独提出用の reduction ではなく、元 private 定義の同一 compilation unit に連結する suffix である。仮定を未証明のまま明示する条件付き成果として利用する。

## B. 独立の数学原稿へまとめる価値がある追加構成

### F13. 非正方 grid の明示的な extreme-arm 構成

\(d,e\ge2\)、\(u,v\ge0\) に対し

\[
\begin{aligned}
a&=2+eu+dv,\\
G&=e+e(e-1)u+(e-1)v,\\
H&=d+(d-1)u+d(d-1)v,\\
b&=dG,\qquad c=eH,\qquad r=GH
\end{aligned}
\]

と置く。元原稿は、実際の tangent map が \(r\) 点で全射になり、\(a+b+c-2=ade\) により generic rank が \(r=abc/(a+b+c-2)\) になることを示す。主因子を並び替える場合は tensor permutation を伴う。\(a=2\) の場合も局所線形代数は有効だが、元の Friedland target に使うときはその \(a\ge3\) と順序・critical 条件を別に確認する。

極端な増分は、長軸 \(e\)、U arms \(e(e-1)\) 本、V arms \(d-1\) 本である。中心と対角行を先に解き、各非対角行を一つの U 変数で解く明示式がある。転置した増分と二長軸 base を直和し、**長方形の** grid に共有中心を合わせる。正方形専用の既存 lemma を不正に不等幅へ適用していない。

特に、各 \(a\ge4\) について少なくとも一つの厳密内部長方形が得られる。偶数 \(a\) では順序を整えた \((a,a+2,2a)\)、奇数 \(a\ge5\) では後二軸 \(2a+8,3a-6\) を小さい順に並べる。全ての長方形という主張ではない。また \(d=e,u=v=t\) は F01 の偶数 square 族を再現するので、その部分を別の新定理として二重計数しない。

原稿入口：[FRIEDLAND_RECTANGULAR_GRID_EXTREMES.md](../source/other_math/recovered_git/extended/friedland-deficit-one-circuit-20261129/diagnostics/FRIEDLAND_RECTANGULAR_GRID_EXTREMES.md)。コード：[RectangularGridArms.lean](../source/other_math/recovered_git/extended/friedland-deficit-one-circuit-20261129/diagnostics/RectangularGridArms.lean)、[RectangularGridGlue.lean.in](../source/other_math/recovered_git/extended/friedland-deficit-one-circuit-20261129/diagnostics/RectangularGridGlue.lean.in)、[元検算](../source/other_math/recovered_git/extended/friedland-deficit-one-circuit-20261129/diagnostics/verify_rectangular_grid_extremes.py)。**一般 bridge の Lean 完成は未確認。** `.lean.in` は完成群に含めない。

**今回の形式検証追加：** `RectangularGridArms` の5 public declarations（任意パラメータの extreme、二長軸base、共有centre、転置、直和）は [lean_extended](../lean_extended/README.md) で fresh kernel check と個別公理監査に成功した。全 statement は原文と一致する。これは一般的な線形代数構成の受理であり、上記の rank theorem への未完了glueを含まない。

### F14. Vandermonde と combined-arm による rank-deficit 帯

まず \(4\le a\le b\)、\(R=(a-1)(b-1)\)、\(r=R-1=ab-a-b\) に対し、元原稿は

\[
1\le c\le r-\left\lceil r/a\right\rceil
\quad\Longrightarrow\quad \operatorname{Spans}(a,b,c,r)
\]

を示す。\(a=b\) では、この端点は \(\lfloor r(a+b-2)/(a+b)\rfloor\) と一致し、期待階数 \(r\) の全帯を覆う。\(a<b\) で全帯になるとはしない。証明は off-diagonal moment matrix の kernel を Lagrange interpolation で記述し、confluent な二つの polynomial subspaces の独立性を示す構成である。

その後継は \(k\ge0\)、\(r=ab-a-b-k>0\)、

\[
N=\min\left(a,\left\lfloor\frac{a+b+k}{k+2}\right\rfloor\right)\ge3
\]

として、\(1\le c\le r-\lceil r/N\rceil\) に \(r\) 点の tangent witness を与える。\(N=(a+b+k)/(k+2)\) が実際に成立するときに限り、理論上の上端と一致する。固定 \(k\ge1\) の \(a=b=1+(k+2)t\) などが無限族を与える。**generic rank が \(r\) と結論できるのは、さらに元の dimension-count ceiling が \(r\) である場合**である。

原稿入口：[Vandermonde 版](../source/other_math/recovered_git/extended/friedland-combined-arm-circuits-20261130/diagnostics/FRIEDLAND_DEFICIT_TWO_VANDERMONDE.md)、[combined-arm 版](../source/other_math/recovered_git/extended/friedland-combined-arm-circuits-20261130/diagnostics/FRIEDLAND_COMBINED_ARM_CIRCUITS.md)。[コードと検算の全 manifest](../source/other_math/recovered_git/extended/friedland-combined-arm-circuits-20261130/FULL_MANIFEST.json)。任意パラメータの紙上証明と有限 GF(10007) 検算を保持するが、補間・dual coordinates・実 tangent の全接続の fresh kernel acceptance はない。旧 deficit-one の期待階数 \(R\) 部分は C 節の通り既存上流に包含されるので、主原稿はそれより下の帯に焦点を合わせる。

**今回の形式検証追加：** `CombinedArmCircuits` 4宣言と `DeficitTwoVandermonde` 4宣言は [同検証パッケージ](../lean_extended/README.md) で成功した。前者の arm correction は二つの明示的可解性条件を保持し、後者の dual-vanishing は評価写像の単射性を仮定する。その単射性を具体的なVandermonde配置から作る部分は別の義務である。同一Vandermondeソースの別枝コピーは一度だけ検証・計数した。

### F15. Mixed pencils と singleton

\(a,b,r>0\)、\(h,m,n\ge0\)、\(2\le m\le\min(a,b,r)\)、\(n\le\min(a,b,r)\)、\(hm+n\le r\) とし、

\[
2(ab-r)\le m(a+b-2),\qquad (a-n)(b-n)\le r-n
\]

なら、\(a\times b\times(2h+1)\) に \(r\) 点の spanning tangent を作る数学的構成である。二次元 block は既存 pencil lemma、最後の singleton は marked rows/columns と残りの coordinate products を使い、非零多項式の積で共有因子を確保する。

例として、奇数 \(a\ge5\)、\(3\nmid a\)、奇数 \(b\ge a\)、\(6\mid a+b\) から

\[
h=((2a-3)b-3a+2)/6,\quad c=2h+1,\quad r=3h+2
\]

を取ると全軸が奇数の厳密な rank endpoint になり、三つの uniform two-plane screen は使えない。この特定の無限族は R3.H3 全体の証明ではない。

原稿入口：[FRIEDLAND_MIXED_PENCIL_BLOCKS.md](../source/other_math/recovered_git/extended/friedland-mixed-pencil-blocks-20261130/diagnostics/FRIEDLAND_MIXED_PENCIL_BLOCKS.md)、[MixedPencilBlocks.lean](../source/other_math/recovered_git/extended/friedland-mixed-pencil-blocks-20261130/diagnostics/MixedPencilBlocks.lean)。原稿にある三つの有限 \(h=3\) 例のうち \((3,14,22,25)\) は、既存 proof `...R1.H2.R1.H3.R1.H2.R1.H1.R1.H1` が既に main にある。三つ全てを新しい未提出例と数えない。mixed theorem 全体の統合形式化は未確認。

**今回の形式検証追加：** `singleton_sum` の任意サイズの行列分解と、明示的な整数条件から候補幅11/13/14だけを残す `h3_candidates` は、原 statement を保った [MixedPencilElementary](../lean_extended/README.md) として成功した。実R3を必要とする `variable_blocks` は、この独立した2宣言に含まれない。

### F16. Marked residue の有限 seed lift と手法の限界

後継原稿は、全 \(2\le k\le6\) について、\(k\le m\le\min(a,b)\)、\(r\ge m\)、\(k(ab-r)\le m(a+b-2)\) の local theorem を、有限 GF(101) seeds と一般 routing から得るとしている。任意 \(k\ge3\) については、\(k\le m_0\le2k-1\)、\(a,b\in[m_0,m_0+k-1]\)、\(a+b-2m_0<k\) の有限 seeds への還元である。全 \(k\) の seeds が証明されたわけではない。

原稿入口：[FRIEDLAND_RESIDUE_SEED_LIFT.md](../source/other_math/recovered_git/extended/friedland-residue-seed-lift-20261130/diagnostics/FRIEDLAND_RESIDUE_SEED_LIFT.md)、[全 source manifest](../source/other_math/recovered_git/extended/friedland-residue-seed-lift-20261130/FULL_MANIFEST.json)。重要な証明義務は balanced-cycle max-flow、arm routing、内側と外側の ceiling 差 1 の補正、有限 seed の literal 検証である。この担当は主張・依存関係と source を回収したが、その一般 flow 議論全体と全 finite matrices を改めて独立検証したとはしない。F02 の全 \(k\)・残余 0/1 版とは強さの軸が異なるため、両者を一つにまとめる場合も量化を明示する。

同じ回収枝には [FRIEDLAND_MARKED_BLOCK_OBSTRUCTION.md](../source/other_math/recovered_git/extended/friedland-residue-seed-lift-20261130/diagnostics/FRIEDLAND_MARKED_BLOCK_OBSTRUCTION.md) がある。\(a\ge4\) に対して

\[
b=a^2-a,\quad c=(a-2)(a^2-2),\quad r=a^2(a-2)
\]

は完全な dimension-count 等式を満たすが、一軸を disjoint marked-label groups に分け、各 block の mark 数を残る二軸の最小値以下に制限する手法では三つのどの軸を選んでも届かない。等式が各 block の比を \(m_j/k_j=r/n\) に強制するためで、最後の singleton ケースも residual matrix quotient の次元が供給数を超える。これは手法の厳密な限界を表す原稿候補であり、Friedland 自体への反例ではない。

### F17. 有限 strip と multi-relation の正確な算術還元

\(s=a+b-2\)、\(d=ab-r>0\)、\(g=\gcd(s,d)\)、\(n_0=d/g,m_0=s/g\) とする。\(r=qn_0+t\) に分ければ、\(q\) 個の \((n_0,m_0)\) と一つの \((t,\lfloor ts/d\rfloor)\) は総幅 \(\lfloor rs/d\rfloor\) を達成する。この算術は余りの gap をなくすが、各 block の局所全射性は別の仮定である。**次元不等式だけで local rank が成立すると仮定しない。**

原稿入口：[FRIEDLAND_MULTI_RELATION_PARTITION.md](../source/other_math/recovered_git/extended/friedland-multi-relation-partition-20261130/diagnostics/FRIEDLAND_MULTI_RELATION_PARTITION.md)、[元検算と template](../source/other_math/recovered_git/extended/friedland-multi-relation-partition-20261130/FULL_MANIFEST.json)。有限の十五例は実際の共有因子で検算した記録がある。\(7\times9\times c\) の古い \(9\le c\le25\) と独立の \(c=26\) 証明書、追加 anchors \(c=28,30,32,35,37,41,44,47\) を合わせると、その固定 \(a,b\) の strict interval について computer-assisted な主張が得られる。一般 \(a,b\) の証明ではない。

回収済みの [17 例 strip 原稿と literal factors](../source/other_math/recovered_git/extended/friedland-seven-nine-rectangular-strip-20261129/FULL_MANIFEST.json) では \(c=9\) が現在の上流 proof と重複する。\(c=26\) の別枝も後続の [七枚証明書回収](SEVEN_SLICE_CERTIFICATE_SUBMISSION.md) で、原稿・41個のfactor・exact audit codeまで揃った。全stripの統合監査・形式化は残る。元の有限検算ログを、この担当による再実行記録と読み替えない。

### F18. \(5\times5\times c\)、\(5\le c\le16\) の有限証明書群

8 anchors \(c=5,6,7,8,10,12,14,16\)、階数 \(10,11,12,13,14,15,16,17\) について、元 source は literal GF(3) right-inverse 証明書を与える。\(c=9,11,13,15\) は次の偶数幅から同階数の projection で得る。[原稿](../source/other_math/recovered_git/extended/friedland-five-five-all-rectangles-20261129/diagnostics/FIVE_FIVE_ALL_RECTANGLES.md)、[有限検算コード](../source/other_math/recovered_git/extended/friedland-five-five-all-rectangles-20261129/diagnostics/certify_five_five_rectangles.py)、[回収 manifest](../source/other_math/recovered_git/extended/friedland-five-five-all-rectangles-20261129/FULL_MANIFEST.json)。

これは固定 strip の computer-assisted な構成であり、全 first dimensions の一般化ではない。既知の cube、five-slice consecutive-side theorem、top rank bands に含まれる箇所は再発見と数えない。残る有限ケースの現在の exact target 対応と kernel 証明を行ってから正式 proof の単位を決める。8 anchor の新しい Lean kernel acceptance は今回主張しない。

### F19. 任意の第一軸に対する条件付き square tail

\[
R(a,m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil
\]

と置く。\(a\ge3\)、\(m\ge a\)、\(a(a-2)^2<2m+(a-2)\) の下で、**実際の** `SixSliceTensor.Spans a m m (R a m)` と `SixSliceTensor.Border a m 2 (R a m) a` が与えられれば、既存の `Cross a 2 a` と `grow` を用いて

\[
\forall t\ge0,\qquad
\operatorname{Spans}(a,m+2t,m+2t,R(a,m+2t))
\]

を得る条件付き構成である。算術部分は \(R(a,m+2t)=R(a,m)+at\)。隣り合う幅 \(m,m+1\) にこの seed と border の組があれば両偶奇を覆い、全幅 \(n\ge m\) へ進む。`stableStart(a)=a(a-2)^2` が明示的な十分閾値になる。

全第一軸を量化する seed 仮説は \(a\ge4\) から始める。\(a=3\) の奇数幅の defective formats を、存在しない seed の暗黙仮定で閉じない。さらに、第一軸の値は無限個あるので、**固定した有限個の seed だけへの Friedland 全体の還元ではない**。F01の「各第一軸に一つの square format」から、この閾値での隣接する二組の seed/border が自動的に得られるわけでもない。閾値未満の幅と非正方形の場合は別に残る。

固定 commit は `1e9dbc0d6fb857743f24213628f5bc5c3a95b691`。[原稿](../source/other_math/recovered_git/final_queue/generic-square-tail/diagnostics/GENERIC_SQUARE_TAIL_STATUS.md)、[GenericSquareTail.lean](../source/other_math/recovered_git/final_queue/generic-square-tail/diagnostics/GenericSquareTail.lean)、[算術候補](../source/other_math/recovered_git/final_queue/generic-square-tail/diagnostics/SevenCriticalCeilingGeneral.lean)、[manifest](../source/other_math/recovered_git/final_queue/generic-square-tail/MANIFEST.json)。`generic_square_tail_of_seed`、`generic_square_tail_of_adjacent_seeds` に加え、`bounded_square_tail_of_adjacent_seeds` と `generic_rank_square_tail_of_adjacent_seeds` は元の有限整数 witness / `IsGenericRank` への接続候補である。

これらは元の private 定義と同じ compilation unit に連結する Lean 候補で、**新しい結合全体の kernel acceptance は確認されていない**。先行する cross や ceiling 部分の検証を、新しい全 bridge の合格へ読み替えない。原稿の旧7×9未完了・正式還元未検証という状況説明は、その後の実上流proofおよびA1の新検証で更新されるが、F19自体の未検証状態は残る。

### F20. Literal modular tangent certificate から元 target への一般 bridge

整数因子 \(x_t\in\mathbb Z^a,y_t\in\mathbb Z^b,z_t\in\mathbb Z^c\)、\(t\in\operatorname{Fin}r\) から、行を `Fin a × Fin b × Fin c`、列を `Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))` とする literal tangent Jacobian \(J\) を作る。三種類の列の成分は、それぞれ \(\delta_{ii'}y_{tj}z_{tk}\)、\(\delta_{jj'}x_{ti}z_{tk}\)、\(\delta_{kk'}x_{ti}y_{tj}\) である。

素数 \(p\) と整数行列 \(B\) に対し \((J\bmod p)(B\bmod p)=I\) が成り立てば、複素数上の全射性を経由して、**各座標が `Fin (2abc+1)` に入る元の有界 witness**を得る、という一般的な certificate bridge の候補である。modular map の全射性そのものを仮定する版では、有限体上の右逆を選んで整数へ持ち上げるので、巨大な右逆行列を明示入力しなくてもよい。いずれも literal factors と modular 全射性は明示的な仮定であり、任意の \(a,b,c,r\) に証明書が存在するという主張ではない。

有界 witness 版は任意の自然数次元に対する含意である。`IsGenericRank [a,b,c] r` を結論する版には、さらに **\(3\le a\le b\le c\)** と **\(r=\lceil abc/(a+b+c-2)\rceil\)** が必要である。元の ceiling と順序を落とさない。

固定 commit は `78a5f71e9f18266aa0066a083e34a56fe57c4b9b`。[原稿](../source/other_math/recovered_git/final_queue/uniform-modp-to-rank/diagnostics/UNIFORM_TANGENT_CERTIFICATE_STATUS.md)、[UniformTangentCertificate.lean](../source/other_math/recovered_git/final_queue/uniform-modp-to-rank/diagnostics/UniformTangentCertificate.lean)、[下位のmod-p→complex補題](../source/other_math/recovered_git/final_queue/uniform-modp-to-rank/diagnostics/IntegerMatrixModpToComplex.lean)、[manifest](../source/other_math/recovered_git/final_queue/uniform-modp-to-rank/MANIFEST.json)。候補は `bounded_of_modular_right_inverse`、`generic_rank_of_modular_right_inverse`、`bounded_of_modular_surjectivity`、`generic_rank_of_modular_surjectivity` の四つである。

下位の一般行列 theorem の過去成功記録と、新しい四つの bridge の受理は別である。原稿は後者の完了CIを未確認と明示し、今回もこの四宣言をビルドしていない。一般bridgeとして保存する価値はあるが、完成した無条件 proof として現targetへ投稿しない。

### F21. 一軸を零延長する長方形増大の厳密な障害

既存の25点の \(7\times9\times9\) witness の第三因子を、新しい座標が0となるよう \(\mathbb C^{10}\) へ延長し、二つの新しいrank-one点を加える構成を考える。新しい第三軸スライス \(\mathbb C^{7\times9}\) へ射影すると、旧点は第三座標変分から各1方向しか寄与しない。新点一つの寄与は、第一・第二・第三因子の変分から高々 \(7+9+1=17\) 方向である。従って像の次元は

\[
25+2(7+9+1)=59<63,
\]

となり全射ではない。一般的な必要条件は

\[
ab\le \mathrm{old}+\mathrm{extra}(a+b+1).
\]

この場合、追加点は少なくとも3必要だが、期待階数の差は \(27-25=2\) である。**これは零延長してから追加する特定の構成への障害であり、\(7\times9\times10\) の期待階数27への反例ではない。** 旧点の新座標を非零にする、旧因子を組み替えるなど、仮定を変える構成はこの議論で排除しない。

固定 commit は `0c78b1496bcc116c65286d1b2b2a0d1053076027`。[原稿](../source/other_math/recovered_git/final_queue/oneaxis-rectangular-obstruction/diagnostics/ONE_AXIS_RECTANGULAR_OBSTRUCTION.md)、[OneAxisRectangularObstruction.lean](../source/other_math/recovered_git/final_queue/oneaxis-rectangular-obstruction/diagnostics/OneAxisRectangularObstruction.lean)、[manifest](../source/other_math/recovered_git/final_queue/oneaxis-rectangular-obstruction/MANIFEST.json)。Lean候補は抽象的な行列次元制約と具体的算術を記述するだけで、literal Jacobian から射影写像への全接続は形式化していない。今回のkernel受理はない。F16のmarked-block障害と共に、研究手法の限界を整理する原稿単位に含める。

### F22. Deficit-one full band の別 perturbation 構成と包含判定

\(3\le p\le q\)、\(a=p+1,b=q+1,R=pq,s=p+q\) とする。原稿は

\[
1\le c\le R-\left\lceil\frac{R}{s+1}\right\rceil
\quad\Longrightarrow\quad\operatorname{Spans}(a,b,c,R)
\]

を、normal equations の一次 perturbation、pole での特殊化によるminorの非零性、共有因子への有限個の非空Zariski-open条件の交叉から構成する。期待階数を \(R\) と結論する部分では、さらに元のadmissible条件とceilingが \(R\) であることが必要である。

**この全ての `Spans` 範囲も現在のR3に包含される。** `CriticalPlateau.Full.ceil_le_iff_offset` が上の上端をceiling ≤ \(R\) へ変換し、`Full.capacity_iff` が必要な容量条件へ変換する。`LastSlicePositive.second_full` は \(3\le a,4\le b,a\le b,c\le R\) とその容量条件から同じ複素 tangent-spanning 式を与える。この最後の theorem は \(b\le c\) を仮定しないので、小さい \(c\) も包含に含まれる。\(p=q\) では二つの構成のnormal数が異なるが、\(\lceil p^2/(2p)\rceil=\lceil p^2/(2p+1)\rceil=\lceil p/2\rceil\) により整数の上端は一致する。generic-rank部分は `CriticalPlateau.Proved.generic_rank_at_ceiling` にも包含される。

固定 commit は `70f14c66658c1c6d14d7c5e5bacb99fc5d9459ab`。[full-band原稿](../source/other_math/recovered_git/final_queue/deficit-one-full-band/diagnostics/FRIEDLAND_DEFICIT_ONE_FULL_BAND.md)、[DeficitOnePerturbation.lean](../source/other_math/recovered_git/final_queue/deficit-one-full-band/diagnostics/DeficitOnePerturbation.lean)、[manifest](../source/other_math/recovered_git/final_queue/deficit-one-full-band/MANIFEST.json)。保存価値は別の構成方法と微分計算にあり、新しい未解決rank帯の閉鎖としては数えない。Lean候補は五つのscalar algebra補題だけで、normal systemの存在・全 `Spans` ・generic bridgeを証明しておらず、今回未ビルドである。

原稿末尾の「20/20のnormal/derivative検算、\((p,q)=(3,20)\) を含む」という過去実行の主張に対応するコード・生ログは、回収したhead内では特定できなかった。同梱の `verify_deficit_one_circuit.py` は旧star構成の12組と1,998算術例・5 tangent例であり、その20/20検算とは異なる。したがって20/20を再現済み証拠や新しいkernel成功として数えない。原稿の数学的レビューと、この追加資料の取得は別の作業として残す。

### F01への包含：d=5 の具体的な増分族

固定 commit `22ce7f793a228517cabe1653db5762737f782d98` の [原稿](../source/other_math/recovered_git/final_queue/parametric-grid-d5/diagnostics/PARAMETRIC_GRID_GROWTH_D5.md) と [整数・有限体検算コード](../source/other_math/recovered_git/final_queue/parametric-grid-d5/diagnostics/certify_parametric_grid_growth_d5.py) は、\(t\ge0\) に対する

\[
a_t=7+5t,\qquad g_t=17+12t,\qquad m_t=85+60t,\qquad r_t=g_t^2
\]

の構成を保存する。有限のlocal baseと増分を、中心を共有して直和する方式である。これはF01奇数版に **\(d=5\)** を代入した族そのもので、新しい独立族として二重計数しない。7×85の実 `Spans` の履歴成功と有限増分gadgetは再利用できるが、この全族の帰納的Lean接続が今回受理されたわけではない。[回収manifest](../source/other_math/recovered_git/final_queue/parametric-grid-d5/MANIFEST.json)。

## C. 現在の上流への包含を具体的に確認したもの

比較した実 source は [現在の R3](../source/other_math/upstream/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.lean) である。

| 旧研究結果 | 現在の上流での包含・依存 | 提出の扱い |
|---|---|---|
| Near-critical \((B-c)(a+b-1)<B\) 帯 | `CriticalPlateau.rank_eq_iff`, `offset_mul_iff`, `projected_witness`, `generic_rank` が同じ算術と projection を既に実装。 | 新しい未提出 theorem として重複投稿しない。 |
| Deficit-one の期待階数 \(B=(a-1)(b-1)\) の結論とfull-bandの全 `Spans` 範囲 | `CriticalPlateau.Proved.generic_rank_at_ceiling` がrank結論を覆う。F22の正の全幅範囲も `CriticalPlateau.Full` の算術と `LastSlicePositive.second_full` に包含される。 | 別のnormal perturbation構成自体に解説価値はあるが、未解決ケースの新しい閉鎖ではない。 |
| rank plateau endpoint の算術と第三軸 projection | `CriticalHigher.count_interval`, `endpoint_count`, `project_generic_upper`, `generic_rank_project`, `generic_rank_endpoint_iff` が現在存在。 | 新しい結果としては出さず、公開補題を再利用。全三軸同時 projection の補助一般化は別に定義を照合する。 |
| 全 \(4\times m\times m\)、\(m\ge4\) | `tangent_of_pencil_screen` を長さ4の軸に適用。\(h=2\)、marks=\(m-1\)、\(r=2m-1\) とすると slot budget と local budget が成立。 | 元の4有限証明書は保存するが、新しい数学的解決として数えない。 |
| 全 \(3\times m\times m\)、偶数 \(m\ge4\) | 同 screen を最後の軸に適用。\(h=m/2\)、marks=3、\(r=3m/2\)。local budget \(3m\le3(m+1)\) と slot equality が成立。R3 に `even_square_count` も存在。 | 同上。catalog 自体も first dimension ≤4 を既知と明記する。 |
| \(7\times8\times8\)、\(7\times9\times9\) | 対応する main の proof と直接 `OMA.solution` が存在。 | 古い分割・最適化・CI 枝は別の未提出解決と数えない。 |

上流に theorem が存在することと、本人のどの歴史的 commit が採用されたかは別である。この表は数学的包含の判定で、本人への採用 credit を推測しない。

## D. Tensor 以外の整理

- **Erdős1140:** 本人の還元 PR #20540 は merged。後続 finite-range と prime-values proofs も main にある。全問題の解決と広げず、再提出はしない。
- **Dirichlet shortening:** exact target は `Constant7a.two_le_irrationalityExponent`。fork `e26f8e8` は GuillaumeBAUD-coder の49行短縮、現 main は別の20行 proof。[比較記録](../source/other_math/dirichlet_comparison.json)。新しい本人の未提出証明ではない。
- **Portfolio:** Erdős556/151/366/723/1160 の項目は研究計画。Erdős151 の \(n\le7\) 全グラフ検算は既知小範囲に含まれ、独立の open-problem 解決ではない。
- **OEIS A153330:** \(n\ge28\Rightarrow n=5x+8y\) と「非表現可能な絶対値は28未満」の二つの補助定理を [lean_portfolio](../lean_portfolio/README.md) で新たに kernel 検証した。25個の符号付き値を無限の Collatz indices で回避する命題は未解決。14絶対値の完全列挙や Collatz 性質までこの二定理が形式化したとはしない。元原稿の signed/absolute exclusions の違いも保持する。

## E. 原稿と形式化の切り分け

上の追加構成の多くは、数学的な証明原稿、有限整数検算、一般形の Lean 候補が混在していた。今回の回収はそれらを固定 commit・hash に結び付け、同じ結果の重複と既存上流への包含を整理した。F01/F02 は証明接続を読み直した完成原稿入口を用意したが、F13〜F22 の全一般証明・全有限証明書を同じ深さで再検証済みとはしていない。F22とd=5族の包含、F19/F20の明示的仮説、F21の限定された構成への障害を区別する。

正式な `OMA.solution` / reduction に進むには、正確な現 target、全依存関係、元の tangent と候補 matrix の一致、必要な有限証明書、standard-axiom audit を一つの提出単位で揃える。完成済みの小補題と `.lean.in` を同じ「合格ファイル数」に足さない。現在、一ファイルの正式還元として実祖先を含む完全local検証まで成功したのは A1 であり、他の具体的成果も上の原稿・コード入口から失わず継続できる。

## F. 後続の七枚証明書回収による更新

[七枚finite/growth・8×33・7×9×26の主原稿](SEVEN_SLICE_CERTIFICATE_SUBMISSION.md) に、25 headのsourceと23生ログを用いた12入力表を追加した。7×9×26の別枝はもはやsource回収待ちではなく、literal factors・exact audit codeを含む。15〜83の無条件最適growth、8×33の実private Spans、七枚の有限bounded witnessesを分けて提出単位へまとめた。全stripの統合kernel checkと四つの七枚有限kernel義務は残る。
