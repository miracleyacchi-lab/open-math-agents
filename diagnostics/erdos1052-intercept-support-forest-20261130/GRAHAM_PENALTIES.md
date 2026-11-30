# Graham の削減ペナルティ：局所公式と単一解の大域予算

2026-11-30。前提は commit 2e097d2 の ExactData と同じ。
この文書は絶対上界 \(a\le A\) や \(L_5\ge3\) を主張しない。
局所有理式の一般不等式は GrahamPenalties.lean で検証した。
森全体への掛け合わせと以下の適用は紙上証明であり、数値定数は
penalty_check.py の厳密有理数計算で確認した。

## 1. 定義と恒等式

通常素数は 2,5 以外の素数。完全な支持森の内部頂点 \(p\) について
\[
Q_p=\prod_{q\in\operatorname{Ch}(p)}q,\quad
R_p=\prod_{q\in\operatorname{Ch}(p)}(q-1),\quad
M_p=2^{h_p}5^{t_p},\quad p+1=M_pQ_p
\]
と置く。内部頂点は子を少なくとも一つ持ち、\(M_p\ge2\)。
小文字 \(R(a,e)\) と子の積 \(R_p\) は別の量である。
\[
\rho_p=\frac{M_pR_p}{M_pQ_p-2},\qquad
\delta_p=1-\rho_p
 =\frac{M_p(Q_p-R_p)-2}{M_pQ_p-2}. \tag{1}
\]
各 \(\rho_p\) は正で 1 以下。根集合を \(G\)、葉集合を
\(\mathcal L\)、\(\kappa(\ell)=(\ell+1)/(\ell-1)\) とすると
\[
F(P)=\prod_{\ell\in\mathcal L}\kappa(\ell)
      \prod_{g\in G}(1-1/g)
      \prod_{p\notin\mathcal L}\rho_p
=R(a,e)=\frac{2^{a+1}}{2^a+1}\frac{5^e}{5^e+1}. \tag{2}
\]
この恒等式の森全体での証明は前コミットの global_graham.md §2。
子と親の通常素数が、それぞれ一度だけ相殺されることを使う。

## 2. リセットと5進内部頂点の下界

子が一つ \(q\) のときは正確に
\[
\delta_p=\frac{M_p-2}{M_pq-2}. \tag{3}
\]
右辺は \(M_p\ge2\) に対して単調増加する。したがって
\[
\begin{array}{c|c|c}
\text{仮定}&\text{子の大きさによる下界}&\text{親の大きさによる下界}\\
\hline
h_p\ge2 & \delta_p\ge 1/(2q-1) & \delta_p\ge2/(p-1)\\
t_p\ge1 & \delta_p\ge 4/(5q-1) & \delta_p\ge8/(p-1)\\
h_p\ge2,\ t_p\ge1& \delta_p\ge9/(10q-1)&\delta_p\ge18/(p-1)
\end{array} \tag{4}
\]
実は、(4) の子による下界は、他にも子があってよい。
他の子の積を \(C\ge1\) とすれば
\[
R_p\le(q-1)C,\qquad Q_p=qC,\qquad
\rho_p\le\frac{M_pC(q-1)}{M_pCq-2}.
\]
よって倍率 \(M_pC\ge M_p\) に (3) を適用すればよい。
GrahamPenalties.internal_multiplier_penalty がこの一般形を示し、
internal_reset_penalty と internal_five_penalty が (4) の最初の
二つを直接形式化する。親による下界は (1) と \(Q_p-R_p\ge1\) から従う。

純2進、\(h_p=1\)、子が一つの場合は \(\delta_p=0\) である。
正の損失を全内部頂点へ一律に課してはならない。

## 3. 分岐は小さい子に対して一様な損失を生む

相異なる子 \(q,r\) を二つ選ぶ。他の子の積を \(C\)、\(K=M_pC\ge2\)
とすると
\[
\rho_p\le\frac{K(q-1)(r-1)}{Kqr-2}.
\]
したがって
\[
\boxed{\delta_p\ge\frac{q+r-2}{qr-1}
       >\frac1{\min(q,r)}.} \tag{5}
\]
最初の比較を通分した差の分子は
\((K-2)(q-1)(r-1)\ge0\)。
二つ目の比較は、たとえば
\[
q(q+r-2)-(qr-1)=(q-1)^2>0
\]
による。general_branch_penalty と branch_penalty_gt_reciprocal が
この代数部分を検証する。

通常素数の相異なる最小二つは 3,7 なので
\(Q_p-R_p\ge3+7-1=9\)。従って
\[
\delta_p\ge\frac{16}{p-1}. \tag{6}
\]
さらにリセットなら \(34/(p-1)\)、5進内部頂点なら \(88/(p-1)\)
が下界になる。親が大きいと (6) は小さくなるが、子 \(q\) が固定なら
(5) の損失は消えない。ここが小素数強制に有効な部分である。

同じ頂点が「分岐」と「5進」の両方を満たしても、
二つの下界を別々の \(\rho_p\) 因子として掛けてはいけない。
同じ一つの因子に対する複数の上界である。

## 4. 末端の葉は別扱い

葉は \(\ell+1=M_\ell=2^{h_\ell}5^{t_\ell}\)。
葉は (2) の内部積に含まれない。
形式的に \(Q=R=1\) を代入すると
\[
\rho_\ell=\frac{M_\ell}{M_\ell-2}=\kappa(\ell)>1,\qquad
1-\rho_\ell=-\frac2{M_\ell-2}<0. \tag{7}
\]
leaf_defect_negative はこの事実を形式化している。
従って \(t_\ell\ge1\) というだけで正の削減ペナルティを葉に課すことは
できない。5進予算を消費することと積を削減することは、葉では同義でない。

## 5. 全頂点をまとめる厳密な予算

葉の可能性を全て許した積の上界として、PR44 §5 の計算から
\[
\prod_{\ell\in\mathcal L}\kappa(\ell)
\le U_\kappa:=2\frac{4194304}{2902095}\frac{1000}{851}
=\frac{1677721600}{493936569}. \tag{8}
\]
最初の 2 は葉3の因子である。純2進葉は指数3,5,7を分離し、
指数9は素数でなく、指数11は \(2^{11}-1=23\cdot89\) で除く。
残る奇数指数13以上について \(\sum2^{1-r}=1/3072\) とする。
混合葉では \(h+t\) が奇数であり、全パラメータ和が \(7/36\)。
葉19の \(1/10\) を分離し、合成数49の \(1/25\) を除くと、
残りは \(49/900\)。これで (8) の有理定数が得られる。
この部分は既存 PR44 の再導出であり、新しい定数とは扱わない。

SmallBinaryLowerBound.lean によって、H2 の必要仮定から \(a\ge14\)。
\(e\ge41\) と合わせ
\[
F(P)\ge R_0:=R(14,41)
=\frac{149011611938476562500000000000000}
 {74510353442747145891189575196951}>1.999.
\]
対数損失を
\[
\mathcal D=\sum_{g\in G}-\log(1-1/g)
 +\sum_{p\notin\mathcal L}-\log\rho_p
\]
と置くと、(2) は正確に
\[
\mathcal D=\log\!\prod_{\ell\in\mathcal L}\kappa(\ell)-\log R(a,e),
\quad
\mathcal D\le\log(U_\kappa/R_0)<\frac{53}{100}. \tag{9}
\]
最後の比較は指数関数の正の Taylor 多項式
\(\sum_{j=0}^{9}(53/100)^j/j!>U_\kappa/R_0\) の有理数比較で認証する。

さらに、各損失 \(x\in[0,1)\) に対し \(-\log(1-x)\ge x\) なので
\[
\sum_{g\in G}\frac1g+\sum_{p\notin\mathcal L}\delta_p
\le\mathcal D<0.53. \tag{10}
\]
これは一つの解の全内部収支への制約である。

### 素数の大きさを指定した個数制約

\(B\ge3\) に対して次の量を定義する。

- \(r_B\)：値が \(B\) 以下の実際の根の個数。
- \(b_B\)：\(B\) 以下の子を持つ分岐頂点の個数。
- \(u_B\)：子が一つでその値が \(B\) 以下、\(t_p=0,h_p\ge2\) の頂点数。
- \(f_B\)：子が一つでその値が \(B\) 以下、\(t_p\ge1\) の頂点数。

内部頂点の三分類は互いに素である。根因子は内部因子とは別なので、
根が内部頂点でもそれぞれの因子を使ってよい。(4),(5) から
\[
\boxed{
R_0\le U_\kappa
(1-1/B)^{r_B+b_B}
\left(1-\frac1{2B-1}\right)^{u_B}
\left(1-\frac4{5B-1}\right)^{f_B}.
} \tag{11}
\]
これは対数や浮動小数点を使わず、完全な有理数比較で枝刈りできる。
他の個数を0にした単独の必要条件は次の通り。

| \(B\) | \(r_B+b_B\) の上界 | \(u_B\) の上界 | \(f_B\) の上界 |
|---:|---:|---:|---:|
| 7 | 3 | 6 | 4 |
| 10 | 5 | 9 | 6 |
| 100 | 52 | 105 | 65 |

これは大きさを制限した子や根に関する上界である。
大きい子だけを持つ頂点数、純倍率2の無分岐段数、または葉の5進負担には
直接の上界を与えない。したがって (11) を絶対的な高さ制限へ
読み替えることはできない。

## 6. 例：源の根3と葉7から親13を強制する

新しい forcing_check.py の全範囲認証から、H2 では \(7\in P\)。
さらに3が源の根である場合を考える。根3の因子は \(2/3\)。

7も根なら、(8) と二つの根因子だけで
\[
F(P)\le U_\kappa\frac23\frac67
=\frac{6710886400}{3457555983}<R_0
\]
となる。従って7は親を持つ。
その親が分岐なら (5) により同じ上界で矛盾する。
親が5進内部頂点なら (4) から
\[
F(P)\le U_\kappa\frac23\frac{15}{17}
=\frac{16777216000}{8396921673}
<1.998020<R_0,
\]
となる。従って親は純2進の無分岐頂点で
\(p=7\cdot2^h-1\)。

\(h=2,3,4\) はそれぞれ27,55,111で合成数。
\(h\ge5\) なら \(M_p\ge32\) なので
\[
F(P)\le U_\kappa\frac23\frac{32\cdot6}{32\cdot7-2}
=\frac{107374182400}{54826959159}<R_0.
\]
残る \(h=1\) が \(p=13\) を与える。従って
\[
\boxed{3\text{ が源の根なら、7の親は13。}} \tag{12}
\]
これは以前の「3が親を持たない場合」の強制結果を、今回の削減式で
説明し直したものである。新規の指数排除や全場合での13の強制とは
区別する。一般の全範囲強制と未排除ケースは forcing_proof.md を参照。

## 7. 出典と検証区分

- S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*,
  Fibonacci Quarterly 27 (1989), 317–322:
  https://www.fq.math.ca/Scanned/27-5/graham.pdf
- PR44 の根・葉恒等式と全葉上界:
  https://github.com/miracleyacchi-lab/open-math-agents/pull/44
- 前コミット 2e097d2 の global_graham.md:
  https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/global_graham.md
- 本成果の局所代数証明: GrahamPenalties.lean。
- 数値定数の完全有理数証明: penalty_check.py、penalty_certificates.json。

Lean の局所定理は子の積 \(Q,R,C\) を明示的な引数・仮定として持つ。
現在のファイルでは、これらを ExactData の森から取り出す有限集合積の
橋渡しや対数予算全体を形式化していない。この検証範囲を
「全 Graham 恒等式を Lean 化した」と拡大して表現しない。
