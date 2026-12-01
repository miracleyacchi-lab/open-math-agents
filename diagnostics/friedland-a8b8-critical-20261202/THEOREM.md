# Friedland の 8×8×c 全臨界帯：24有限証明書からの数学的証明

**作成：2026-12-02（日本時間）。状態：数学的な計算機補助証明（厳密な有限体演算＋一般射影補題）。Leanカーネル／Left to Solve公式CIでは未受理。元のFriedland予想全体の証明ではない。**

## 定理

複素数体上の3階テンソルについて、任意の自然数 \(c\) が \(8\le c\le49\) を満たすとき、

\[
\operatorname{grank}_{\mathbb C}(8,8,c)=
\left\lceil\frac{64c}{c+14}\right\rceil.
\]

ここで `grank` は一般的な（Zariski 開稠密集合上の）テンソルランクである。等号 \(c=49\) は既知の Friedland 臨界境界定理であり、今回の新しい有限体証明書が扱うのは \(8\le c\le48\) である。

## 1. 有限体行列の厳密な定義

任意の体 \(K\)、\(r\) 個の3因子組 \((x_t,y_t,z_t)\in K^8\times K^8\times K^c\) に対して、接線写像

\[
L_{x,y,z}((u_t,v_t,w_t)_{t<r})=
\sum_{t<r}\bigl(u_t\otimes y_t\otimes z_t+x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t\bigr)
\]

の行列 \(A\) を定める。行は \((i,j,k)\)、列は点 \(t\) ごとの \((\mathrm du_{t,i'},\mathrm dv_{t,j'},\mathrm dw_{t,k'})\) であり、成分は厳密に

\[
A_{(i,j,k),(t,\mathrm du_{i'})}=\delta_{ii'}y_{t,j}z_{t,k},\qquad
A_{(i,j,k),(t,\mathrm dv_{j'})}=\delta_{jj'}x_{t,i}z_{t,k},\qquad
A_{(i,j,k),(t,\mathrm dw_{k'})}=\delta_{kk'}x_{t,i}y_{t,j}.
\]

期待ランク1項数は \(r(c)=\lceil64c/(c+14)\rceil\)、行は \(64c\)、列は \(r(c)(16+c)\) 個である。

有限体 \(\mathbf F_p\) 上で \(\operatorname{rank} A=64c\) なら、整数係数への任意の持ち上げで非零の \(64c\times64c\) 小行列式があり、その整数行列式は \(p\) を法として非零である。したがって複素数体上でも非零で、\(L_{x,y,z}\) は全射。次数算定から \(\operatorname{grank}_{\mathbb C}(8,8,c)\ge r(c)\) であり、全射微分から \(\operatorname{grank}_{\mathbb C}(8,8,c)\le r(c)\)。よって等号が成立する。

さらに具体的な係数はすべて \(0,1,2\) または \(0,1,2,3,4\) で、Left to Solve の有界整数座標の上限 \(2\cdot8\cdot8\cdot c\) 以下にも収まる。ただしその場の既存Lean分割は**正方形だけ**を扱う。ここで証明する長方形の結論は元予想の別の残余分割に戻して利用する必要がある。

## 2. 24代表幅の有限証明書

\(8\le c\le48\) において同じ期待項数 \(r(c)\) を持つ連続整数幅を極大な区間に分ける。各区間の右端 \(C\) と \(r(C)\) は下表の通り。各代表幅では実際に列挙した \(r(C)\) 個の係数組を保存し、\(\operatorname{rank}_{\mathbf F_p} A=64C\) を検算した。

| 対象幅 | 右端 C | 項数 r | 証明書の標数 |
|---|---:|---:|---:|
| 8 | 8 | 24 | 3 |
| 9 | 9 | 26 | 3 |
| 10 | 10 | 27 | 3 |
| 11 | 11 | 29 | 3 |
| 12 | 12 | 30 | 3 |
| 13 | 13 | 31 | 3 |
| 14 | 14 | 32 | 3 |
| 15 | 15 | 34 | 3 |
| 16 | 16 | 35 | 3 |
| 17–18 | 18 | 36 | 3 |
| 19 | 19 | 37 | 3 |
| 20 | 20 | 38 | 3 |
| 21 | 21 | 39 | 3 |
| 22–23 | 23 | 40 | 3 |
| 24 | 24 | 41 | 3 |
| 25–26 | 26 | 42 | 3 |
| 27–28 | 28 | 43 | 3 |
| 29–30 | 30 | 44 | 3 |
| 31–33 | 33 | 45 | 3 |
| 34–35 | 35 | 46 | 3 |
| 36–38 | 38 | 47 | 3 |
| 39–42 | 42 | 48 | 5 |
| 43–45 | 45 | 49 | 3 |
| 46–48 | 48 | 50 | 3 |

標数3の23証明書は、基数3の整数による係数エンコードで保存。幅42のみ、係数を基数5の桁配列で保存する。幅42の行列は \(2688\times2784\)、階数2688。2個のC++実装（係数行列の行・列順序と消去順序を変えたもの）で再照合した。

## 3. 射影による各区間内部の証明

有限体 \(K\) 上で \(A_C\) が全行階数で、\(8\le c\le C\) かつ \(r(c)=r(C)=r\) と仮定する。全ての \(z_t\in K^C\) を最初の \(c\) 成分に射影し、\(x_t,y_t\) を保存して \(A_c\) を作る。

任意の \(T\in K^8\otimes K^8\otimes K^c\) を第3軸の残りの座標に0を入れて \(\widetilde T\in K^8\otimes K^8\otimes K^C\) へ延長する。\(A_C\) が全域なら、\(\widetilde T\) に対応する変分 \(u_t,v_t,w_t\) が存在する。上記の接線写像の式を第3軸で最初の \(c\) 成分に制限すると、同じ \(r\) 個の点（第3因子だけ射影）と \(u_t,v_t,w_t|_{K^c}\) が \(T\) を生成する。よって \(A_c\) も全射である。

この議論は有限体、\(\mathbb Q\)、\(\mathbb C\) で成り立ち、非零小行列式の値を推測するのではなく**接線写像自体の可換性**から得る。保存した24右端で全行階数を確認したので、\(c=8,\ldots,48\) を一つも漏らさず覆う。

## 4. 境界 c=49

\(49=(8-1)(8-1)\)。Friedland の臨界境界定理（形式化では `Arxiv.«0805.3777».isGenericRank_of_eq_critical`）によると、ランクは \((8-1)(8-1)+1=50\)。同時に \(\lceil64\cdot49/(49+14)\rceil=50\)。したがって c=49 を結合できる。

## 5. 再現・検証の範囲

- [24件の全係数](friedland_a8b8_critical_band_24_anchors.json)：SHA-256 `18b3c3a16b65799b1b6bb3e23a68d8a8e3c396f0cc7ae2ce3943566d9c51a5b8`。
- `python friedland_a8b8_verify_24_anchors.py`：標準ライブラリGF(3) bitset逆方向消去＋C++ GF(5)行消去（`g++ -O3`）。24件すべて全階数。GF(3)の発見時のMSBピボットとは異なるLSBピボットを使い、行順も変更。
- `friedland_a8b8_42_gf5_independent.cpp` は因子配列を外部入力して、探索時の「右側列から行を基底登録する」方法とは逆の「左側列から前進消去する」方式。両方で2688/2688。
- `friedland_a8b8_24_anchors_final.log`：全24件の再計算ログ。
- 生成した因子には不確定の乱数パラメータは残らず、全値をJSONへ固定。浮動小数点ランク判定は不使用。
- **未実施**：これら24件の大きな証明書を、正式なLeanカーネルに統合し、元の分割・祖先の定義と型が一致することの形式検査。GitHub公式PR承認も未確認。

## 6. 以前の研究との関係

- 既存の7×9×c 全39内部幅証明書を再計算して成功。今回の8×8×cは別の固定二軸系列であり同じ成果を二重計上しない。
- 既存の8×m×m（m≥8）の有限証明書および 8×33/34 の成長基底・境界・Cross の再照合にも成功。それらは別の「正方形方向の全幅」結果である。
- 第一軸4の全幅の明示的な0/1基底帰納法と、第一軸3の偶数幅の既知定理を確認。前者は文献既知の低次元範囲の整数証人に相当する。
- 元予想の**任意の a,b,c** は依然として未解決。今後は、固定二軸帯を幅一般へ帰納する補題を構成し、既存の `SixSliceTensor.Border` / `Grid.LocalSpan` および長方形の射影補題をLean化する。

原典：S. Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777, Conj. 5.1; Google DeepMind FormalConjectures `TensorRank.lean`; Left to Solve [元問題](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical); [Friedland共通研究台帳](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-shared-ledger/diagnostics/FRIEDLAND_SHARED_LEDGER.md)。