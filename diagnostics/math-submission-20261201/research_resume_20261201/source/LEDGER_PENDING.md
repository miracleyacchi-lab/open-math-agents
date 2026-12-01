# 共通台帳への未反映追記（2026-11-30）

対象は従来の H2 `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` のみ。開始時台帳 blob 8202a621b15fca60edf6bf58eb394f8f7530bc85、親研究 7785b505e07ae064c33a03d7256d3a69cb2311aa。新研究ブランチ `research/erdos1052-multiplier-variation-20261130`、`diagnostics/erdos1052-multiplier-variation-20261130/README.md` の公開読み戻し blob 21198948e99502613266985fd3d2cee221234243 を確認。共有台帳読み出しは HTTP 429、既存の台帳を上書きしていない。次回は最新版を取得して重複を調べ、既存記録を保持して以下を追記する。番号 M22–M24/C12 は暫定であり、競合時に調整。

## M22（紙上定理）

正指数 ExactData(a,e,P) の完全普通素数森で M(p)=2^h(p)5^t(p)、L=葉数、B=分岐数、r=根数、K=内部 M!=2 の個数。J=一子頂点とその一子の子の間で M が異なる辺数。J<=2K、B+r<=L。変化重要頂点（葉、分岐、非一子の子を持つ一子頂点、変更辺の親）は C<=2(L+B)+J<=4L-2r+J。一定倍率 M の上向き経路 q_(j+1)=M q_j-1, q_0=b は mod b のアフィン置換の0軌道が高々b回で復帰し、そこで合成数となる。開始点bが一子なら M<=b+1。重要頂点が(H,U]になければ全cutoff頂点は Cstar(H)=H(H+1)^H 以下。K29/K30 の既約根積gapと既存葉数付きtailより、L<=L0,J<=J0,L0>=1、H_0=2、H_(i+1)=(16L0+9) Cstar(H_i)^(2L0)、N=4L0+J0+1 なら max(a,e)<ceil(log2 H_N)。両源非空ならN=4L0+J0-3でよい。倍率値の上限不要だがL,J有界の追加仮定あり。L有界クラスで J有界 iff K有界。

## M23（紙上定理）

全L,J上限なしに、完全prefixの一子根の一定M延長を有限列挙し、増補prefix F<2 の二源離散目標への最小正gap δを計算可能。2^m>H, [4(m+1)^2+10]/2^m<δ なら max(a,e)>=m によって(H,2^m]に変化重要頂点が必要。従って非有界列の素数所属対角極限に無限個の変化重要頂点、極限葉数が有限なら無限個の倍率変化が必要。停止の一般証明なし。

## M24（紙上定理）

各解ごとに任意の正奇数 h1≡1, h3≡3 mod4 を選ぶ。D=混合倍率(t>0)、または奇数hが選んだ代表と異なる一子頂点数。偶数hには制約なし。good一子区間はmod3で偶数hの上向き辺高々1回、奇数hのmod5状態遷移 1→1,1→2,2→3,3→3 のみに制限され倍率変化高々5。最大一子鎖数<=L+B、good区間<=L+B+D、bad接触辺<=2D より J<=10L+7D。L,D有界なら代表値の大きさと変動に依存しない指数上界。非有界解列でLが有界なら最適代表を選んでもD→∞。Dの有界性自体は未証明。

## C12（実行済み）／P（Lean未検証）

2,490 affine period比較、10万以下の普通素数9,590開始点、倍率2,4,8,16全経路（6,230辺出現、最大7辺、終点最大697212343）。実解a=18,e=4の11 prefix（H2範囲外）。条件付き68素数prefix+69枝：基底K=23,J=15、拡張K=23〜24,J=15〜16、71延長選択全保持、67枝に変化なし延長なし、2枝に1辺候補、m=40〜43、追加閉鎖0。独立検算 `INDEPENDENT_VARIATION_CERTIFICATES_ACCEPTED 9590 69 11`、生成2回byte-identical。`multiplier_variation_20261130.zip` の全ファイルはSHA256SUMSで検証。実行：python variation.py conditional_inputs.json > result.json; python independent.py result.json conditional_inputs.json。Lean候補8算術宣言はsorry/追加公理なしだがLean/lake/Mathlib環境がなく実行・公理監査なし。既存検証数への加算なし。証明本文はZIPのREADME、GitHubのREADMEは同内容の公開要約。個別ファイルのGitHub公開は未確認。原H2、L有界、L有界⇒J/D有界、一般L5>=3は未解決。担当変更、公式提出、lease/beat/noteなし。
