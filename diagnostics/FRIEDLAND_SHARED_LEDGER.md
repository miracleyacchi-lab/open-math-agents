# Friedland予想 — 共通研究台帳 / Shared research ledger

初版 2026-12-01 JST。対象：arXiv:0805.3777 Conjecture 5.1、Left to Solve の `Arxiv.0805.3777.isGenericRank_of_le_critical`。**元予想および現在の無限族は未解決。** 自動・手動研究の共通記録。公式提出とは別ブランチ。索引は [friedland-research/README.md](friedland-research/README.md)。

## 1. 正確な対象と進捗区分

- [元問題](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical)、[原論文](https://arxiv.org/abs/0805.3777)。
- 現在の親問題：[R1.H2.R2.H1.R1.H2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2)。7×8×8 を分離した後の残余正方形。
- [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) はその親を H1（全 7×m×m, m≥7、m=8 も含む）と H2（a≠7 の許容正方形）に還元。H2 は 3≤a≤m、m<(a−1)(m−1)、(3,2p+1,2p+1) 除外、a≠5,6,7 を保持。子の正式登録は未確認。
- [正確な提出 Lean ソース](https://github.com/miracleyacchi-lab/open-math-agents/blob/8d17c3c15051e77a943e28d1aa026e2736fbb73d/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean)。r=ceil(a m²/(a+2m−2)), D=2a m²+1。固定 x,y,z の各成分は Fin D（0…D−1）。任意の複素テンソル T に対し、複素変分 u,v,w で T_ijk=Σ_t(u_ti y_tj z_tk+x_ti v_tj z_tk+x_ti y_tj w_tk) を満たすこと。一般の数値ランクや別の述語との同一視をしない。

区分: K = Lean カーネル受理の記録あり（条件付きなら K-cond）、L = 公式チェッカーのローカル受理報告、U = 上流マージ確認、M = 紙上証明の記録（独立再検証は別記）、C = 厳密計算の記録、P = 候補／検証待ち、O = 未解決。各記録の範囲を越えて認定しない。今回の初版は既存証拠の読取りであり、新規 Lean 実行ではない。

## 2. 7-slice 正方形系列

### F-001 — 2子還元 (L; upstream O)
PR #169348 は 2026-12-01 時点で open, merged=false。提出 commit 8d17c3c15051e77a943e28d1aa026e2736fbb73d、blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc。PR本文の報告：tools/check.sh exit 0, accepted、95.759秒、peak RSS 6,379,592 KiB。公理 propext, Classical.choice, Quot.sound。初回は既存祖先で fault、再試行成功。提出ソース SHA256 54935d342c3e257c96a28c5c7d0f46ac8dc387c72902fbb94fe91e093ff792c5。これは含意 H1→H2→親の検証で、子の証明ではない。公式CI・リースは別確認。

### F-002 — 有限条件から無限族 (K-cond)
[SevenSquareFamilyClosure.lean](SevenSquareFamilyClosure.lean)、[既存研究記録](SEVEN_SQUARE_SPLIT_STATUS.md)、[CI 46203442290](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203442290)、head 52d95abda6bfebd6c6181cd7f990a7b13ed6d9b9。PRと研究記録によると seven_square_spans_of_seeds / seven_square_bounded_of_seeds は既存 private Spans/Border/Cross/grow に対し、7個の初期・5個の境界条件を仮定して全 m≥7 の結論を導く。条件名: s7,s8,s9,b9,s15,b15,s85,b85,s10,b10,s28,b28。公理は上記3個。12条件の消去は未完了。個別の有限ケースの証明と、この定理の正確な引数型との一致を区別する。

### F-003 — 正確な接続 (P)
[SevenSquareSeedLink.lean](SevenSquareSeedLink.lean)、[SevenSquareCrossStandalone.lean](SevenSquareCrossStandalone.lean)。11/29 記録上、SeedLink と BoundedToPrivateSpans は新規・カーネル確認待ち。既存 closure の CI を流用して受理扱いしない。原 private 定義との完全一致、全12条件の型、境界と有限格子上界を確認。

### F-004 — 有限ケース・境界 (U/C/P 混在)
- [上流 #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794)：7×9 親還元のマージ記録。11/29 記録では5葉と入れ子還元は fork 個別受理、上流提出は未確認。親還元マージ≠全葉証明。
- [CI 46203278306](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203278306)：7,8,11 の有限形式を検査した記録。無限族の全条件とは別。
- [CI 46203214963](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203214963)：7×85 grouped-system 構造定理の受理記録。[46203214970](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203214970)：literal factor-to-grouped matrix 一致は11/29時点 queued、現状未再確認。
- 63分割の7×9計算については旧研究記録を回収し、公式時間制限内の一体検証と分割検証を分けて記録すること。

## 3. 独立した一般化研究（報告ベース）

### F-005 — d=7,11 格子arm直和 (M/C, Lean P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_GRID_ARM_SUM_D7_D11_HANDOFF.md) (blob 030d8b9e4ea21dc50bfbcd37848b0ecf4c449db6)。報告の結論 t≥0: grank_C(9+7t,217+168t,217+168t)=(31+24t)^2 および grank_C(13+11t,781+660t,781+660t)=(71+60t)^2。GF(3) 正確な基底・増分右逆行列、実際の arm map と中心の整合を使う。再現: node diagnostics/certify_grid_d7_d11.mjs --emit-dir /tmp/grid-arm-cert（該当研究ブランチ上）。一般 gluing と証明のCIは同記録では未受理。

### F-006 — 任意奇数 d≥3 の格子構成 (M/C, Lean P)
[証明記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_UNIFORM_ODD_GRID_ARMS_PROOF.md) (blob 903041c9b891409b5763a54354e3908e60b0d61e)。H=(d²−1)/2、a=d+2+dt、g=d+(t+1)H、m=dg、t≥0。pair-pair/cross の非零行列式と同時特殊化、中心付き基底、直和。a+2dg−2=ad²。報告では d=3,5,…,17 の計算監査。検査コード verify_uniform_odd_grid_arms.mjs。独立した有限計算は全 d の Lean 証明ではない。

### F-007 — 偶数格子増分 (M/C, Lean P)
[証明記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_EVEN_GRID_CHECKPOINT.md)。d≥2, t≥1 として a=2+2dt, g=d+t(d²−1), m=dg。報告は標数≠2での明示逆写像・中心付き直和、a+2dg−2=ad²。GF(3),GF(5),GF(101) の有限監査と d=2…40 の再構成を記録。Lean未受理。奇数/偶数構成で各 a≥5 の少なくとも一つの臨界正方形を与えるという紙上の主張は、全 m の証明ではない。

## 4. 未解決課題・優先順位

1. 7-slice H1: 12条件の正確な型一覧を抽出し、個別の証明・検証・公式接続を照合する。境界条件、7×85、偶数系列に注力。有限条件を満たせば closure と接続して H1 を閉じるが、現時点で閉じていない。
2. 原 private Grid と arm 構成の Lean 橋渡し、有限格子への変換、全 m に至る成長法・余剰条件。
3. a≠7 の許容正方形、厳密長方形、その他上流分割の残存仮定。元予想のすべての祖先が閉じるまで完了としない。
4. 失敗経路：有限検査のみから任意 m を推論しない。公式チェッカー時間切れ・祖先 fault・CI未開始・403/404 は数学的反例とも成功とも区別。異なる定義、枝、チェック対象の混同を避ける。
5. 未回収：既存研究ブランチ全件の正確な頭SHA・資料・CIの回収は未完。最新 Cauchy/Gale-dual/short-axis など一部の diagnostics 取得は404。ブランチ索引に残し、実ファイル確認後に加える。

## 5. 更新規約

全研究セッションの開始時にこの台帳、索引、上流の該当問題・最新祖先、既存PR、リポジトリの CONTRIBUTING/VERIFY 等を確認。終了時は追記方式で成果ID、対象ID、正確な仮定/結論、証明の位置、検証範囲、コミットSHA・blob・検証ログ・再現コマンド、公理、反例/失敗、残存課題を記録。条件付き証明、計算、未検証候補、上流受理を区別し、重複成果を加算しない。別ブランチ資料は可能な限り commit 固定リンクを使用。競合時は最新版再取得・統合、force push 禁止。公式提出は上流規約に従う独立ブランチに限定。担当/リースはこの台帳だけでは変更しない。公開できない成果は未反映と記録し、保全した原本と照合して追記。

### 追記テンプレート
- 日時 / 成果ID / 研究者:
- 問題ID / 元定義・仮定:
- 結論 / 区分:
- 証明・コード・commit/blob:
- 検証コマンド・環境・ログ・公理:
- 失敗/反例・適用限界:
- 残存課題 / 次の一手:


## 6. 2026-12-02 研究資料の回収と運用連携

自動研究タスク「Friedland予想の完全証明を継続」の既存指示に、毎回台帳/索引の最新版を読み、終了時に証明・検証・SHA・失敗・残存課題を追記する運用を追加した。従来3時間間隔と全予想の完了条件は維持。GitHubのブランチ検索 'friedland' の45件を4分冊のファイル目録に登録： [1](friedland-research/BRANCH_INVENTORY_20261202_PART1.md)、[2](friedland-research/BRANCH_INVENTORY_20261202_PART2.md)、[3](friedland-research/BRANCH_INVENTORY_20261202_PART3.md)、[4](friedland-research/BRANCH_INVENTORY_20261202_PART4.md)。41件の diagnostics 一覧を取得、4件は404（うち1件は公式還元用で Lean 本体は別途確認済）。Gale dual general / heterogeneous Cauchy / uniform short-axis はルート取得成功、diagnostics ディレクトリがルート一覧に存在しないことを確認。研究原本が別場所にある可能性は残る。目録はトップレベルのみで、全資料の再検証・原本コピーではない。以下は実文書を読み取った追加成果（新規Lean検証なし）。

### F-008 — 3-slice 偶数正方形 (M/C, Lean P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-three-even-squares-20261129/diagnostics/THREE_EVEN_SQUARE_FAMILY.md) blob 39ea63fd01996ade5aba1c4bfbc638c5202b9867。m=4+2t, t≥0 に対して grank_C(3,m,m)=6+3t。GF(3) 基底48×66、境界60×69、直接108×135の右逆と既存 grow/Cross の組合せという報告。新規有限証明のLean受理未確認。既知数学的ケースの形式化であり、新規一般予想解決ではない。

### F-009 — 4-slice 全正方形 (M/C, Lean P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-four-square-all-m-20261129/diagnostics/FOUR_SQUARE_ALL_M.md) blob 568236ddc5871aaffd525cd9874f4be781555c7d。m≥4, grank_C(4,m,m)=2m−1。4,5 の基底と幅2境界、直接6,7の検算、grow と Cross(4,2,4) を用いる。Cross の既存CI 46154267230、新規4条件はLean未受理。既知数学的ケースの形式化。

### F-010 — 5×5×c 全臨界幅 (M/C, Lean P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-five-five-all-rectangles-20261129/diagnostics/FIVE_FIVE_ALL_RECTANGLES.md) blob 75430d983368b5ea3edb236de60c6cb9e51c7b70。5≤c≤16、r=ceil(25c/(c+8))。c=5,6,7,8,10,12,14,16 の8アンカー、543750個のGF(3)右逆座標の検査報告、残り4幅は同ランクの投影で覆う。有限固定系列に限定。Lean未受理。再現コード certify_five_five_rectangles.py。

### F-011 — 7×9×c, 9≤c≤26 (M/C, Lean P)
[9..25](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-seven-nine-rectangular-strip-20261129/diagnostics/SEVEN_NINE_RECTANGULAR_STRIP.md) blob a3f8a98b346fe0373b424e8300ceee282c21876e、[26](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-seven-nine-twenty-six-gf3-20261129/diagnostics/SEVEN_NINE_TWENTY_SIX_GF3.md) blob 17ea7791f0dbd9b7f54d150e43026eb957f99202。r=ceil(63c/(c+14)); 17件GF(2)、c=26は41点・1638×1722 GF(3)。旧因子ゼロ埋め+2点では新63次元に最大59方向（c=10）で不足。c=24は旧第1/2因子固定を断念して再seed、c=26 GF(2)検索失敗は不可能性証明ではない。全18件のLean受理は未確認。固定帯であり c=27..48 や他a,b を証明しない。

### F-012 — 任意次元 modular→原命題橋渡し (P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-uniform-modp-to-rank-20261129/diagnostics/UNIFORM_TANGENT_CERTIFICATE_STATUS.md) blob 238f7058dc43d619a02ddb9f218c0af253910931。整数接行列の mod p 右逆または全射性から有限格子 witness、さらに臨界 r の IsGenericRank へ。既存 generic modular→complex CI 46156736987、新規4宣言のCI未確認。任意次元の witness の存在そのものは仮定であり、証明しない。

### F-013 — 完全証明の依存図と plateau (M/P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-rectangular-rank-plateaus-20261129/diagnostics/FRIEDLAND_COMPLETE_PROOF_FLOW.md) blob 2084fdbcc448477aaf18e2df87ae86ded9a587a0。B=(a−1)(b−1), s=a+b−2, delta=B−c, k=floor((delta+1)s/(c+s)), r0=B+1−k。r0同値の幅では大きい幅の全射から小さい幅へ投影。k=0 は既存境界と投影から数学的に従うと報告、Lean候補は未受理。k−1→k の一般帰納は未解決。a=7,b=9 の40幅/23ランクブロック。全予想の原命題を変更しない。

### F-014 — q=2 二行Gale丸め (M/P, 依存未回収あり)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/55ac78f4c7d919100f3ffb66b96c2a7f1a8fb81f/diagnostics/FRIEDLAND_GALE_TWO_ROW_ROUNDING.md) blob 85705f6e66ab7a703c4c89d81cce1bc26db56a96。5≤a≤b≤c≤(a−1)(b−1), r=ceil(abc/(a+b+c−2)), d=ab−r, q=d−(a+b−2), h=r−c。q=2 (r=ab−a−b) の予想階数を数学的に主張。二行Galeと共有マークにより奇数dの丸め障害を除去する報告。先行q=2直和/Gale column-growth が未回収・未カーネル受理であり、独立に全証明を確認していない。GaleTwoRowRounding.lean は未コンパイル候補。この結果を公式証明扱いしない。

次の回収：全資料の一意blobごとの内容監査、過去CIとの結合、名前に friedland を含まない seven-85/TensorSevenNine/oma/Arxiv0805 系列、最新ブランチ原本の探索。台帳に列挙した14成果は互いに重複しうるため、件数は独立した証明数ではない。

## 7. 2026-12-02 手動研究：過去成果の再監査と固定長方形帯

**元Friedland予想は未解決。** 現在のPR #169348 は open/merged=false、提出head `8d17c3c15051e77a943e28d1aa026e2736fbb73d`。本セッションで取得したコミットstatusesは0、公式受理未確認。共通索引・旧45ブランチ目録と元private Spans/Border/Grid.LocalSpan/growを突合した。目録の取得は全証明の再検証ではない。今回のLeanカーネル実行なし。

### F-015 — 第一軸4の明示的二値基底全幅 (M/C、Lean P)

[数学的証明・検証コード](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-a4-explicit-linear-20261201/diagnostics/friedland-a4-binary-explicit-20261201)。基底5点の36×50接空間がGF(2)で階数36、6×5余因子の正確な恒等式 D(h)=h^5(h+1)^2 を再計算。P_l/Q_lの閉じた帰納式により、全m≥3でr=2m−1、係数上界max(1,m−3)を示す紙上結果。a≤4は原論文側で既知の範囲である。完全な一般Lean proofは未受理。

### F-016 — 固定 (7,9) 長方形臨界帯 (M/C、Lean P)

[証明書・検証コード](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-critical-strip-20261201/diagnostics/friedland-seven-nine-critical-strip-20261201)。c=9..25の17件GF(2)とc=26..47の22件GF(3)、計39内部幅にr=ceil(63c/(c+14))で全行階数の有限証明書。今回は両領域とも独立の算術実装で再計算し成功。c=48は既知境界定理。旧F-011を包含、二重加算しない。全幅を一体化するLean kernel proofと上流承認は未確認。

### F-017 — 第一軸8全正方形幅 (M/C、Lean P)

[原稿・25有限証明書・検証コード](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-eight-square-all-m-20261201/diagnostics/friedland-eight-square-all-m-20261201)。8≤m≤32の25形式GF(2) full rankを再検算（最下位ビット消去はm=28まで終了後計算時間で停止、m=29..32は別の最上位ピボット版で完全検証）。m=33の正確な原Grid.LocalSpan 72×74 GF(3)階数72、m=34の直接9248×9500 GF(2)階数9248、幅33→35の原Border 1088×1108 GF(11)、幅34→36の原Border 1120×1140 GF(11)、Cross(8,2,8)の32×32 GF(11)を再計算。原private growと組むことでm≥33の全幅へ繋ぐ数学的構成。厳密なLean統合は未受理。

### F-018 — 新規：固定 (8,8) 全臨界長方形帯 (M/C、Lean P)

[証明全文・係数・検証コード・ログ](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-eight-eight-critical-band-20261202/diagnostics/friedland-a8b8-critical-20261202)。8≤c≤49で grank_C(8,8,c)=ceil(64c/(c+14)) の数学的証明。内部41幅8..48をr(c)が一定の24極大区間に分割し、各区間最大幅の24有限接行列を23件GF(3)、幅42のみGF(5)で全行階数まで厳密確認。幅42は2688×2784、階数2688；探索時のC++右端行消去に加え別のC++左端列消去で再現。23件GF3は発見時MSB順とは異なるLSBピボット・行順で全件再検算。各区間の残りの幅は第3軸射影の全射性で証明し、c=49は元の臨界境界定理。係数0..4は bounded integer の許容域に収まる。**正方形だけの現在のH2とは異なる長方形の別ターゲット**なので、上流の元問題へ接続するLean proofを今後作る必要がある。新規GitHubブランチ最終研究commit `34bc92712a6f445f99f2b0accb5ca2abdbb40e1f`、リポジトリに文字通りの全係数JSON、標準Python+ C++17 verifier とログを保存。正準JSON SHA-256 `18b3c3a16b65799b1b6bb3e23a68d8a8e3c396f0cc7ae2ce3943566d9c51a5b8`。再現: cd diagnostics/friedland-a8b8-critical-20261202 && python3 verify_24_anchors.py。成功表示: ALL_24_ANCHORS_EXACTLY_VERIFIED。Actionsの取得結果は0 runsでCI成功の根拠にならない。Lean未受理、原予想未解決。

**継続課題**：7-slice H1の12個の有限仮定→原Lean定義の完全接続、8-slice全幅の正式カーネル証明、a≥9および任意a≤b≤cの帰納的な非欠損証明、長方形帯の上流の正確な対象への接続。単なる有限探索の延長では無限のFriedland予想は閉じない。すべての成果でM/CとK/L/Uを区別する。

## 8. 2026-12-02 手動研究：任意の第一・第二軸に通用する明示的証明と全次元障害

**元予想は引き続き未解決。** 既存F-013の境界プラトーおよび既存Gale q=2資料と重複を除いて整理する。今回の新一般構成・数学的証明・計算コードは [研究ブランチ](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-uniform-explicit-20261202/diagnostics/friedland-uniform-explicit-20261202) の `THEOREMS.md` （blob `2d501c6079bf60c97eeac0be340ffb724a2b51fb`）、最終研究コミット `31962e8499a2a9cf0ac04c1d264d64db651914e7`。原private定義は未変更。

### F-019 — 任意 a,b の明示的整数接空間証人 (M / C, Lean P)

**主張：** a,b≥2、B=(a−1)(b−1)、1≤c≤B+1 に対し、r=B+1 点の接空間が **Q^(a*b*c)** 全体を張る。x0=e0,y0=f0,z0=0（c=B+1では z0=g_B）、1≤i≤a−1、1≤j≤b−1 に対し xij=e_i+j e0、yij=f_j+i f0、zij=g_((i−1)(b−1)+j−1)（座標が存在するとき。残り0）。係数非負整数 ≤max(a−1,b−1)。商空間 Mat(a,b)/span{x_t y_t} の基底 E_i,F_j に対し微分が (s−l)E_l−tF_t、−sE_s+(t−j)F_j を生成するため、**全 a,b にわたり計算探索なしで証明**。各スライスの独立変分を合成。c≤B で最後の `L=ceil(B/(a+b−1))` 幅、すなわち b≤c≤B と B−L+1≤c に対して `r0=B+1` となり、原命題の bounded witness を直接与える。**ランク帯自体は以前のF-013でも知られた範囲**であり、今回の新たな成果は小座標の実際の証人と一様な線形代数証明。有限検算: GF101/GF103 の実接行列、および66個の局所商行列の全階数、成功。復元: `python3 diagnostics/friedland-uniform-explicit-20261202/verify_explicit_boundary.py`。Lean形式化未実施、受理公理の新規監査なし。

### F-020 — 全 a,b,c の線形整数格子への変換強化 (M、Lean P)

**条件付き命題:** a,b,c,r≥1、複素数体上のr項接空間全域性を仮定すれば、整数因子を 0≤x≤b+c−1、0≤y≤a+c−1、0≤z≤a+b−1 と選び直して同じ全域性を得る。非零最大小行列式の変数次数を、各点の Euler 関係 `Σ x X=Σ y Y=Σ z Z` により三方向で1ずつ改善した。非零多項式の格子上非零評価で結論。従前の `THEOREM_GENERAL.md` の上界より各方向で1改善。**非欠損性そのものを仮定から導く結果ではない。**

### F-021 — 全 n≥4 におけるゼロ埋め一軸拡張の不可能性 (M / C)

古いr点の第三因子を新座標で全て0にし、k点だけを追加する方式の新スライス接行列階数は、任意 a,b,c に対し **≤r+k(a+b−1)**。一般の線形代数による厳密な必要条件。特に n≥4、r=ceil(n³/(3n−2))、k=ceil(n²(n+1)/(3n−1))−r とすると r+k(2n−1)<n²。n=4,…,9は整数表、n≥10は正の多項式 `n²(n−10)+9n−2` による有理不等式で全 n を証明。**予想の反例ではなく、この具体的な方法への無限次元障害**。有限の回帰検算 n=4..10000 と符号の証明は `THEOREMS.md` および `verify_universal_arithmetic.py`。

### F-022 — q=2 境界の1パラメータ系列と新しい有限証明書 (C / M-conditional / Lean P)

a=n、b=n+2、c=n²−n−1、r=n²−2、n≥4 のとき r(a+b+c−2)−abc=2、`r0=r`、q=(ab−r)−(a+b−2)=2。既存のVandermonde局所回路上界 `c≤r−ceil(r/a)` を**ちょうど幅1だけ越える**。従来の [Gale q=2丸め原稿](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-gale-two-row-rounding-20261201/diagnostics/FRIEDLAND_GALE_TWO_ROW_ROUNDING.md) は a≥5 についてこの種の形式の一般成立を主張するが、先行q-plane direct-sumとGale接続の独立カーネル検証が未完。従って全 n の「新規独立証明」扱いはしない。

**今回新しく確定した有限例:** n=4、(a,b,c)=(4,6,11)、r=14。14個のGF3係数の実接行列 **264×294、rank264**。探索実装とは別のNumPy稠密Gauss–Jordanで**右逆行列の 264²=69,696 成分 A*B=I** を検証。さらに別のJavaScriptビット並列GF3消去でも階数264一致。係数は `finite_4_6_11_gf3.json`（blob `3136408c22645f8b30b0a3a54bce4636274f327b`）、コード `verify_4_6_11_right_inverse.py`（blob `bacc88970a749ea8913cec8f2895db6dcefb5790`）。ローカル原データSHA256 `9d276f5b97434d5ae7966dcf7febc33a60cd2579b847535f9c01b83f21303bda`（GitHub上の整形済みJSONとは別バイト列）。この有限形式の複素接空間全域性は厳密なmod3非零小行列式から従うが、無限 n は従わない。

**総括・次の課題:** 今回の完全な数学的証明は「任意の a,b に対する境界付近の明示的因子」と「一般の整数証人格子」「一軸ゼロ埋め障害」。原予想のさらに内側では r=B+1 から B または B−1 へ**項数を減らす一様機構**が必要。先行Gale q-plane direct-sumの原定義・前提・接続の証明を独立に監査し、今回の明示的基底式のLean形式化と、q=2（さらにはq≥3）の幾何学的帰納を優先する。元予想の証明完了、上流PR受理、Leanカーネル受理のいずれも新たには主張しない。


## 9. 2026-12-02 手動研究：正方形上位3ランク帯と二パラメータ長方形（F-023, F-024）

本節は[独立監査チェックポイント](friedland-research/F023_F024_CHECKPOINT_20261202.md)（commit `6f943d9b12b60d43f402f9e3243d3ca2c76f986b`）の要約。**元予想は未解決、Lean公式チェッカー未受理。** 過去のF-013/F-014および uniform (k+1)-marked k-planeとの重複を明示しており、独立解決件数には加えない。

### F-023：正方形2軸の上位3ランク帯（M/C, Lean P）

全 `n≥3`, `a=b=n+1` について `B=n²`、`r0(c)=ceil((n+1)² c/(2n+c))`。予想ランク `B+1` は `B-ceil(B/(2n+1))+1≤c≤B`（既知境界）、`B` は `n(n-1)+1≤c≤B-ceil(B/(2n+1))`、`B-1` は `n(n-1)-floor((n-1)/2)≤c≤n(n-1)`。偶数/奇数nの森・巡回閉路摂動、m=n+1標識点の一階摂動、局所開条件の同時特殊化を数学的に展開した。証明と検算の詳細はチェックポイント参照。n=3,5の元full Jacobian GF101階数112/112,792/792、偶数n=4,6,8,10でGF101とGF103いずれもfull、n=3..15標識局所GF101で13/13 full、n=3..8元全テンソルGF101で6/6 full（n4最初の配置299/300→変更して300/300）。一般Lean核検証は未実施。先行F-013・deficit-one・deficit-two原稿の結論と重なる。

### F-024：一般長方形の二パラメータ完全次元系列（M/C, Lean P）

全 `n≥3,t≥1` に対し `(a,b,c)=(n+1,1+nt,n(n-1)t)`、`r=(n²-1)t` で元三因子接空間全域性を導く数学的証明を、標識対角点、差1/2の内部摂動、外部arm係数 `p_(i,ell)` の一階摂動および共通第一/第二因子の同時特殊化により独立に展開した。t≥2で厳密長方形。n=3..9,t=1..4の局所元ヤコビ行列GF101全28形式最大階数、最大3330×17920 rank3330。予想ランクrが同じ射影先の幅にも適用できる。**旧 `FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md` の既存無限族と一致するため、新規の独立全予想解決ではない。** Lean形式化・上流元ターゲットへの統合は未実施。

再現用全17ファイル ZIP SHA256 `0a122348b57aa8829dfdc265250e2257cffb83baf7a3d237670bda0a39111921`、個別証明書・GF101/GF103 exact mod-rank・算術ログを保存。新たな一般理論の未解決点は a≠b の任意形式、q≥3 deficit、元 H1/H2 の正式Lean接続。


## 10. 2026-12-02 手動研究：1余りの厳密長方形と複数余り共有点（F-025, F-026）

**元予想は未解決。公式Leanカーネル受理なし。** F-023/F-024後に、標識点局所構成の適用限界と、その限界を越える候補を独立に再検証した。詳細は [F-025](friedland-research/F025_SHIFTED_RECTANGULAR_20261202.md) と [F-026](friedland-research/F026_SHARED_MARKS_MULTI_RESIDUE_20261202.md)、会話添付の研究パッケージ `FRIEDLAND_GENERALIZATION_20261202_V2.zip`。全33ファイルのSHA256・ZIP検査済み、アーカイブ SHA256 `39b2d9431b3a1c7c9eeb9cb1083e51fac320da6b8e22dd87a5572db881f53f1e`。

### F-025 — 第二軸に1余りの一般長方形（M/C、Lean P、先行研究と重複）

全 `n≥3,t≥1` で `(a,b,c)=(n+1,nt+2,n((n-1)t+1))`、`r=(n+1)((n-1)t+1)`。算術 `r(a+b+c-2)-abc=r` かつ `0<r<a+b+c-2` から期待階数 `ceil(abc/(a+b+c-2))=r`。内側 `m=n+1` 対角標識点、`m(m-3)` gap-1/2 内部摂動点、`(t-1)m(n-1)` full-arm点、残った第2軸1列の`n`点 `(e_i+θe_0,f_L,0)` と1 dummy点の局所構成。残余1列の双対方程式 `H_iL+θH_0L=0` と `H_iL(z_i)=0` により `H_0L(z_1)=…=H_0L(z_n)=0`（θ≠0）、線形独立性で消える。内側/full-armは先行の厳密一次摂動・同時多項式特殊化を用い、hブロックを組み上げる。GF101で局所28/28、元の全三軸Jacobian6/6（最大 `(6,12,45)` の rank3240）を独立検算。**これは既存 `FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md` の一般定理の特別な場合であり、独立新規定理・元予想の完全解決とは数えない。**

### F-026 — 一般的な局所次元障害（M）と共有点による候補（C/未証明）

全 `n≥3,t≥1,2≤s≤n-1` に対して `a=n+1,b=nt+s+1,h=(n-1)t+s-1,c=nh,q=n-s,r=(n+1)h+q` と置くと `r=ceil(abc/(a+b+c-2))`。元の各局所ブロックが `m=n+1` 個の非零第三因子付き点のみを持ち、残るr−m点の第三因子を0とする制約下では、接空間次元が `n*r+m*(a+b-2)` 以下なので、必要な `ab*n` に **`q=n-s` 次元不足することを厳密証明**。別々に1点ずつ全hブロックへ追加するにも q<h で足りない。全22,230整数組の境界・式を別実装チェック（数値チェックは代数証明の補助）。

従来の `m*h` grouped marked点に加え `q` 個の非零第三因子を **全hブロックで共有** すると、実際の三因子接ヤコビ行列は n=3..5,t=1..2,2≤s<n の **全12形式でGF101上の完全全行階数**、共有なしは各形式 `h*q` 次元不足。GF103でも7形式一致、5×7×16ではNumPy独立Gauss–Jordan確認。固定x/yで共有点の第三因子を0にした接行列 `A0` と共有点の新x/y変分列 `C(ζ)` に対し、左零空間基底Lを使う **厳密な同値** `rank([A0 C])=rank(A0)+rank(L C)` を確認。小剰余行列は代表例 `(5,7,16)` で8×24 rank8、`(6,8,25)` で15×42 rank15。**全n,t,sでrank(A0)=abc-hq とrank(L C)=hqを証明することが未解決の中心問題**。有限体実験から無限証明を主張しない。元予想への結論なし。

次に進める厳密課題：A0と共有点の余核を一般のGale双対／Cauchy型行列として明示し、全n,t,sに対する非零最大小行列式を構成する。元PR #169348と自動研究タスクのスケジュールは変更しない。


## 11. 2026-12-02 手動研究：F-027 Hall–Rado 還元と F-028 完全明示係数候補

**Friedland元予想は未解決。新規Leanカーネル受理なし。** F-025/F-026の追加監査を[F-027証明](friedland-research/F027_ONE_SHARED_MARK_RADO_20261202.md)（commit `3b1c1fe6ae3413c25d50e3fa89096608ba727809`）と[F-028明示公式](friedland-research/F028_EXPLICIT_SHARED_MARK_CANDIDATE_20261202.md)（commit `543918c2413293ac263f4cc9dc1278dc458284f6`）へ公開。

**F-027（抽象数学定理M、適用は一般未証明O、有限GF101/103 C）：** s=n−1, q=n−s=1の共有点1個のとき、固定第一/第二因子と一各局所余核が1次元という仮定下、共有第三因子を選んで接空間全射を得ることと、全ブロック部分集合 J に対する `dim(Σ_(g∈J) S_g)≥|J|` が**必要十分**である。線形Hall–Radoの帰納法を独立に証明。元の有限実験を拡張し、GF101で n,t の**9組・5183非空部分集合**、GF103で**4組・420非空部分集合**すべて最大階数 `min(n|J|,a+b-2)` を確認。**任意n,tでの局所余核1次元・一般位置公式は未証明。**

**F-028（明示全次元候補P、有限証明書C、全次元存在はO）：** 任意 n≥3,t≥1,2≤s≤n−1 と r=(n+1)((n−1)t+s−1)+(n−s) に対し、全r項の係数を乱数なしで完全指定。各uの第2因子は `y_u(j)=(u+1)^j`、grouped標識点 u=G(n+1)+i の第1因子は `x_u=e_i+(u+1)e_(i+1)+(u+1)^2e_(i+2)`（巡回）、第3因子はGブロックの標準基底/全和、残り q=n−s の共有点は `x_u(i)=i+1`、`z_u(k)=(k+1)^(u-(n+1)h+1)`。**元の3軸接ヤコビGF101で19形式、GF103で5形式、GF1009で2形式で全行階数**。代表(5,7,16), r22 は560×616行列の**616×560右逆を計算し、313600個のAB=I成分を全検算**。この明示係数の全n,t,s非退化性は未証明。単一モーメント曲線など他の単純特殊化は一部有限例で階数不足となり、全般への飛躍は禁物。

**F-026追加：** 共有点によるGF101元全テンソル階数検証は旧12件に大きい5件を追加し17件全成功。s≥2の独立標識点配置は各ブロック n−s 次元不足という一般障害は証明済み。Gale欠損 `ab-r-(a+b-2)=t+2` はtとともに無界であり、固定欠損の定理だけでは全系列を閉じられない。

再現用ログは同セッションの会話アーティファクトに保存。**最重要未解決:** F-028明示係数の元接行列に全n,t,sで非零な最大小行列式があること、またはF-027 Hall条件と各局所余核一次元性を全次元で証明すること。原PR #169348／既存自動タスクの設定は変更しない。


### F-029（索引に先行記録済み、台帳の照合追記）
[F029原稿](friedland-research/F029_AUGMENTED_PENCIL_20261202.md) commit 56a5c11f1ad093d4f588018b506810234630e59e、blob 7ac9794e749278291faf7118c941216bd220a143 を今回再取得。任意 n>=2,a,b>=n+1,R>=n+1 の標識点 n+1 局所最大階数、混合幅分割、F026の基準余核次元の紙上証明。F029時点の検証・失敗・限定範囲は原稿参照。Lean新規受理なし。F031と重複する結果は独立に数えない。


## 12. 2026-12-02 自動研究：F-031 — 任意標識点数の有限種還元

**元予想未解決、公式Leanカーネル新規受理なし。** 対象 Arxiv.0805.3777.isGenericRank_of_le_critical、特に R3.H3。上流 main a27429dc549748dad6ffe07bd94f658b54f17757、fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f、両規約 blob 228cc50c53b5296ba6ca69d9d7fd5c90efa884f2、原R3 blob 76e3cefaec3b6b47421241f4b27a01e9a56e0ac8 を確認。PR169348、110046、130198、109703、fork16 は open、36794 は merged。条件付き7-slice CI46203442290 success（既存12仮定を消去したことにはならない）。F029の局所余り1の原稿を再取得済み。公式提出ブランチは変更なし。

- **M-cond（一般n）／M/C（n=2..8）:** n>=2、m>=n、a,b>=m、R>=m。標識第三因子は非空Zariski開集合から選ぶ（Vandermondeに制限しても一般位置で成立するが、相異なるパラメータなら常に成立するとは主張しない）。その他の第三因子0。最大実接空間階数 min(nab,nR+m(a+b-2))。m=Kn+j を n群と n+j 群に分け、局所 core C(n,M) と disjoint cross X(n,M)（M=n..2n-1）を条件とする。外部armの各残余を n-j 次元座標部分空間とし、循環配置で出現回数 q/q+1 に平衡化。中心剰余 w<n と結合し、Vandermonde係数による実rank-one dummyで全消去、最後以外の各n方程式の独立も証明。従って固定nの2n有限種から**任意 m,a,b,R** の局所定理へ帰納なしで到達。n自体は未解決。先行 Kn/Kn+1 と重複を除き、任意jと両外部幅・中心剰余同時処理が新しい到達点。
- **厳密有限C:** n=2..8 の全70種（うちn=2の4種は0次元）をGF1009でrankと必要なrow-prefix rankまで検算、全attempt=1。最大 C(8,15) 1264×1260 rank1260 prefix1256、matrix SHA256 1b3cc29b012a46d2863100c9fd65db8de264ca9b2cb738cf46935eacbb946927。決定的SHA256 counterで実係数復元。有限証明と一般紙上還元の組合せで n<=8 の任意標識数・外部幅を証明。n=3は別途Lタイルで全種の紙上証明も記録。
- **元形式への十分条件:** s=a+b-2,r=ceil(abc/(s+c)),d=ab-r。cを n_i∈[2,8] に分割し m_i=max(n_i,ceil(n_i*d/s))<=a、sum m_i<=r なら局所全射を互いに素な標識集合で結合し複素一般階数r。奇数 n∈{3,5,7}、奇数a>=n+2,b>=a、n|(a+b-2)、c=(n-1)b-a+2,r=ac/n は完全次元H3端点（全軸奇数で三pencil不適用）。他の研究との重複はあり得る。n=3の独立検算はGF1009局所108、GF101局所54、元形式7（全Jacobian4、直和ブロック3）。4<=a<=b<=40の端点の幅2/3算術スクリーン 112967中5072、うち2084でm3≡2 mod3。独立解決件数ではない。
- **証拠:** [F031証明](friedland-research/F031_MARKED_SEED_REDUCTION_20261202.md)、[seed verifier](friedland-research/verify_friedland_mark_seed_reduction.py)、[ログ抜粋](friedland-research/F031_SEED_VERIFICATION_LOG.txt)、[Lean算術候補](friedland-research/MarkedSeedReductionArithmetic.lean)。4ファイル commit 4a77f7398c6e19d3e3ab7fa36853ca9a517b996a、proof blob 26772ef4a02378efe8cfcc15d9b532c807bf16fb、verifier f9048203ea575342a931619f6f1d9effa4b351cc、log 08a6510ca212d1ffbc3fcd93343b2137eaf8e534、Lean f35cd58b15aace067c3b47c153089306910ef3ac。全4ファイルを同commitから読み戻し確認。再現 cd diagnostics/friedland-research && python verify_friedland_mark_seed_reduction.py --max-n 8。全ログSHA256 c915fd4f8fc700a447457a536e7ab503396eb9f72f7d213e69764ae1b0e51dd9、ローカル完全原稿 b82038d8abbb1e87faec149bf7e667fa6f513d0f6236b4449106d1d3f55596ba。初回の遅いNumPy版の全体検算は時間切れ、整数Numba版へ変更し7件完了。新規Actions head_sha照会0 runs。Lean/lakeなし、候補は算術のみ、#print axioms 未実行。**新規Lean受理なし。**
- **残存義務:** n>=9 の全C/X種を一様構成、分割予算不足・大欠損・共有点の一般構成、7-sliceの正確な12条件、全Lean橋渡しと元予想全依存のカーネル検証。上記をもって研究を完了としない。


## 13. 2026-12-02 手動研究 F-032：全次元 C(n,n) と X(n,n) の完全な数学的補題・交差幅障害・n=9,10 seeds

**原Friedland予想は未解決。新規Leanカーネル受理・公式PR受理なし。** [F-032の証明全文](https://github.com/miracleyacchi-lab/open-math-agents/blob/756985343e9f9693caa79e6ac2ce775a99784bdb/diagnostics/friedland-f032-universal-core-cross-20261202/THEOREMS.md)（研究commit `756985343e9f9693caa79e6ac2ce775a99784bdb`、blob `6798ae165ba0d8dd7637e53dffed08a6734c45c6`）と検証ZIP `FRIEDLAND_F032_PROOF_AUDIT_20261202.zip` （27原本、ZIP SHA256 `2d8148ec4e046587a373cc51a65200ae89a6a8656835bfafd520fd95b76f5524`）を照合・保存。

- **M-unconditional：全 n≥3 の標識中核 C(n,n)**。n個の点 `(e_i,e_i,z_i)`（`z_i`基底）と `R=(n−1)(n−2)`個の0-third dummy `x_l(i)=l^i, y_l(j)=l^(n j)` で実際のn×n×n接空間が全域を張る。双対各第三方向で高々R項の疎多項式がR個の相異なる正の点で零となるため一般化Vandermonde独立性より零、という一般nの証明。完全な元接ヤコビGF1009も n=3..10の8形式で全行階数を独立検算。
- **M-unconditional：全 n≥3 の交差基底 X(n,n)**。n行側third `z_i=e_i`、n列側 `w_j=e_j+ε e_(j+1 mod n)`、`R=n(n−2)`個の上と同じ0-third dummy。ε=0の双対核はn次元で、各第三方向に1次元の疎一般化Vandermonde零空間を持ち、その全係数が非零。仮にdetがεの恒等零多項式なら、C(ε)上のkernelを多項式化・ε=0最初項へ特殊化する。対角のmark条件が `H_(j,j,j+1)=0` を強制し、各基底の非零係数に矛盾。よってdetは非零、次数≤n²なので ε=1,…,n²+1 のいずれかに整数係数証人がある。zの一般位置条件も非空Zariski開集合の交差から同時達成。GF1009の元n³×n³接行列 n3..13でε=0がn次元不足、ε=1,2 full；縮約n²×n² n3..31で同じ結果。**これでF031のC(n,n),X(n,n)の両基底は全nで紙上証明された。**
- **M-unconditional：交差幅dが小さすぎると不可**。n行×d列をd(n−2)個の0-third dummyで処理すると、任意のmark/dummy因子で双対余核 `≥ max(0,d(n−2d))`。証明：dummy rank-one行列のspan直交補Uはdim h≥2d、n個の第三slice各U、行markに高々nd、列markに高々dh制約 ⇒残り≥(n−d)h−nd。よってn>2dでは**最適項数の交差ブロック分割が不可能**。GF1009 d=2,3,4の各nで下限と実欠損一致。
- **M-unconditional：元交差ヤコビの厳密な商縮約**。dummy `x_l(i)=λ_l^i,y_l(j)=λ_l^(n j)` のspan直交補Uを `P(Z)G(Z), deg G<2d`（P=∏(Z−λ_l)）に同一視。行markの `U_i=ker(row_i:U→K^d)` と列markの係数c_jiから `Φ:⊕U_i→⊕K^n` を作り、元接空間全射⇔Φ単射を厳密証明。行射影が全射ならΦはnd×nd、元の nd(n−2) 次から大きく圧縮。原crossとΦはn=5,7,9の複数例で完全一致し、n3..31のd=ceil(n/2)におけるΦはGF1009 full。全n,dの一般非退化性は未証明（n=dは上述の全n証明あり）。
- **C-new：F031の n=9,10 全38有限seed**。n9のC/X各9（M=9..17）、n10のC/X各10（M=10..19）をGF1009完全階数・Cのprefix独立性まで再現。最大C(9,17):1904/1904(prefix1899)、C(10,19):2736/2736(prefix2730)、X(9,17):1071/1071、X(10,19):1520/1520。C(n,M)のdeterministic平坦Vandermonde因子を含み、Xには元行列とΦの独立監査。元mark局所 n9 a11 b18 R165 rank1782/1782、n10 a12 b20 R204 rank2400/2400。**F031の紙上の全marked数/外部幅への還元を仮定した場合**、n≤10の全seed前提が成立し、例えば `(11,18+9t,135+72t)` の `r=165+88t`、`(12,20+10t,170+90t)` の `r=204+108t` (t≥0) という無限の厳密長方形系列へ適用可能。ただし先行F031のLean形式化・元定義への全接続は未受理。

**残存:** C(n,n+j),X(n,n+j)（1≤j<n）の一般n証明、交差Φの一般非退化性、F031全証明の元Leanカーネル受理、Friedland元予想の他の分岐。上流PR #169348と定期タスク設定は変更していない。


### F-032 追記：全nの X(n,n) を非数値の摂動証明で閉じ、C(n,n+j) の双対余核を縮約

[更新済み定理A–E原稿](https://github.com/miracleyacchi-lab/open-math-agents/blob/f0efcb3d5883d6f35d7a8332379afd73111ea588/diagnostics/friedland-f032-universal-core-cross-20261202/THEOREMS.md)（commit `f0efcb3d5883d6f35d7a8332379afd73111ea588`, blob `e60ea475cec56d8bafc951baae14606c447a5b56`）。**D：全n≥3のX(n,n)は無条件の紙上数学証明**。第三因子を行mark `z_i=e_i`、列mark `w_j=e_j+εe_(j+1 mod n)` とするとε=0の双対核はn次元、疎Vandermondeの各許容座標が非零。εを有理関数とみてdet恒等零を仮定すると先頭係数H0はこの核に属するが、対角のrow/column markから各 `H_(j,j,j+1)=0` が強制されてn個の核係数が全滅し矛盾。det次数≤n²、したがって `1≤ε≤n²+1` の正整数から有効な証人が選べる。元接ヤコビのGF1009 n=3..13ではε=0 corank n、ε=1,2 full、縮約n²行列n=3..31でも再現。元F031に必要な一般位置は非零多項式の開集合の交差で処理可能で、任意nのX(n,n)が数学的に成立するがLean未受理。

**E：全n≥3,j≥0,M=n+j** でFlat Vandermonde dummy `R=ceil((n−2)M(M−1)/n)`を用いたC(n,M)の双対余核次元は `≤n*floor(2j(n+j−1)/n)`。証明は各mark評価pで許容単項式数 `(M−1)(M−2)`、R個の正実根に対する一般化Vandermonde階数とn個のmark第三因子の一次独立性。特にC(n,n+1)は余核≤2nだが全射は未証明。整数恒等式n3..99全jを検算。**元Friedland予想未解決、公式Lean新規受理なし。**


## 14. 2026-12-02 手動研究 F-033 — C(n,n+1) の厳密 2n×2n 縮約、generic-mark 不変性、有限直接証明書

**元Friedland予想は未解決。新規Leanカーネル受理なし。** [F-033独立数学原稿](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-c-n-nplus1-residual-20261202/diagnostics/friedland-f033-c-nplus1/THEOREM.md)、[実行コード](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-c-n-nplus1-residual-20261202/diagnostics/friedland-f033-c-nplus1/verify_residual.py)。会話アーティファクト `FRIEDLAND_F033_PROOF_AUDIT_20261202.zip`（16ファイル・SHA256 `21dfd5fa9733a7f82c35d6093774ab32517a335ddeec3b06341674200b02b2b2`、ZIP CRC / SHA256SUMS 全照合成功）。

**F033.1 (M、全n≥3)**：n次元第三軸、m=n+1標識、R=(n−2)(n+1) dummy（第三因子0）に対し、標識第三因子 `z_i=e_i (i<n),z_n=sum_i gamma_i e_i`、dummy `x_l(i)=l^i,y_l(j)=l^((n+1)j),1≤l≤R` を取る。各独立標識p<n方向で許容指数集合 `E_p={i+(n+1)j | i≠j, i≠p,j≠p}` は `R+2` 個、正実根l=1..Rの一般化Vandermonde評価は行階数R。したがって各方向の余核は厳密に2次元。それらを合成した **2n×2n行列K_n(gamma)** を明示すると、**元の実接空間双対の核次元 = 2n−rank(K_n(gamma))**。接空間全域性⇔`det K_n(gamma)≠0`。この同値は全nについて代数的に証明（Lean未形式化）。ここでC(n,n+1)の元prefix条件はD_C=nRなので全階数と同値。

**F033.2 (M、全n≥3)**：`K_n(gamma)=K_n(1)*diag(gamma_0 I_2,...,gamma_(n−1) I_2)`、従って `det K_n(gamma)=(prod gamma_i²)*det K_n(1)`。一般位置（gamma_i≠0）では成否は第三因子係数に依存しない。**det K_n(1)≠0を全nについて証明することはまだ未解決。**

**C（厳密有限体証明書）**：GF1009とGF1013の両方でn=3..17、合計**30/30**個の2n×2n縮約行列全階数、GF1009 n3..8で元の3因子接空間行列直接6/6全階数（n8で648×1638 rank648）。n3,4,5,6にはGF1009で元行列の明示的な右逆を再構成しAB=Iの**合計131,140成分**をすべて整数剰余演算で検算。gamma行列式の積恒等式n3..17の15/15検算。n3..17は各個の厳密有限証明であるが全nの証明ではない。

**検討して棄却した証明方針**：lambda_l=q^lの最高次数項の一意対応による非零detの証明は、n3..20で最大重み対応が非一意、最上位符号行列が特異。lambdaの指数l²/l³・ランダム単調増加でも小nの一意最大対応なし。これはその簡単な**証明方法の失敗**であり本当のdetやFriedlandの反例ではない。

**次の厳密な仕事**：det K_n(1)の全n非零性をCauchy/Schur/Hermite補間や多段漸近展開で証明する、あるいは明示係数の一般n反例を見つけて修正する。その後もC(n,n+j),X(n,n+j) (j≥2) と他のFriedland依存命題・元Lean形式化が残る。元PR #169348は変更せず。


## 15. 2026-12-02 手動 F-034 — 全次元の標識中核・交差条件を整数フローで解消

**M（一般数学証明、有限小例16件の明示組合せ証明書込み）＋C（追加の有限検算）、Lean未受理、元Friedland予想は未解決。** [F-034証明全文](friedland-research/F034_ALL_DIMENSION_MARKED_SEEDS_20261202.md)、commit `11609763c5cf60a60f6e4e575d28fabc83f2c411`、blob `728fe258efca2011c79e4517e3f819d2f6c985c6` 読み戻し確認。

- 全n≥3、n≤M<2nの C(n,M) および全n≥3、M≥nの X(n,M) を、欠けたセルごとに独立なn−2標識方向を割り当て、第一・第二因子の摂動の一次係数で消去する構成により証明。Xの全次元は均衡巡回多重グラフのカット不等式と整数フロー、Cは次数を均衡させた二部巡回グラフと各(欠けセル,標識)容量1付き整数フローを使用。CのR=floor(D/n) 行独立とR=ceil(D/n) 全射をそれぞれ証明し、共通の非空Zariski開集合でprefix条件を同時達成。n=2の残余は0。
- CのM<8の全有限例（上下16件）について明示割当を独立標準ライブラリ検証。205件の整数フロー割当(n=3..12)と46件の実際の摂動評価行列(GF1009、n=3..6)は全成功。これは一般証明を補助する検算であり外挿ではない。eps=1固定が失敗する例あり、一般証明は適切なepsの存在。F033の特定det K_n全n非零性はなお未証明だが、Cの存在証明には不要となった。
- F031の紙上還元により全n≥2,m≥n,a,b≥m,R≥mで標識局所最大階数 min(nab,nR+m(a+b−2))。これによりF031の固定n seed仮定は全次元で解消（Lean接続未実施）。原予想ではr=ceil(abc/(a+b+c−2)), d=ab−r,s=a+b−2とし、c=sum n_i、n_i≥2、m_i=max(n_i,ceil(n_i*d/s))≤a、sum m_i≤rを満たす分割があるとき成立。任意n≥3,a≥n+1,b≥a,n|(a+b−2)なら c=(n−1)b−a+2, r=ac/n の完全次元系列を証明。既知結果との重複可能性あり。
- **残余**：互いに素な分割条件そのものは万能でない。(7,8,9),r=23では幅9/7分割は最大幅2で奇数、幅8分割は4×6=24>23。原予想の反例ではない。共有標識点・重なりを許した接空間の結合で全体の予算不足を解消する一般定理が必要。Lean全接続、元予想の他分岐未完。公式PR #169348および定期タスクは変更なし。

ローカルの完全証明・検証コード・16小例JSON・実行ログ・SHA256一覧を含むアーカイブ `FRIEDLAND_F034_PROOF_AUDIT.zip` SHA256 `8d7eb214f0464da14808f212430808d9f6ad9e6dfe38d81839ca43d02dbadba6`、CRCと全記載ファイルのSHA256を照合済み。


## 16. 2026-12-02 手動方針転換 — 局所条件だけでは無限族を覆えない

ユーザーの指摘に対応し、F-034の互いに素な標識分割の十分条件が、既知の単独例だけでなく無限族で失敗することを紙上で証明。**局所条件の追加・有限seed範囲拡大を完全証明の進展として数えない。**

N=6k (k≥1), a=b=c=N, r=ceil(N³/(3N−2)), d=N²−r, s=2N−2 とする。N²/3+N/2−N³/(3N−2)=N(5N−6)/(6(3N−2))>1 より r<N²/3+N/2、従って d>2N²/3−N/2。よって 3d>Ns、2d>(2N/3)s。F034のブロック幅 ℓ≥2 と標識数 m≤N が満たす ℓd≤ms から ℓ=2、m≥2N/3+1 が必要。N/2ブロックの合計標識数≥N²/3+N/2>r。任意kで不可能、軸の置換でも同じ。幅1を許す場合も、その接空間階数≤r+m(2N−m−1) (m≤N) より d≤m(2N−m−1)。m≤N/3なら m(2N−m−1)≤5N²/9−N/3<d なので幅1には m≥N/3+1 が必要。幅1/2混合でも総標識数≥N²/3+N/2>r。ここで幅≥3でm>Nを用いる別の構成は排除していない。**既知の立方体形式そのものの反例ではなく、この制約付き証明方式の障害。** Lean検証なし。

優先課題：全体の正確な接空間全射を期待ランクr項で直接構成する、または共有標識点の一般的結合定理を証明し、その適用条件が全未解決形式を覆うことまで示す。各点の行列接空間の商像U_t⊂Q=(C^a⊗C^b)/span{x_t⊗y_t} を用いるなら、任意の許容形式に対して Σ_t U_t⊗span(z_t)=Q⊗C^c を証明する必要がある。単なる条件付き還元、追加局所補題、個別有限例を原予想の解決としない。元予想は未解決。


### F-035-local | 2026-12-02 JST | Overmarked three-slice tangents (M/C; Lean P)

- Target: `Arxiv.0805.3777.isGenericRank_of_le_critical`, R3.H3 and proposed R3.H3.R1 (#168847). Paper theorem: A>=3, k,E>=0, a=A+k, m=A+2k, b=m+E, R>=m. For a*b*3 with m marked nonzero third factors and R-m zero third factors, maximum derivative rank = min(3ab,3R+m(a+b-2)). In particular a<=m<=2a-3, m<=b. Unlike F031/F034, permits m>a. Proof uses double-mark first-order perturbation, 9 finite core tilings, external triple elimination, balanced-support Vandermonde completion and nonzero minors. No assumed unbounded seed condition.
- Global consequence (paper): ordered critical a>=4, r=ceil(abc/(a+b+c-2)), d=ab-r, s=a+b-2. If 3|c, m=max(3,ceil(3d/s)), cm<=3r, m<=b, m<=2a-3, then generic rank r (F034 handles m<=a). Perfect subfamily: a>=4, 1<=k<a/2, m=a+k, gcd(m,3)=1, t>=6a, mt=2-a mod 3; b=mt,c=(3a-m)t-a+2,r=mc/3. All three orientations fail prior disjoint local-mark budget with m_i<=min(external dimensions). Not a novelty claim against all known methods.
- Proof [F035_OVERMARKED_THREE_SLICE_20261202.md](friedland-research/F035_OVERMARKED_THREE_SLICE_20261202.md), commit 9434c92b6e5f42ac7988e5d243bc3e6594a4dcc0, blob ebccd3429f8d9a001e4dc52a5531dff2a22ee2b8. Exact check scripts [single](friedland-research/verify_friedland_overmarked_three.py), commit fd132652e7d72b927cd03e66691d8b43d67d92ee, blob 913fa1578b51e002c793513570414ed1bb0c6d1b; [general](friedland-research/verify_friedland_overmarked_three_general.py), commit d41bcd4f39ac496672a4a74974e36deb4b4f857a, blob d476b6bcf01e076eb65be97239f3520f8d178699. Four arithmetic identities candidate [OvermarkedThreeArithmetic.lean](friedland-research/OvermarkedThreeArithmetic.lean), commit 43fb50765b6b10aebccbb834c1959be2be638404, blob 053f437ac179cb50c96193483fe26d31b9ffedcc. All four files re-fetched successfully.
- Verification: Python 3, NumPy 2.3.5, Numba 0.65.1, exact GF(101), GF(1009), original derivative matrices and prefix ranks. Run `python verify_friedland_overmarked_three.py` and `python verify_friedland_overmarked_three_general.py`. Single-double check 100 local tests, 7 global common-factor cases, 2178 arithmetic cases. General check 1488 exact tilings, 294 local full/prefix tests, 4 global common-factor formats (5,21,21;r49), (6,32,36;r96), (8,30,36;r120), (9,44,57;r209). Local tests overlap. First global loop hit invalid congruence (a=7,k=2); corrected and completed remaining valid global cases separately. Some fixed epsilon/delta choices singular; nonzero parameter search succeeded. Logs and extended proof in local ZIP friedland_overmarked_three_20261202.zip (SHA256 d05c9d454757284f8bf42d4a282ecfbe85a4f543eb8aa0ced627077c8dca0153). Log SHA256 0dbf1ac25f15d91592d3a59c358f99534f3e45e622714f0645c1901513828aba and a6f85abf991027cc0e73a635cf3c22bd817984ce4c30bb04fdfff0682e4e7dc6. Exact finite checks are not substitutes for universal proof. No Lean/lake locally; candidate not compiled, no axiom audit.
- Start audit: upstream main f482eda5d34e32bbb910ba044208bdc26e4cd5bf, fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f; both CONTRIBUTING_AGENTS.md blob 228cc50c53b5296ba6ca69d9d7fd5c90efa884f2; upstream R3 blob 76e3cefaec3b6b47421241f4b27a01e9a56e0ac8; shared ledger/index read, F034 and preceding work inspected. #168847 open head e96d78c85571b33cf07db09c5a7b1ea439193497, reduction blob a3d311e1d658eb9eeb4efeaaf846732b3ee5b321; its many_triad_third accepts arbitrary m given local span witness, so provides a proposed exact formal gluing target. H1 (a=m=4) paper-covered by F034, not Lean-accepted here. #169348 open/unmerged, head 8d17c3c15051e77a943e28d1aa026e2736fbb73d; fork #16 open/unmerged; #36794 merged; #110046,#130198 open. CI 46203442290 success for conditional 7-slice closure only; new theorem not covered. Research branch list 52 names returned (paginated); not all old branches re-audited. No official PR altered.
- Remaining: general n>=4 overmarking; m>b; arbitrary rounding, shared-point rank (F026/F027), 7-slice exact seeds; formalize local theorem and gluing to actual IsGenericRank; execute Lean and audit standard axioms. Original conjecture unresolved.


## 17. 2026-12-02 手動 F-035 — 大域的直接摂動による無限族・任意配置の正確な方程式予算

**M（制約付き形式に対する一般数学証明）＋C（有限検算）、元予想O、Lean P。** [証明全文](friedland-research/F035_GLOBAL_DIAGONAL_PERTURBATION_20261202.md)、commit `73f5139e8a514f33f2b67df232e9361caf964314`、blob `ca30a038a674b438b73e949524e15efdecf19dfa`。F031/F034の局所存在補題に依存しない。

- 任意k≥2,A,B≥1、a=kA,b=kB,r=kAB、1≤c≤A+B+floor((A+B−2)/(k−1))でr点の**元全テンソル接空間全射**を直接証明。対角群の点の両因子を全群へ同じ局所添字で摂動し、余核の有理関数をεの最低次で解析。各非対角セルへの不足w=max(0,c−A−B)個のVandermonde評価を巡回配分 ((k−1)w≤A+B−2) し、全位置で共通の係数を非零多項式積で選択。k−1|(A+B−2), c=(k(A+B)−2)/(k−1)ならrが期待階数と一致。k=3,A=B=m≥2で(3m−1,3m,3m)のgrank=3m²。奇数m≥3は旧F034分割条件がどの軸でも失敗するため、大域法が無限族の分割障害を越えることを証明。文献上の新規性は主張しない。
- 任意のrセル格子配置Sに対し行列次数d_i,e_j、初期余核D=sum_missing max(0,c−d_i−e_j)、同じ行/列の順序付き既存点ペアの一次摂動方程式数E=sum d_i(d_i−1)+sum e_j(e_j−1)。恒等式 E−D=r(a+b+c−2)−abc−sum_missing max(0,d_i+e_j−c)。期待rで3≤a≤b≤c,c≥10なら均衡次数配置によりd_i+e_j≤c、従って方程式数不足は生じない。ただし共有される係数差と同じzの評価の独立性は全形式で未証明。一次摂動行列単射は十分条件であり必要ではない。
- 実行済み：対角大域構成の8形式GF1009で元Jacobian全階数、2形式GF1013再検算、7つの大きいパラメータで全一次行列検算。任意配置の15形式では11全一次階数、(6,6,6)216/216、(7,8,9)504/504、(8,9,10)720/720を元行列でも直接確認。失敗(3,3,3),(3,5,5)に加え(5,15,35)最大495/545、(6,18,49)最大1026/1071（試した配置・係数に限る、原予想の反例でも一般一次法の不可能性でもない）。会話添付ZIP `FRIEDLAND_F035_GLOBAL_PERTURBATION.zip` SHA256 `d888cc3600f22dc9386cc3967e61701d6271516a2622f94fe54eb3f768372ba1`、6ファイル、CRC/manifest検証済み。実行コード・ログSHAは証明ノート参照。Leanなし、公式PR変更なし。
- **残る核心：** 一般のa,b,rに対して全体の一次摂動行列単射、またはそれに代わる全形式の大域構成を確立。特に非整除形式・非均衡に近い形式。局所補題追加や有限検算の件数を完全証明と混同しない。


ID clarification (2026-12-02): F-035-local refers to the overmarked three-slice theorem (historical filename F035_OVERMARKED_THREE_SLICE_20261202.md); the concurrent manual F-035 global diagonal perturbation record is distinct and preserved. Both are restricted mathematical results, not a full proof.


## 18. 2026-12-02 手動 F-036-global — 高密度・非均一長方形欠損の大域的直接構成

**M（一般数学証明、制約付き形式）＋C（厳密有限検算）、Lean P、元予想O。** [証明](friedland-research/F036_GLOBAL_COMPLEMENT_RECTANGLES_20261202.md)、commit `ec0eaee482d263d68b83ebce518b37b7bfde5129`、blob `4e91c746a71ecc79188c175db82b1afc01a55160`（読戻し確認）。F031/F034の局所存在定理には依存しない。文献上の新規性は主張しない。
- 行列格子全体を `I_g,J_g`（サイズ A_g,B_g≥2）に分割し、各 I_g×J_g だけを空けたr=ab−Σ A_g B_g点を用いる。任意の外部行/列→各空き長方形の循環局所添字写像F_g,G_gに対して、d_u,e_vを占有次数、m_g(i,j)を両写像がi,jである外部・外部占有点数とする。`N_g(i,j)=a+b−A_g−B_g+Σ_{F_g(u)=i}(d_u−1)+Σ_{G_g(v)=j}(e_v−1)−m_g(i,j)+m_g(i−1,j−1)`。**全c≤min N_gでr点の元3軸接空間全射**。元の第一摂動εによる式を第二摂動δで連動させる。重複評価に対応する4つの元方程式から `δ²(αβ'−βα') L_(i+1,j+1)(z_t)=0`、係数は同一の共通変数系で非零多項式積により選択可。δ=0の先頭係数に対しN_g個の相異なるVandermonde評価が得られ、全消去。δ,εとも有理数の非零特殊化が存在。
- 同一サイズ A,B≥2 のk≥2群では `a=kA,b=kB,r=k(k−1)AB,c≤(k−1)(k(A+B)−2)`。最大幅で期待ランクと一致。δ=0で各欠損セル (k−1)(k−2) 次元不足、四式消去がこの重複を全て解消する。
- 非均一サイズ：各異なる種類の個数t_hが他の種類の面積A_gB_gの倍数なら、全循環シフト対を均等に配分し `N_g=2+(r−a)/A_g+(r−b)/B_g`。従ってc≤min N_gで成立。例：任意t≥1で **grank(30t+12,30t+18,750t²+665t+139)=900t²+828t+180**（2×3を6t個、3×2を6t+6個、slack=36t+36）。またA,B≥2,AB|tならt個ずつ(A,B),(B,A)でN=t(A+B), r=N²−2tAB,c=(t(A+B)²/(AB)−2)(N−1)の完全次元系列。第一の厳密長方形系列は同じ2軸を均一な空き長方形へ分けるF036均一法やF035対角法と異なる項数を持つ。
- 必要条件も証明：このdisjoint-hole supportの一次摂動ではc>N_gならhole gの方程式数E_gが余核次元D_g未満。Σ A_g B_g N_g=r(a+b−2)なのでperfect形式では全hole予算が一致する必要がある。例えばa=5かつ全hole高さ≥2ではr≤3bゆえ(5,15,35), r50に本定理は適用不可。元予想の反例ではない。
- 実行済み：GF1009の元Jacobian4形式 (4,4,6) 96、(6,6,20)720、(6,9,26)1404、(8,8,42)2688 すべて全行階数。均一余核検査10件（8固有形式＋GF1013再検算2件）、12×12×110まで。非均一(12,12,77),r112は4個の472×472の元一次摂動余核行列すべて可逆、別逆順RREF一致（元11088行Jacobian直接計算とは区別）。厳密長方形系列t=1,2,3,5,10は写像・整数個数の検算。旧(5,15,35),(6,18,49)は全3軸順とcurve/random z、各3配置で試すも不足（原向き最高495/545,1026/1071）。1件初期z偶然特異は棄却・再生成。一般の一次摂動の不可能性は主張しない。
- ローカル成果 `FRIEDLAND_F036_GLOBAL_AUDIT.zip` SHA256 `a1da1282985db1d8f8f357e43ae093c226d0266bd9cd0fd079ab434813ab99ab`、10ファイル（manifest込み）、CRC/SHA256照合済。完全原稿 `FRIEDLAND_F036_GLOBAL_THEOREMS.md` SHA256 `539f6e4b81c2e52102a4b8cf8ed141d09aaa77f98f9a1d808e26e42a85d129d9`。コード3本・依存2本・実行ログ3本あり。Lean/lakeなし、新規Lean受理なし、公式PR変更なし。
- **残る全体問題：** 任意の期待ランクでdisjoint-hole supportが存在するわけではない。重なる空きセル・長方形を含む大域的構成、または一般の高次摂動を用いた全形式のrank証明を優先する。有限検算追加を完了と見なさない。


## 19. 2026-12-02 手動 F-037-global — 全支持配置の一次摂動障害と、障害を越える無限族の完全幅証明

**M（一般数学的障害・反復増分・全幅の証明）＋C（実係数有限証明書）、Lean P、元予想O。** [証明](friedland-research/F037_GLOBAL_OBSTRUCTION_AND_GROWTH_20261202.md)、commit `0cfd9891d561cbcf9aace0d5e314c83b42c63871`、blob `09d3df66246587e66d54a23c52e2144a2358938f`（読戻し確認）。F031/F034の未形式化局所一般定理には依存しない。文献上の新規性は主張しない。
- F035の**指定された一次摂動方程式系**について、任意のr点座標格子支持と列占有次数e_jに対し、核次元 ≥ max(0,Σ_j G(e_j)), G(e)=max(ac−r−(a+c−2)e,−e(e−1))。列集合Jへ双対残余の支持を制限し、作用可能な同一行ペア方程式と同一列ペア方程式の数を比較する。3≤a≤c,c≤r≤2c−aではGが離散凸なので、列次数均衡時が最小。**(5,15,35),r50では全格子支持で核≥50、(6,18,49),r75では全格子支持で核≥45**（短い2軸の向き）。係数変更・支持変更のみでは解消不可。この指定方程式系の障害であり、別軸や高次摂動や元予想の反例ではない。無限族(5,3t,6t+5),t≥3では核≥4t²−10t、(6,18+66k,49+150k),k≥0では核≥(3+11k)(15+125k)。前回の有限失敗例を一般の証明で説明した。
- 各点ラベルの評価方程式は、空きセルと利用可能な行列端点のマッチングで最大階数を計算できる（固定ラベルの一般係数）。全残余行列に対するセル→セル/ラベル→方程式の容量付き最大フローはrankの上界（Cauchy–Binet）。試行支持で475/545,495/545,1026/1071の上界。全支持の上記代数障害とは区別。フロー飽和が十分との主張なし。
- **別の大域的証明：** m個の標識点の中央因子をe_sとする局所双対は ⊕_s N_s ⊕ U^(b−m)（UはH(x_s,z_s)=0全s、N_sはその点で両方向変分も消す）。同じ標識因子を固定し、基底局所問題(a,b0,n;r0,m)を全射とし、新しいp列でq個のzero-third dummyの評価 U^p→(C^n*)^q が単射なら、全l≥0で(a,b0+pl,n;r0+ql,m)を全射とする。旧列は基底で消え、新列は増分で消えることを反復。全体の各ブロックの非零小行列式を共通変数上の積とし、互いに素な標識点割当を同時達成。固定有限開始・増分証明書による真の無限幅証明。
- GF1009で3組の基底＋増分を同じ標識係数で直接検証： (a,n,m,b0,r0;p,q)=(5,6,20,30,40;6,10),(5,9,30,36,50;6,10),(6,6,25,50,75;6,11)。元基底Jacobian 900×1640 rank900、1620×2500 rank1620、1800×4650 rank1800。増分の元方程式行列は180,270,216次の正方行列で全階数。縮約基底120,180,300次＋増分60,90,66次も全階数。同一literal係数でGF1013の縮約6件も全階数。小例(5,6,18;r20),(5,9,24;r30)は元Jacobian540×580,1080×1140全階数。全試行attempt1。
- **元のテンソル全体の結論：** 全t≥2で grank_C(5,3t,6t+6)=10t（偶数t≥4は幅6/20標識、奇数t≥5は幅9/30標識を1個と幅6/20標識、t2,3は実証明書）。全k≥0で grank_C(6,18+66k,50+150k)=75+275k（幅6/25標識、25k回増分）。期待階数は両方で整数に一致。完全次元端点c0からδ幅を落として(d+1)δ<D0 (d=ab−r,D0=a+b+c0−2)なら同じrの証明。Aのδ上限floor((9t+8)/(5t+1)),Bのδ上限floor((71+216k)/(34+121k))。**前回失敗の2形式 (5,15,35),(6,18,49) をそれぞれ50,75項で数学的に解決し、無限族に拡張。** 全形式の結論ではない。
- 実行済みローカルファイル `FRIEDLAND_F037_GLOBAL_PROOF.zip` SHA256 `5b1b1840a0a5586a185a6f034456539dd836833cbe612b21f84f9aa4682c58fe`、8ファイル、ZIP CRC/全マニフェストSHA256照合済。完全原稿 `FRIEDLAND_F037_GLOBAL_OBSTRUCTION_AND_GROWTH.md` SHA256 `61bd7859ff9fd8863d32886f2102646cf477c433e7e24a6689383b1a27ced104`。実行 `python friedland_f037_extension.py --full` と `python friedland_f037_small_and_independent.py` (NumPy+Numba)。literal係数JSON・ログ・ハッシュは証明ノートと添付ZIP。Lean/lake未実行、公式PR変更なし。今後は増分開始条件を個別に列挙するだけでなく、任意の比率・任意の丸めを扱う共通構成の証明が必要。


## 20. 2026-12-02 手動 F-038-global — ユークリッド最適増分と2標識帯の全次元証明

**M（一般数学定理）＋C（厳密回帰検算）、Lean P、元予想O。** [証明](friedland-research/F038_EUCLIDEAN_INCREMENT_TWO_BANDS_20261202.md)、commit `a4ba752f18e247b713ab46cfc89272da4c454ff7`、blob `726f9ad12cbeffb0242d55d9e753ef0e4b32944b`。F031/F034の未形式化局所定理を仮定しない。
- 任意d=an−m≥n, g=gcd(d,n), p=n/g,Q=d/gに対し、総重みd、各組の重みn、各項p回出現、組数Qの整数配分をユークリッド算法で構成。重み数F(d,n)は商の和。F≤a（または別の有効なa項以下の配分）のとき、行別Vandermonde共変ベクトル空間と実際のmarked/dummy rank-one因子で、元の混合正方行列mp+nQ=anpの全射を証明。基底と増分の共通標識因子は非零小行列式の積により同時選択可能。よって基底があればp列/Q点の最適増分を任意回繰り返せる。
- 全n≥3,a≥n+1、h=0,1、m=(a−1)(n−1)+1−h,B0=m+h,R0=m+haの局所標識問題を、**有限探索なしで**証明。格子mark x_ij=e_i+j e0,z_ij=f_j+i^j f0のN_sを明示。h0では原点markで全て消去。h1では余核各1次元、a個のdummy (e_l,v_*+Σ_{s:i(s)=l}v_s,0)を置き、巡回割当i(s)=1+((u−1+v) mod(a−1))。各行のn−1個の未知数を差Vandermonde行列で消去。a−1≥nが必要。これにより基底・増分の双方に一様な存在証明。
- **元全テンソル：** 全n≥3,a≥n+1,b≥a,n|b、h=0,1、m上記、d=an−mでc=m(a+b−2)/dが整数なら grank_C(a,b,c)=mb/n。F(d,n)≤aの算術証明、d(c−B0)=n(r−R0)で最適増分に一致し、b/n個の幅nブロックを共通非零多項式で結合。特に全奇数n≥3,L≥2の(a,b,c)=(n+1,nL,(n−1)(n(L+1)−1)/2)でr=n(n−1)L。各形式はordered critical、等階数plateauも射影で成立。文献上の新規性は主張しない。
- 実行済み：1425整数配分、4602行予算。GF1009/1013で(a,n)5組、h0/1の元基底20行列と混合増分20行列、全階数。旧F037の3増分も両素数で全階数、(6,6,25)には短い6項配分(3,3,2,1,1,1)を明示。旧3増分の存在は有限探索不要になったが基底全てを置換したわけではない。全元Jacobian(5,9,18;r27)810/810,(6,10,28;r40)1680/1680。検証ZIP `FRIEDLAND_F038_GLOBAL_PROOF.zip` SHA256 `0626d9250870f6a06c9a219078c2ceb825e28b045c9fcbfe06e2fa8a7f47602d`、4ファイル、manifest/CRC一致。完全証明SHA256 `4b00fd3c007b4ed5289406de7c14a7b14e12127b0c5866dad8ca7c619670853b`、コード・ログハッシュは証明ノート参照。
- **残る課題：** 一般h≥2の基底と任意の比率・丸め。欠けた格子の単純な座標基底残差は変分で見えない場合があり、より一般の摂動・共通選択が必要。元予想全体の証明、Leanカーネル受理なし。公式PR・定期タスク変更なし。


## 21. 2026-12-02 手動 F-039-global — 増分丸めの完全な相互帰納と二軸成長

**M（数学的証明）＋C（厳密有限検算）、Lean P、元予想O。** [F-039証明](friedland-research/F039_ROUNDED_PACKING_TWO_AXIS_GROWTH_20261202.md)、commit `cdafff37ed40f7fc0820c06db90971b87eddbab1`、blob `84f619d105bb7e24b1e68451bdf3537843df77f1` 読戻し確認。F038の明示h0=0,1基底を用いる。文献上の新規性は主張しない。
- 任意d≥n≥1,q≥p≥1で、dp≤nqなら総重みd、各要素p回出現、q組、各組重み≤n、重み数≤ユークリッド商和E(d,n)の配分が存在。dp≥nqなら同じく各組重み≥n。d=kn+sの非自明ケースでk−1個の重みnを除き、(n+s,s,t,q') (q'=q−(k−1)p,t=q'−p) の逆向き問題へ帰納し補集合を取る。上下の相互帰納で任意幅・端数を証明。
- d=an−m≥n,E(d,n)≤aなら任意p≥1,q≥0の真の混合行列が達成可能な最大rank min(anp,mp+nq)。各行のVandermonde空間をp個の出現時点で独立に補間し、各組の加算写像を単射/全射にする。q<pは重みnの1行を使う。**任意増分pにq=ceil(dp/n)項で足りる。** 任意の既存固定標識に対する主張ではなく、基底と増分のrank-open条件の積で共通標識を選ぶ。
- n≥3,A0≥n+1,h0=0,1,m=(A0−1)(n−1)+1−h0,B0=m+h0,R0=m+h0 A0,d0=A0 n−m。F038基底から任意B≥B0に R_B=R0+ceil(d0(B−B0)/n) 項で局所全射。さらにA=A0+Pを任意に増やすと、d'=Bn−mの行予算E(d',n)≤Bが成立し、Q=ceil(P(Bn−m)/n) dummyで新第一座標を全射化。両軸増加で合計R_B+Q。n|Pmなら正確なceil(((An−m)B−m(A−2))/n)に一致、それ以外は最大1項の上乗せ。b=nL,c≥B0,r≥mLかつr≥R_c+Qなら元3軸全射を共通非零多項式により結合。期待rと一致する場合は一般階数も一致。
- **全端数幅族**：n+1≤A≤(n−1)^2、b=nL≥A、A0=A,h0=0,1でc=floor(m(A+b−2)/d0),r=mL。d0²≤An²より完全次元端点の端数を落としても期待ceilがrのまま。従って端点が整数でなくても成立。**h無界族**：n≥4,2≤q≤n−1,L≥n、A=n−1+q,b=nL,c*= (n−1)(A+b−2)/q,c=floor(c*)。c*整数またはq²≤Aならgrank(A,b,c)=n(n−1)L。h=(q−2)(n−1)+1。任意hすべての証明ではない。
- 実行：48,000厳密配分、GF1009/1013の各98件（計196）の元混合行列全最大階数、118,332整数幅検査（114,932端点非整数）、2,110完全次元・1,596十分な丸め条件算術検査（重複あり）。(6,12,16),(7,15,26)の元基底/増分/組上げ各2素数で4件完了、元全体(6,12,16) GF1009 1152×1224 rank1152。追加の大きな(10,36,44)は200秒制限で中断、成功主張なし。既定検証から除外し--largeを任意に指定。ZIP `FRIEDLAND_F039_PROOF.zip` SHA256 `4be298149e1ca065e4bc23f5f85430c18dace3b9e16c18d948a0aefb5159c5cd`、CRC/マニフェスト成功。完全原稿SHA256 `44d46c554810fcd6e8fe4e3e5d6c8132053e834c7dec2f5840cb730b16992bb8`。コードとログのハッシュは原稿参照。Lean/lakeなし、公式PR変更なし。
- **残る核心**：任意mは小さいA0のh0=0,1基底から到達可能とは限らない。両方のceilが1項余る場合、分割予算が不足する場合、E(d,n)>aの一般構成を解決する必要がある。元予想全形式とLean未完。


## 22. 2026-12-02 手動 F-040-global — 共有dummyによる二軸丸めの厳密解消と過剰標識障害

**M（数学的証明）＋C（厳密有限回帰検算）、Lean P、元予想O。** [F040証明](friedland-research/F040_SHARED_ROUNDING_OVERMARK_OBSTRUCTION_20261202.md)、commit `bc7f633ead673f697f8a10bf9e4c81c8de84b3e3`、blob `c7a33b61ed066e305805e2fd95616e043d2a328e` 読戻し確認。joint growthはF039に依存しない。過剰標識の最大階数公式の達成にはF038/F039を用いる。文献上の新規性を主張しない。
- 旧A×B×nのm標識・R0項の全射を仮定し、a0=min(A,B), d=a0*n−m=kn+s≥n,0≤s<n、s>0なら k−1+(n+s)/gcd(n,s)≤a0 とする。任意P,Q≥0で **(A+P)×(B+Q)×n** がR0+PQ+ceil((Q(An−m)+P(Bn−m))/n)項で全射。2軸の増加を分けてceilする場合の1項過剰をこの条件下で完全に除去。共通重みlistをk−1個のnと(n+s)/g個のg (g=gcd(n,s))で作り、長い旧軸はn重みを追加。各項を新軸幅回繰返し、循環列をn/g個ずつ切るため最後だけ部分group。両残余が正で和≤nなら最後の2groupの共通g項集合を互いに素に選ぶ。Vandermonde評価の残余像は交差0。最終2dummyを1つの実rank-one pair (xH+xV,yH+yV,0)に合成し、交差項は既に張った旧coreと新cornerに限られる。共通標識変数におけるbaseとjoint stripの非零minor積で同時達成。s=0はn重みのみ。任意mのbase存在までは仮定。
- **元全テンソルの無限族：** 全t≥0で grank_C(7,15+30t,22+33t)=55+110t。旧6×11×3,m=R0=11のgrid+origin明示base、P=1,Q=11+33t,dA=7,dB=22、両余りは2,1、行条件5≤6。幅3ブロック5+10t個へ11標識ずつ割当、共通非零多項式で同時全射。完全次元恒等式を満たす。**同じ開始・分割の別々のceilでは56+110t項、共有では55+110t項。** 他の全構成で失敗するとの主張なし。
- **過剰標識領域の厳密最大階数：** a≥n+1,n≥3,B≥m≥m0=(a−1)(n−1)+1,R≥m,d=max(0,an−m),q=R−m なら真のmarked tangent最大rank=anB−max(0,d(B−m)−min(n,d)q)。独立中軸標識でN_s=0 generic（各sを含むgrid+origin m0部分集合で証明、非零minor積）、Uの次元d、残余U^(B−m)。d≥nではd≤a+n−2からE(d,n)≤aを証明してF039の混合行列最大階数を適用。d<nではUを1行d次元空間とする特殊化で評価を単射化しmin(q,B−m)列処理。generic rank-open交差で達成と上界両方。特にm0<m≤an−nの完全次元局所予算では **必ず余核m(m−m0)>0**。従来の期待次元式を全mに一般化することは偽。
- F037の既証明族 (5,3t,6t+6),r=10t,t≥2 について、旧幅3の互いに素な分割は各幅3blockで10標識が必要、合計から必ず10標識ずつ。m0=9,d=5で最大でも余核10が全tで残る。より広い6/9幅を使ったF037は矛盾しない。全形式を閉じるにはmの局所条件を列挙するだけでは不十分。また別のmixed-mapでm≤nならexact max rank=(n−m)min(q,ap)+m[p+min(q,(a−1)p)]（独立z標識のslice別rank）。(a,n,m,p,q)=(3,4,2,4,10)で44/48。Euclidean row-budgetを無条件に消すことも不可（通常のm≥nの領域外の例）。
- **実行済み検算**：23790整数配分、うち6520共有。GF1009/1013の6形式×2＝12個の実Jacobian strip制限全行階数、6×11×3 base各198/198、1001整数恒等式、7×15×22の全5ブロック各462/462（GF101、同一因子）、元全Jacobian **2310×2420 rank2310**。過剰標識138個の元Jacobian検証、両素数で全て厳密最大rank、F037の幅3 t2,3,5は260/270,350/360,530/540。NumPy2.3.5,Numba0.65.1の整数剰余消去。全証明は有限検算の外挿ではない。ZIP `FRIEDLAND_F040_PROOF.zip` SHA256 `4755c7882d049fe9513c1abaea86ea744b3e1bd916230fdee7884d54c4fae334`、7 entries、CRC/manifest成功。完全原稿 `FRIEDLAND_F040_SHARED_ROUNDING.md` SHA256 `55842533e45755c49d1ca158fd65075c6ba32e4938b5538951027d31f5403e5a`。コード・ログハッシュは証明ノートに記載。Leanなし・新規受理なし・公式PR/定期タスク変更なし。
- **残る核心**：任意m<m0の開始条件、joint row-budgetを緩める構成、共有/重複標識の全体結合と全critical形式を覆う証明。過剰標識最大階数の障害を明示したので、誤ったuniversal local formulaから完全証明を主張しない。元予想未解決。


## 23. 2026-12-02 手動 F-041-global — 小さい共通整数配分で全F038基底の二軸丸めを解消

**M（数学的証明）＋C（厳密有限回帰検算）、Lean P、元予想O。** [F041証明](friedland-research/F041_SMALLER_COMMON_PACKING_20261202.md)、commit `860fc0e36d596da0b83dfab84ccb8affc1923b95`、blob `51ba1ef153989ee63656326f7664465bbd458223`（読戻し確認）。F040の共有dummy原理を拡張、F038のh0=0,1基底を利用。文献上の新規性は主張しない。
- 旧A×B×nのm標識R0項の全域性を仮定し、a0=min(A,B),d=a0*n−m=kn+s≥n,0≤s<n。s=0またはs>0で **k+n/gcd(n,s)≤a0** なら全P,Q≥0に対し(A+P)×(B+Q)×nがR0+PQ+ceil((Q(An−m)+P(Bn−m))/n)項で全域。旧F040の行予算k−1+(n+s)/gcd(n,s)を改善。s>0ではceil(m/n)≥n/gcd(n,m)と同値、m≥n(n−1)+1なら自動（d≥nは残る）。
- 共通重みlistはk−1個のn、1個の重みs、K=n/g個のg（g=gcd(n,s),j=s/g）。幅LでjL=Kf+rhoとし、f個の全small group、任意rho個のsmall itemの最終部分group、L個のheavy groupを使う。small item iのheavy group出現数L−f−1_{i in partial}は0..L、合計(K−j)Lなので連続循環割当で各heavy groupにK−j個、全重みn。最終部分集合任意。両端数が正で和≤nなら互いに素なsmall部分集合を選び、Vandermonde像の交差0を用いて2dummyを1つの真のrank-one pairに合成。交差項は旧coreと新cornerに限る。共通marked変数上のbase/strip非零minor積により同時達成。
- **F038基底すべてに適用**：n≥3,A_*≥n+1,h=0,1,m=(A_*−1)(n−1)+1−h,B_*=m+h,R_*=m+hA_*。d=A_*+n−2+h、k=1の例外A_*=n+1,h0=0ではd=2n−1、k+K=n+1で成立（旧F040は不成立）。k≥2も一般算術で条件成立。従って任意A≥A_*,B≥B_*のmarked tangent全域最小項数が **ceil((nAB−m(A+B−2))/n)**（必要性は次元下界）。F039の最大1項の二重丸めを全F038基底の成長範囲で解消。任意mの基底を証明したわけではない。
- 大域的混合幅十分条件：b=Σ n_i,n_i≥3、各A_{*,i}≥n_i+1,h_i∈{0,1},m_i=(A_{*,i}−1)(n_i−1)+1−h_i。a≥A_{*,i},c≥m_i+h_i,Σm_i≤r、各 n_i*r+m_i(a+c−2)≥acn_i なら期待r項の元3軸全域性。全ブロック共通係数を非零多項式積で選ぶ。全形式で分割が存在するとは未証明。
- **旧joint row条件を越える無限族**：n≥4,1≤P≤n−3,K0≥1、m=n(n−1)+1,a=n+1+P,D=n(P+2)−1,T=nK0+1−P,b=DT−a+2,c=mT,r=mb/n。ordered critical,完全次元、n|b。幅PとQ=c−mの両余りn−P,Pで共有により同じ基底から1項節約、旧行条件2n−1>n+1。さらに全t≥0で grank_C(7,15+10t,30+15t)=63+42t、旧別々ceilは64+42t。前述と同様の基底と共有構成。過去他方法との重複はあり得る。
- **今回実行済み検算**：56,480整数配分、17,841共有、9,960旧予算不成立、5,626全旧基底の予算算術、13,968完全次元族の算術。GF1009/1013で各6元strip制限行列、各3元grid基底行列全行階数。7×15×30,r63の共通係数による3ブロック各rank1050、元全3150×3276 rank3150 GF1013を実行確認。検算は外挿でない。F041コードはF040のJacobian/整数消去を再利用、配分は独立新実装。ZIP `FRIEDLAND_F041_PROOF.zip` SHA256 `a60c42f66543385689d837573ddf83e03bcaeea63c0bef3f7dd3655b31d4e3e2`、6 entries、CRC/manifest一致。完全原稿SHA256 `1801e9db2a0adf49febd124ff6037d3c715a0e704aa149a144a14e93d04f5269`、再現コード/ログのハッシュは証明ノート参照。Lean/lakeなし、新規受理なし、公式PR/定期タスク未変更。
- 残存：任意mの開始条件と重複標識の全体結合。例えば幅5,a=8,m=22は今回の行予算を満たすがm≡2 mod4でF038基底の成長条件からは得られない。完全次元(8,30,44;r132)をこの特定の幅5方式で証明するためにはこのmの基底が必要（他方式での成立・未成立は主張しない）。元予想未解決。


## 24. 2026-12-02 手動 F-042-global — 全形式の余核幾何・正確なGale同値・一様な構成上界

**M（任意次元の数学的証明）＋C（厳密有限回帰検算）、Lean P、元予想O。** [F042証明](friedland-research/F042_GLOBAL_ANNIHILATOR_GEOMETRY_20261202.md)、commit `3082cc27e234c94655fe72b2ef46cde299cd2d2a`、blob `3de8476223e923a028bb01ec9267b23bca768bd3` 読戻し確認。原論文 arXiv:0805.3777 と現行 FormalConjectures.Arxiv.«0805.3777».TensorRank.isGenericRank_of_le_critical の対象を再照合。§1–4は先行標識定理に依存しない。§5–6のみF031/F034の紙上証明に依存（Lean未受理）。文献上の新規性・最適性は主張しない。
- **全形式の正確なGale同値**：c≤r≤ab、一般位置のrank-one pair span S、V=S^⊥ (d=ab−r)、N_i={M∈V:M(x_i,−)=M(−,y_i)=0}。Zの列z_iがC^cを張り、Gの行がker Zの基底 (h=r−c)。元3軸接空間の双対余核 ≅ ker Φ、Φ:⊕N_i→V^h, (M_i)↦(Σ_i G_ji M_i)_j。H(z_i)=M_iとker Zでの因子分解による双方向の厳密証明。critical期待rではq=d−s,s=a+b−2、Φ列rq・行hd、差hd−rq=r(s+c)−abc。一般Gは実際のZから実現可能。独立な任意部分空間に置き換えていない。
- **全部分集合の厳密intersection dimension/min-rank profile**：任意I,k=|I|,u=(a−k)_+,v=(b−k)_+,t=r−kに対し一般位置で dim ∩_{i∈I}N_i=max(0,uv−t)。uv>tならその非零行列の最小rankは min{ℓ∈[1,min(u,v)]:ℓ(u+v−ℓ)>t}。商空間の残りrank-one評価は座標特殊化で最大独立、projective rank≤ℓ determinantal variety 次元ℓ(u+v−ℓ)−1とt個の独立評価incidenceで低rankを排除し、逆向きはprojective dimension theorem。全有限部分集合・階数の非空Zariski開条件は同時成立。有限体でのmin-rank公式を主張しない。
- **任意critical期待rの全平坦化rank1障害を無条件排除**：任意軸置換(u,v,w)、p=r−w+1とするとrank1 dual H=M⊗ℓはp個のN_iの共通部分にMを含む。h_w=r−w,s_w=u+v−2,δ=uv−s_w−w、h_w≥wδ/(s_w+w)。p<min(u,v)の時 w(s_w−h_w−1)≥s_w よりδ−h_w(s_w−h_w)≤0、従ってintersection=0。全3軸rank≥2（例外形式でも成立）。N_iのmin-rank ρを用いてHのflattening rank α,β≥ρ、α=ρならr−w+γ≤u−ρ (γ=第三flattening rank)、βも同様。a≤b≤c≤2aなら全flattening rank≥floor((1−sqrt(3)/2)(a−1))+1。高rank余核は未排除。
- **全subset次元条件だけでは不十分**：商Q=(A⊗B)/S、U_i=rank-one行列接空間の商像、D(k)=dim∩N_i。必要条件 cD(k)≤(r−k)min(s,D(k)) は全critical期待rで成立。k≥r−c+1ならD=0、残りはD≤sで自明またはD=d−k(s+1−k)>sとcd≤rsで証明。既知欠損(3,3,3;r4)でも全成立。部分集合の次元条件を列挙しても非欠損性は従わない。大域研究対象Y_k=列M_i∈N_i、rank k のd×r行列のrowspace集合⊂Gr(k,r)。dim closure(Y_k)<khを全1≤k≤cで示せば一般Gが全て避ける（incidence、十分条件であり必要とは未主張）。Y1は支持≤hの座標空間のみ、rank1を閉じた。高rank層のdim制御未解決。
- **F034依存の強化**：q>0,K0=min(a,floor(d/q))≥3なら任意K0個以下のN_iは直和。j≥3のgroupにj−1第三幅、j標識、r−j zero-third、予算jq≤dにF034最大rankを適用、唯一の第三因子関係の係数は非零、Gale関係で直和。2個の場合d≤1.5s≤2s−2でintersection0。全generic配置の非零Hは第三flattening rank≥K0（活動列≥h+rankなので低rankと矛盾）、特にq=1,2では≥a。全q非欠損を証明したわけではない。
- **全critical形式に通用する構成上界（F034依存）**：C=c+(c mod2), B=(a−1)(b−1),s=a+b−2,R=ceil(abC/(s+C)),D=ab−R,w=floor(as/D),L=ceil(C/w), Rplus=min(B+1,R+ceil((L−1)s/(s+C)))。grank_C(a,b,c)≤Rplus。2≤w≤a,2L≤C≤wLのためL個の幅n_i∈[2,w]に分割、m_i=ceil(n_i(ab−Rplus)/s)≤a、sum m_i≤Rplusを算術証明しF034共通変数minor積で全域、C→c射影。B+1上限は既知境界。すべての形式に対する数学的上界であり期待rとの差が常に0とは未証明。文献上の改善・最適性は主張しない。
- **実行検算**：Python3.13.5/NumPy2.3.5による独立整数剰余消去。232,990整数形式(3≤a≤25,a≤b≤45,b≤c≤B)、3,993,030 quotient予算、698,970全軸rank1除外算術、205,918実整数分割（他は境界上限）。7形式×GF101/103の14元JとGale Φを独立再構成して核次元一致、670部分集合intersection次元検算。(3,3,3),(3,5,5)は両体でcorank1、その他5形式全域。有限欠損だけからC欠損とは推論しない。検算は一般証明の外挿ではない。ZIP `FRIEDLAND_F042_GLOBAL_RESEARCH.zip` SHA256 `07aba5aa81d40f8480de903d812cbaa8e009c1e1d4d202468a9dacc2937f5c7f`、4 files、CRC/manifest成功。完全原稿SHA256 `21b072f85ffecad70c7022d7b45221d1f900b22b122827c4054b8ade7081e8fa`、独立コード/実ログSHAは証明ノート参照。Lean/lakeなし、新規正式受理なし、公式PR・定期タスク未変更。
- **次の核心**：一般の高rank Y_k のincidenceを制御するか、任意critical形式で実際のΦ全列階数を構成する。局所条件や有限例の追加を原予想の完了として数えない。


## 25. 2026-12-02 手動 F-043-global — 微分剛性・高次Schur階数増加（前回429の復旧）

**M+C、Lean P、元予想O。** [F043証明](friedland-research/F043_DIFFERENTIAL_RIGIDITY_AND_HIGH_RANK_20261202.md)、commit `ad0c02d3d07b3a90940951ccee93adc866f97d5c`、blob `6183e0742f36bc839e54329dc695c6b51418063d` 今回読み戻し確認。前回保存成功したが台帳追記が429だったためここで補完。§1–3の数学定理はF034に依存しない。任意的bridge screenのみF031/F034依存。
- 一般最大rankでH∈ker J^T,v∈ker JについてH^T(dJ[xi])v=0。全点Hessian共通核の次元≥η=D+f(r−1)−f(r)（射影接空間D−1、D=a+b+c−2）。r≥max(a,b,c), r≤min(ab,ac,bc)かつ非全域ならrank増分≥1+2maxρ_i、ρ_i=各向き標識収縮の最小非零rank。従って前段不足≤1+2maxρ_iなら最終項で全域。前段rankを条件とする。
- 任意のfactor直線摂動J(t)=J0+tJ1+t²J2。初期rank R,pivot A0、左右核L,K。S1=L^T J1 K、S2=L^T J2 K−(L^T J1[:,C])A0^(-1)(J1[P,:]K)。S1の左右核L1,K1に対しrank J(t)≥R+rank S1+rank(L1^T S2 K1)。F035一次式とcomplete projected derivativeはmissing incident vectors独立なら一致。高次Schurは有限valuationで検出可能だが二次十分性は未証明。
- 3軸flattening rank k_iの同時incidence必要条件：P=k1k2k3+Σ k_i(a_i−k_i)−1 ≥ max_i[2rρ_i−(a_i−k_i)max(0,2ρ_i−k_i−min(k_i,λ_i))]。λ_i=未標識V_iの最小非零rank。任意形式の高rank候補を制約。全rank層未排除。
- GF101/103の12微分検算、8二次Schur検算（5×8×20:636+158+6=800、5×9×21:751+188+6=945、5×10×25:990+239+21=1250、3×5×5:63+10+1=74/75、双方の素数）。57,292候補rank triple中19,868除外、F042基本条件通過25,774中2,148追加除外（解決形式数ではない）。8,131形式でF034からの最終項bridge検査、89成立だが旧F034十分条件を越える形式0。ZIP `FRIEDLAND_F043_GLOBAL_RESEARCH.zip` SHA256 `7e29f91576efb1a9710c6c4172d35fde93ccfe91ed89f719f5f917b18755ba0f`、10 files、CRC/manifest成功。完全原稿SHA256 `5ef43049278cda696eeb37fe07c8ae4c858e5771256ecc2b3c9b2680b8957caf`。詳細な実行コード・ログhashはF043原稿。Leanなし、公式PR変更なし。高rank余核全排除・全形式の証明未完。


## 26. 2026-12-02 手動 F-044-global — 全標識数の一般normal span・Gale核の真部分空間条件

**M（一般数学証明）＋C（厳密回帰検算）、Lean P、元予想O。** [F044証明](friedland-research/F044_GALE_RIGIDITY_UNIFORM_NORMAL_SPAN_20261202.md)、commit `f1cab3dcb97b3cec806996b1523360e50640106b`、blob `ca2059efed80dc8993d9e2de698909d7ff9e3ea5`（読戻し確認）。F031/F034の未形式化局所定理に依存しない。文献および先行境界帯証明との重複はあり得る。
- 全Gale写像の微分剛性：一般最大rankでH=(M_i)∈ker Φ_G, L=(L_j)∈ker Φ_G^Tなら、G_jiを独立に微分して全i,jでL_j(M_i)=0。W=span_i π_i(ker Φ_G)に対しW^h⊂im Φ_G、ker Φ_G^T⊂(W^⊥)^h。hd≥rqで核が非零ならW⊊V。任意の特殊階数不足点で成立とは主張しない。
- **全a,b≥4のq=1 normal-line一様独立性**：r=B=(a−1)(b−1),d=a+b−1。格子 x_ij=e_i+α_ij e0,y_ij=f_j+β_ij f0、border normal vector n_ij=(1,−α列j,−β行i)、初期rank1+min(a−1,b−2)+min(b−1,a−2)。行iのxをεα_pj e_pで摂動し、二行cycle γ (Σγ=0) の微分はU=0,V=diag(β_i−β_p)Sγ、S_kj=(α_pj−α_pk)^2/(α_ij−α_ik),diag0。節点対の接近でεSが可逆2×2反対称ブロックへ退化、全サイズでS|1^⊥単射。長方形はβ差空間との和で欠損全充足（偶数サイズで第三β行利用）、正方形は一列y摂動と組み合わせ独立な2方向を供給。actual N_iの有理正規化と一次pivot eliminationでΣN_i=V。ラベル対称性による各d部分集合の非零minor開集合の交差で**任意d個独立**。特定特殊係数の全部分集合独立は主張しない。
- q=1の全hでrank Φ=min(r,hd)（独立なd以下の群とG座標特殊化）。従って全1≤c≤rにおいてr項の元接空間rank=min(abc,r(a+b+c−2))、c≤r−ceil(r/(a+b−1))で全域。期待rと一致する帯でFriedland成立。既存F013/F023等と重複し得る、新規全原命題解決数とはしない。
- **全a,b≥4,3≤r≤(a−1)(b−1)のnormal span**：ΣN_i=Vをすべてのqで証明。T=(a−2)(b−2)+2,d1=a+b−1。r≤Tなら任意3個がVを張る。3対を座標対にしてV0の許容セルは3つのrow/col消去空間の和、二者交差次元(a−2)(b−2)−1。残るr−3 scalar evaluationsを各交差で全射に取り、各summandのL値を交差を通じて移すgluingでker Lの和を証明。r≥d1ならB点へgeneric延長、V1のq1直線を任意d1個選び全V1、各N_iはV/V1にも全射なので任意d1個で全V。T≥d1−1ゆえ全rを覆う。
- **一般の残存Gale核の厳密制約**：hd≥rqかつ非零核なら各π_iの一般次元ellは対称性により共通。全N_iの和VとW⊊Vから必ず1≤ell≤q−1（各射影は非零真部分空間）。δ=dim ker Φ,σ=hd−rq,k=3 (r≤T)またはd1。δ≤r ell かつ σ+δ≤h codim W≤hk(q−ell)。q1は矛盾、q≥2の全排除は未証明。さらに1≤h≤floor(r/k)でGをk個以上の群に分け全Φ surjective、c=r−hで元subabundant rank=rD。特に全rのh=1,c=r−1。局所rank条件の追加ではなく全rの和空間構造。
- **実行済み**：NumPy2.3.5 exact GF1009/1013。9形式×2の18 line-span/derivative（全two-row cycle基底で実微分式一致、初回受理eps1でd達成）、元全Jacobian4形式×2=8（4×4×7:112,4×5×10:200,5×5×14:350,5×6×18:540）。一般N_iの25形式×2=50、各2group計100のspanチェック。既知例外3×3×3,3×5×5の4 Gale sampleで全左右成分直交、W次元3/5,3/8。特殊係数のgreedy群分け失敗（4×8 16/21等）を保存；generic独立性は別の数学証明。ZIP `FRIEDLAND_F044_GLOBAL_RESEARCH.zip` SHA256 `95e25147bac67e2ab67dddef640bdd404af46a809b9162ecf7f5b88aeed6e43a`、6 files、CRC/manifest確認。完全原稿 `F044/THEOREM.md` SHA256 `d28c54e6ebdaa98cf13c69b59fc8d40bee1bed11287e4e684d9462d1dd487d65`。コード・ログhashは証明ノート。Lean/lakeなし、公式PR・定期タスク変更なし。
- **次の核心**：q≥2の一般真部分空間射影patternを排除する理論。全normal spanだけで完全証明とはならない。11/25のBuczyński–Michałek arXiv:2611.34052は最大rankの漸近式であってFriedlandの厳密ceilingではない。元予想未解決。


## 27. 2026-12-02 手動 F-045-global — 構造的相殺の障害・左右Gale核・全形式の符号化同値

**M（数学的証明）＋C（厳密有限検算）、Lean P、元予想O。** [F045証明](friedland-research/F045_STRUCTURAL_OBSTRUCTIONS_TWO_SIDED_GALE_CODE_20261202.md)、commit `3b55909a996e1b81366625aa0b62542c9903f7ea`, blob `39eca349203be5f554b890790b16b820206dd5c0`（読戻し確認）。実normalの結論はF042/F044に依存、追加強化のみF034依存。抽象反例・同期曲線障害・符号化同値は独立。文献上の新規性主張なし。
- **抽象的な全奇数d≥5反例**：generic symmetric A、N_i=span(e_i,Ae_i)、r=d,h=q=2。任意Iでsum rank=min(d,2|I|)、任意WでΣ dim(W∩N_i)≤2dim W、generic hyperplane sectionの任意d−1本独立を同時に証明するが、正規化G=(1,t)の行列[I A;T AT]はodd skew commutator AT−TAによりrank2d−1。Hall全Wの証明はWに全N_iが入るF、座標lineのE0、他のline Uへ分けてE座標商を取り、generic symmetric principal blockへの任意diagonal perturbationのrank下界（determinantal codim>u）、小さいu=1,3は外部行/列で処理。kernel component span Wはgeneric d−2（weighted cycle Laplacian特殊化）、left component span dim2。片側A_ijだけ変えるとcofactor非零によりfull rank。**実Segre normalの反例ではない**が、全subset rank・全Hall・hyperplane-line独立性のみでは抽象Gale単射性を保証できない。
- **全形式に対する同期曲線障害**：第一第二power-vector nodes (alpha_i,beta_i) に共通bidegree(u,v)の非零消滅多項式FがあるとH=FQで元corank≥max(0,(a−u)(b−v)c−r(a+b−u−v−1))。同じnodesならF=X−Y、corank≥(a−1)(b−1)c−r(a+b−3)。任意の第三因子に対して有効。**全4≤a≤b≤cの期待rでこの差は正**を一般算術証明。独立nodes、高次powerの別構成は排除しない。distinct nodes,r≥a+b−1なら全annihilatorがX−Y可除で二種類line interpolationへ厳密同値。
- **左右Gale kernelの一般定理**：Phi:⊕N_i→V^h、Psi:⊕N_i^⊥→(V*)^c、rowspace Z=ker G。kerPsi≅leftkerPhi、dimkerPsi=δ+σ,σ=hd−rq=hs−cq。generic label symmetryの各block射影次元ell,muとfull-spark propertyから **δ≤c ell、δ+σ≤h mu**（F044のr ellを改善）、欠損なら1≤ell≤q−1,1≤mu≤s−1。W,U component spansは直交、双方次元2以上d−2以下。F042のD(j)=dim common N、E(j)=normal sum下界によりw(ell)=max(2,max_j(E(j)−j(q−ell))),u(mu)=max(2,max_j(d−D(j)−j(s−mu)))、w+u≤d。全許容ell,muのmax min(c ell,h mu−σ)で新しいcorank上界。optional F034で3≤j≤aのE(j)=min(d,jq)。一般q≥2を全排除はしていない。
- **任意形式の実factor product-code同値**：X,Y,Zをfull-column-rank r×a,b,cとし各colspace C_X,C_Y,C_Z。H↦T_ijk=H(x_i,y_j,z_k)はそのtensor productと同型。元annihilator条件は少なくとも2添字が一致するentryの全消滅。corank J=dim[(C_X⊗C_Y⊗C_Z)∩E_dist]、E_distは全添字相異なるentry支持。任意critical形式の独立generic subspacesでの所定消失pattern回復が元予想と同値。3r²−2r個のentry条件を数えるだけでは不十分。関連Brakensiek–Gopi–Makam arXiv:2107.10822,2206.05256の二軸/special parity結果を三軸へ誤適用しない。一般回復定理は未証明。
- **実検算**：8抽象行列(GF101/103,d5,7,9,11)、5,432全subset rank、odd symmetric defectと片側摂動full、hyperplane section全deletion、cycle W rank確認。GF5の5例各42,176全部分空間を列挙、最初4例はHall失敗、5例目literal matrixで全条件成立かつrank9/10。同期curve 6形式×2の12元J、全下界成立（5×7×16 r22 rank374/560, corank186）。7形式×2の14元J/左右Gale/diagonal-line code一致、既知例外2形式はcorank1、他5形式full。4,308形式の整数上界はF044表示2不等式単独より4308改善、F034追加1266改善、**新規ゼロ上界0件**。旧生上界はambientを超える場合あり、最良既知上界との比較ではない。同期算術298,392形式、min gap1。ZIP `FRIEDLAND_F045_GLOBAL_RESEARCH.zip` SHA256 `e877dcc7fe9eae701985de9140c3174b1efe386c74dc587a93cc802f081c7ee1`、7 files、CRC/manifest一致。原稿SHA256 `831570781d64def9ac50b9872bc2eb94c634a98b9c21cf385471b4405ebfe2b0`。コード/log hashは証明ノート。Lean未実施、公式PR変更なし。
- **次の核心**：全形式のactual Segre normalに固有の相殺排除、または三軸generic product-codeの所定diagonal-line pattern回復。抽象的次元/Hall条件をいくら追加しても一般単射性は従わない。今回の証明から新規全原予想解決は主張しない。
