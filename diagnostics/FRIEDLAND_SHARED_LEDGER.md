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
