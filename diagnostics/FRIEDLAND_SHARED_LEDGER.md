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
