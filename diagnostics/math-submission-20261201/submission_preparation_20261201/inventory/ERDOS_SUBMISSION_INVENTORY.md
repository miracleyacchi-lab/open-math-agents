# 原 Erdős 1052 H2：未提出成果と提出候補の棚卸し

作成日：2026-12-01 UTC。対象は **原 H2 の研究系列**である。他の枝にある H2 / H4 は本表に混ぜない。

対象 ID：`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。

## 今回の追加確認（2026-12-01 JST）

以下の本体表は旧台帳の状態も保存している。現在の更新点は次の通り。

- **U14 の鎖の形式化が完成した。** [新 Lean パッケージ](../lean_new/README.md) の 7 モジュール・32 定理を今回 fresh build し、全定理の公理監査に合格した。正端点欠損からの明示上界、有限ブロックの `N < H*p₀`、任意整数倍率の無限素数鎖の極限存在・無理性、順序付き Euler 積の正の無理極限まで含む。[検証記録](../lean_new/verification/20261201T023927Z/verification.json)。元の森全体で `L 有界 ⇒ K 有界` は未解決。
- **旧 phase9 は全 282 ファイルを回収した。** 66 Lean ソースの全 SHA-256 が当時の検証記録と一致し、各 Git blob も一致した。[回収記録](../verification/phase9_full_source_recovery.json)。この回収自体が 66 本の今回再ビルドを意味するわけではない。
- **U02 の独立 213 行版を回収した。** [原稿](../source/five_source_prior/ERDOS1052_FIVE_SOURCE_LEAN_VERIFIED_20261129.md)、[実ソース](../source/five_source_prior/Erdos1052FiveSourceBound.lean)、[当時の検証](../source/five_source_prior/erdos1052_five_source_bound_verification.json)。commit `3151f77462fe51a63d836bc4ce7e47f1a7933cbf` の 7 ファイルで、原 H2 用の補助定理である。独立した catalog target の proof へはまだ対応しない。
- **その独立版も今回再検証に成功した。** 原ソースと元の監査 driver を変更せず、厳格設定で 9 個の公開定理の公理依存まで確認した。[今回の成功記録](../verification/five_source_recheck/20261201T021851Z/verification.json)。これは 5 進源付値の上界で、a 自体の絶対上界ではない。
- **R2 の修正版は完全な統合検証に合格した。** 現main `31c30ca6899c6dd1a66b267570edeed880b662a1` と実祖先を用いた通常の公式 `tools/check.sh` が exit0、`verdict=accepted`、標準3公理のみを返した。[最終判定](../verification/r2_integrated/attempt_03_bridge_fixed/verdict.json)、[実行記録](../verification/r2_integrated/attempt_03_bridge_fixed/run.json)。原 `3fcc99e` のbridgeには積の注釈の実エラーがあったため、1行を `P.prod (fun p : ℕ => p+1)` に直した。受理されたのは修正commit `1a2101e6b3a825c81fa03d9e12a48ce3e400ed95` / SHA256 `7884d55d4077d0d2e571b88d20cf89cab99e91cba7583666d665aec996185c33`。H1/H2、core/main、元の前提は不変。[修正記録](../verification/r2_integrated/bridge_annotation_fix.json)。修正commitとbundleはlocalに保存済み、remote更新・上流PR・GitHub CIは未完了である。
- **U18 の先行成果も回収した。** 完全収支からの `e≤a·2^a`、全子孫付値、偶数源の非末端根積などを [提出稿](../papers/ERDOS_PRIOR_RESULTS_SUBMISSION.md) にまとめた。9ソース・9生ログ・29公理出力の歴史的記録を照合した。e67は別に31素数の整数証明書を今回再実行した。これらを今回のfresh Lean件数に加算しない。
- **最終mainとの互換性も確認した。** 最後に取得したmainは `e26322f602db05ee63eb5fc67dc7343af1391b23`。統合検証基点31c30caから、両提出候補の実祖先と検証規則の計17ファイルは全blob不変で、原H2のR2枠も空いていた。[最終互換性記録](../verification/FINAL_MAIN_COMPATIBILITY.json)。ビルド時のcheckoutや検証済みソースを変更したものではない。
- 共有台帳最新版 `8a3201b9070bbc8e295bf13d97077ed24ef1b1a5` の本文を取得し、S1 と同じ 93,012 bytes / SHA-256 であることを確認した。現在の同一 head の上流 PR 一覧は今回の取得時点で空だった。[取得応答](../source/github_readonly/existing_erdos_r2.json)。

## 1. 結論と、この一覧が確認した範囲

最優先の提出候補は、既に一ファイル化した **R2 還元**である。次に、研究ブランチのみに置かれた Lean 検証済みの独立結果、紙上で完成した一般素数鎖の定理、全分岐を扱う計算証明書を取り出す価値がある。一方、原 H2 を無条件に解決した提出物は、この記録にはない。

以下の U01–U18 は、依存関係と重複を整理するための**成果単位**であり、18 本の上流 PR を作るという意味ではない。投稿先が受け付ける定理・還元・研究ノートの形式に合わせ、同じ補題や既存の強い定理を重複提出しない。

この棚卸しは、取得済み共有台帳 §17 までと、今回の研究成果物を照合した。初回比較基点は `6e235ef60c6eda226038e53a43595abe1f8640d2`、統合検証基点は `31c30ca6899c6dd1a66b267570edeed880b662a1`、最終main互換照合は `e26322f602db05ee63eb5fc67dc7343af1391b23`。原 H2 配下には R1 があり、R2 ファイルはmainにない。PRの有無はtreeとは別に確認し、今回取得した同一head一覧は空だった。「未提出」「自 fork の PR」は記録時点を付して扱う。修正版のローカル受理は確認できたが、remoteへの更新成功を推定しない。

### 使用した証拠

| 記号 | 一次記録 | 確認の意味 |
|---|---|---|
| S1 | [共有台帳 snapshot](../../research_resume_20261201/source/ERDOS1052_SHARED_LEDGER_20261201.md) | 93,012 bytes、Git blob `00f00853d74db21eb4651516bdc56d28fea8abb0`、SHA256 `209572ac2326c514184ec89067586e516ad79187e7cb9176b81843310ac2a699`。§17 まで。過去の検証・公開照合の報告であり、今回その全ビルドを再実行した意味ではない。 |
| S2 | [旧研究段階の README](../../research_resume_20261201/README.md) / [verification.json](../../research_resume_20261201/verification.json) | 紙上証明、厳密計算、独立監査。このsnapshot時点では新規Lean実行0。後続の今回fresh検証は冒頭と各成果欄の別記録で更新。 |
| S3 | [台帳追記案](../../research_resume_20261201/LEDGER_APPEND_PENDING.md) | M27–M31 / C15 は未反映の仮採番。最新版台帳の採番と再照合が必要。 |
| S4 | [Lean 形式化準備](../../research_resume_20261201/LEAN_FORMALIZATION_NOTES.md) | 今回の紙上結果について、形式化済みと未形式化を区別する補助資料。 |
| S5 | [現行上流の対象ファイル一覧](../source/current_upstream_target_files.json) | 親作業が HEAD `6e235ef60c6eda226038e53a43595abe1f8640d2` の tree を取得。原 H2 配下には R1 があり、R2 はない。PR の開設状態はこの一覧では判定しない。 |

ここで **K** は過去のローカル Lean カーネル受理の記録、**M** は紙上証明、**C** は適用範囲の限られた厳密計算証明書である。いずれも、それだけで公式チェッカー受理・上流マージを意味しない。

## 2. 対象・量化・定義

実際の通常素数支持を \(P\)、\(a=v_2(n)\)、\(e=v_5(n)\) とし、

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

通常素数は 2,5 を除く素数で、支持内で重複しない。子集合は \(p+1\) の**全ての**通常素因数である。

\[
C(p)=\{q:q\ne2,5,\ q\text{ prime},\ q\mid p+1\},\qquad
M_p=2^{v_2(p+1)}5^{v_5(p+1)}.
\]

\(L=|\{p\in P:C(p)=\varnothing\}|\) は全葉数、\(K=|\{p\in P:C(p)\ne\varnothing,\ M_p\ne2\}|\) は内部例外数である。葉は K に含めず、倍率 2 の分岐も K に含めない。\(P=D_2\sqcup D_5\) は両源の完全な森の分割である。

原 H2 は、ユニタリ完全数、唯一の平方で割る奇素数が 5、\(e\ge41\)、\(8\nmid e\)、および親の合同条件の**全て**を保ち、候補 n 全体で共通の \(A\) が存在して \(a\le A\) とする問題である。`Odd e → e % 6 = 1` は偶数 e を除かない。

今回の単一素数鎖・鎖外頂点の結果では、\(E_{\rm off}=|P|-\text{最長鎖の頂点数}\) という別の量も使う。\(E_{\rm off}\) と L / K を同一視しない。[S1 §1, §17; S2 §§1–2]

## 3. 提出状態を分離する

| 対象 | 記録上の状態 | 公式提出について確認できること | 次の確認 |
|---|---|---|---|
| 親還元 PR [lefttosolve2/open-math-agents #42923](https://github.com/lefttosolve2/open-math-agents/pull/42923) | 過去 API 確認で merged | **祖先還元**のマージ。今回の原 H2 や R2 の受理ではない。 | 親の正確な型と現行 catalog の一致。 |
| 公式ノート #274223 | K01–K03 等を共有したとの記録 | 補助結果の共有であって、原 H2 の DONE ではない。 | ノート本文を取得し、U03 に含める未共有差分を確認。 |
| [miracleyacchi-lab/open-math-agents #50](https://github.com/miracleyacchi-lab/open-math-agents/pull/50) | 5 進源付値上界の自 fork PR | **上流への PR としては数えない**。マージ先・対象・検証の最新状態は未照合。 | 原文、base/head、既存上流移植の有無。 |
| 研究統合 K05–K32 | 自 fork の研究ブランチに公開、過去に全ファイル照合済み | §7–§12 は明示的に公式チェッカー提出・上流 PR なしと記録。 | 投稿済み結果との重複、現行ルール、適切な提出先 ID。 |
| R2 `reduction/erdos1052-h2-r2-forest-3fcc99e` | 原公開head `3fcc99e` の一行bridge修正をlocal commit `1a2101e6` に保存。修正版の完全公式スクリプト検証がaccepted。 | 今回取得した同一head一覧は空。修正commitはremote未反映、上流PR未作成。以前の429 / 500 / 502 / JSONエラーから成功を推定しない。 | 検証済みbundleを取込み、既存headから非強制更新、PR重複確認、上流PR作成とGitHub CI。 |
| §13–§16 の自動研究 | 紙上・Python・未ビルド Lean 候補を研究ブランチに保存 | README の公開は確認済み。段階によって個別ファイルの読戻し未確認。公式受理記録なし。 | 添付アーカイブと公開全バイト、依存入力、候補 Lean。 |
| 今回 M27–M31 / C15 | 原稿・証明書を回収し、M27–M29の鎖核とEuler積を新7 modules/32宣言としてfresh検証済み。残りの森系・ポテンシャル・packingは紙上/計算。 | 研究ブランチ作成429の旧記録を保持。上流PR・GitHub CIの成功確認なし。 | 完成した形式証明パッケージと研究原稿を正確な範囲で提出し、台帳を更新。 |

出典：S1 §2, §7–§17、S2 `publication`、S3、S5。

## 4. 提出候補の優先順位と必要作業

### A. 既に証明コードがある成果

| 単位 | 独立して価値がある主張 | 含める成果・主要依存 | 現状 | 提出可能な形にするための作業 |
|---|---|---|---|---|
| **U01 最優先・統合受理済み** | 実際の両森で L と K が有界なら、明示再帰 \(A(L_0,K_0)\) により \(\max(a,e)\le A\)。原 H2 を「L の一様有界性」「固定 L で K の一様有界性」の二つへ還元。 | K20–K21。K05–K06、有限 Cunningham 障害 K19、有限尾部、両源ギャップ。ESS は依存しない。M09 の存在定理を強化。 | **修正版 `1a2101e6` は実祖先・bridge・mainを含む完全 `tools/check.sh` がexit0 / accepted。** 標準3公理のみ。原 `3fcc99e` は一行bridgeの積注釈を修正したため、原版の受理とは記録しない。両子は未解決のまま。 | [local bundle](../submissions/erdos1052_r2/submission.bundle) と [更新済み本文](../submissions/erdos1052_r2/PR_BODY.md) で提出。remote更新・上流PR・GitHub CIは未完了。ローカル受理を上流受理に置き換えない。 |
| **U02 優先** | (E) の下で \(v_5(2^a+1)\le2\)、すなわち \(125\nmid2^a+1\)。 | K04、`SourceFiveCap.lean`。完全な balance の通常素数平方禁止。 | 自 fork PR #50 と研究統合に検証記録。 | #50 の対象と上流移植済みかを確認し、未提出差分だけを現行 pin へ移植。任意の a についての数論命題に仮定を弱めない。 |
| **U03 ソース回収・整数監査済み** | 奇数 e の合同制約、e=94t（t 奇数）の排除。e=67t の完全 Lucas–Pratt 証明書と Lean 候補を分ける。 | K01–K03、C01。通常素数閉包・供給一意性。 | K01–K03 はユーザー実機ログと公式ノート共有記録。C01 は修正 commit `068ac3507d602927f880837edb18393651c52ea9` のソース・generator・31素数証明書を回収し、今回の整数再実行 exit0。e67 の最終 Lean 公理監査はなお未確認。 | [先行成果提出稿§7](../papers/ERDOS_PRIOR_RESULTS_SUBMISSION.md) と [整数検証記録](../verification/e67_integer_certificate/verification.json) を提出単位に含める。現行親が吸収した条件を除外。旧 private 名監査失敗を数学的反例と解釈しない。 |
| **U04 優先** | 両完全源の互いに素な森、二進源の二葉以下の完全分類、実際の葉数下界。 | K05–K10、K13。`BalanceCore`, `UnitaryNormalization`, `ExactBinaryForest`, `ExactFiveForest`, `TwoLeafClassification`, `BinarySourceWitnesses`, `SmallBinaryLowerBound`。 | K、研究ブランチのみという記録。 | 基礎構造は U01 等の依存として再利用。主成果は「二葉以下 iff a∈{1,2,6,10}」と、実際の \(L_2\ge3,L_5\ge2,L\ge5,a\ge14\) を正確な範囲でまとめる。親へ橋渡しした定理名を抽出。 |
| **U05 優先** | \(e=bv,b>0,v\) 奇数から \(\tau(v)\le r_5\le L_5\)。二葉残余では v は奇素数、合成 v では \(L_5\ge3\)。 | K11–K12、M01。円分因子、供給一意性、U04。 | K。任意の正 b を扱い、古い M01 の s∈{0,1,2} 制限を強化済み。 | `CyclotomicPackets`, `FiveDivisorCount`, `UpstreamDivisorCount`, `FiveLeafResidual` を一つの主定理群として抽出。一般の \(L_5\ge3\) と誤記しない。 |
| **U06 優先** | 完全五進商から出る成分は、純倍率 2 の完全鎖だけでは構成できない。 | K16–K17、K19。K15 / M06 を強化・接続。 | K。算術段階で p,Q の素数性不要の強い版。 | 強い K16 を主にして旧 K15 を別の新成果として提出しない。K17 の Ordinary Q と完全商仮定を保つ。分岐中の非 2 辺を \(M_p\ne2\) と読み替えない。\(L_5\le2\) だけから完全素数商を得る橋は別途必要。 |
| **U08 優先** | L/K 上界なしの全森逆数・積尾部、実 prefix の正確な既約根積、両源 completion、有限の次境界強制。 | K25、K27、K29–K30、K31 の支持一意性。M05 を定量化。§13 の重み付き強化は M/C。 | 主核は K。重み付き強化の Lean は候補のみ。 | 既存 66 モジュールから尾部→根積→次頂点の依存閉包を抽出。定理が保証するのは「各固定 prefix の有限次拡張」で、探索深さの有限性ではない。重み付き版は追加ノートか、別検証後に併合。 |
| **U09 優先** | Graham 局所欠損、余分な子を用いた総欠損下界、高い子に関する総欠損の一様尾部。 | K14、K23、K26、M02、M11。供給一意性、U08。 | 局所・有限代数は K、全森対数予算への接続は M。 | 一つの「分岐ペナルティと必要な占有条件」にまとめる。局所仮定付き K23 と実森の適用を区別。葉数の増大だけで損失が発散すると書かない。 |
| **U10 中優先** | 完全 dyadic 鎖の bitIndices 恒等式と、例外数の桁表示。 | K32。M17 は外部桁変化定理を使う紙上系。 | K32 は K、M17 全体は M。 | 正しい純 2 進終端条件付きで主定理を抽出。Bugeaud–Cipu–Mignotte Theorem 3.1 の入力・適用範囲を一次論文で照合。内部 5 や混合葉を含む一般鎖へ拡張しない。 |

### B. 紙上証明・厳密証明書として残す成果

| 単位 | 独立して価値がある主張 | 含める成果・主要依存 | 現状 | 提出可能な形にするための作業 |
|---|---|---|---|---|
| **U07 優先** | 一般分岐両森で、圧縮 intercept に固定支持・正 S-unit 加法長・三角型正係数表示という条件を課した有限性。 | M08、M10、M12–M16、K18、K22、K24、K28、K31 の解析核。ESS が外部入力。 | 紙上で独立監査済み。初等核のみ K。ESS と全接続は Lean 未形式化。 | 最も一般的な M14 を主定理、M12/M15 を明確な系として研究ノートに統合。M16 は解数の上界であり指数高さ上界ではない。既存 K をもって M 全体のカーネル受理と書かない。 |
| **U11 中優先** | 次の重要頂点・倍率変化頂点の有限強制、L と倍率変化数 / 二代表からの逸脱数を固定した条件付き有限性。 | M18–M26、C11–C14。K19–K20、K25、K29–K30。§13 の付値付き gap。 | M/C。複数の算術 Lean 候補は未ビルド。 | 古い条件付き cap の改善と新しいパラメータへの還元を一つの技術ノートに統合。代表値が解ごと可変である量化、mod 360 の許容対、有限グラフ証明書を保持。K / J / D* 自体の無条件上界とはしない。 |
| **U12 優先** | 全奇数 e の原 H2 に届く 26 根候補排除と、a/e の必要範囲に対する小素数強制。 | C03–C04、C06。103 強制、a≡2 mod4、重複供給禁止。 | M/C、Lean 未形式化。 | 26 素数の実リストと 52 ラベル証明書を pin 付きで回収。103 強制の全無限尾部を含む証明書を同梱。**68 素数仮定は不要**という範囲を明記し、偶数 e には流用しない。 |
| **U13 保存・条件付き提出** | 明示的な 68 素数集合を含む枝の厳密 cutoff、77→72→69 の有限探索、経路上界の改善。 | C07–C09、C11/C12/C14 の条件付き計算、§4 の自動研究。 | 原入力は回収済み、バイト一致 replay の記録あり。69 枝はなお生存。 | 条件 S⊆P を題名・定理・結果 JSON に保持した一つの証明書集。回収済み正しい入力を同梱。69 を全 H2 の候補数と扱わず、今回新規閉鎖 0 を保持。新しい改善ごとに同じ結論の PR を増やさない。 |
| **U14 高優先** | 任意整数倍率の無限素数鎖の正規化極限の存在・無理性。正端点欠損を固定した有限鎖の明示上界。単一鎖の順序付き Euler 積の正の無理極限。鎖外頂点数有界の森への紙上の系。 | 仮 M27–M29。[新7モジュール](../lean_new/README.md)。 | **鎖の定理と Euler 積の系は今回 Lean 受理：32 宣言、公理監査合格。** 森への系は紙上。 | 7 本のソース、再現スクリプト、成功ログを一つの独立した形式証明単位として提出する。明示 cap は紙稿の `R+D` より粗い `D*R!` 版。文献上の新規性は断定しない。\(E_{off}\) を L/K と同一視しない。 |
| **U15 優先** | 全分岐を許す奇数 e の有理ポテンシャルと、無限 smooth 葉尾部を含む厳密上界 \(F(P)\le2.0040182848\ldots<401/200\)。 | 仮 M30、C15 の該当部。全分岐への局所不等式、供給一意性。 | 紙上＋独立再生成証明書。4,784 potential、159,189 unary 条件。Lean 未形式化。 | 潜在関数の一般命題と有限証明書を分離し、生成器・独立検証器・無限尾部を同梱。必須小素数は旧成果と重複するため新発見に数えない。上界が 2 より大きいので全体矛盾とはしない。 |
| **U16 中優先** | 全葉の相異なる指数対と内部費用を合わせた付値予算。 | M03、仮 M31、C15 の packing 検算。K10、K04。 | M。有限チェック成功、Lean 未形式化。 | 新しい費用 \(u+v\)、内部数 I、例外数 K、49 除外による補正を明示して単独補題化。旧 M03 の \(L^{3/2}\) 成長率を新発見と数えない。小さな有限和補題から形式化可能。 |
| **U17 補足資料** | 弱い整数模型、全源を欠く局所森、支持を保存しない分割などによる方法上の限界。 | C05、C10、分岐 raw 展開の退化例、intercept control (18,4)、複数 ray の交差項。 | 厳密な対照例・訂正記録。 | 各本論文の適用範囲を説明する補遺として保存。原 H2 の反例や非有界性の証明にはしない。独立の「H2 解決」投稿には適さない。 |
| **U18 回収・提出稿完成** | 完全収支から \(e\le a2^a\)（a≥3）、源交換量から \(e\le2X2^Y\)、全子孫付値上界、偶数源の \(11^h<2B_h\)。M04の全森重み、奇数aの全約数予算、先行3/7強制・有限排除も保存。 | M04、C02、旧源予算9 modules。旧 \(e\le(a+4)a!\) はa≥3でより強い指数上界に更新。 | 16 headを完全回収。源予算9ソースと9生ログのhash・29公理出力を再照合。今回fresh kernel checkはしていない。M04下界と奇数a全約数予算は紙上。 | [先行成果提出稿](../papers/ERDOS_PRIOR_RESULTS_SUBMISSION.md) と [歴史的記録再監査](../verification/source_budget_historical_audit.json) を用意。U03/U04/U08/U12等への吸収と、既存依存の重複を区別。通常の補助定理に適格な公式IDがあるとはまだ確認していない。 |

U07/U11/U14–U16 は論文・研究ノートとしての準備価値があるが、その価値と、現在の公式 Lean 投稿規約に適合するかどうかは別に判断する。[S1 §§7–17; S2; S3]

## 5. 最優先 U01 の具体的提出状態

### 正確な提出物

- reduction ID：`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2`
- head：`miracleyacchi-lab:reduction/erdos1052-h2-r2-forest-3fcc99e`
- 原公開commit：[`3fcc99e08f810e63d629b551344830161f348bc3`](https://github.com/miracleyacchi-lab/open-math-agents/commit/3fcc99e08f810e63d629b551344830161f348bc3)。原ソースは64,805 bytes / SHA256 `5237bdc89cc5594c9e5574d98a4fccb8d9d2acd9cf4ef0f8b3fed028fd9d76da` として保存し、改変していない。
- 受理されたlocal修正commit：`1a2101e6b3a825c81fa03d9e12a48ce3e400ed95`。上記原commitの直子で、bridgeの積注釈を1行修正。[commit / bundle記録](../submissions/erdos1052_r2/LOCAL_COMMIT.json)。remoteにはまだ反映していない。
- 元提出基点：`e0807e95447a30fddee935b1500e5408393f354c`。今回の完全検証・一ファイルpatchの基点は `31c30ca6899c6dd1a66b267570edeed880b662a1`。
- 追加ファイル：`reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean`
- 受理版：1,433 行、64,827 bytes、Git blob `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`。
- 受理版SHA256：`7884d55d4077d0d2e571b88d20cf89cab99e91cba7583666d665aec996185c33`。
- [更新済みPR本文](../submissions/erdos1052_r2/PR_BODY.md)、[修正差分](../submissions/erdos1052_r2/repair_from_3fcc99e.patch)、[local bundle](../submissions/erdos1052_r2/submission.bundle)。
- [完全検証の判定](../verification/r2_integrated/attempt_03_bridge_fixed/verdict.json)。旧公開diagnostics `1abde2a31db68567917c0e27c890a3879e32ba09` は当時の統合未完了記録として保存する。

### 明示上界と残す二子命題

\[
N=2L_0+K_0,\quad C(H)=H2^H,\quad D(x)=x^x,
\]
\[
H_0=2,\quad H_{i+1}=64(L_0+1)D(C(H_i))^2,
\quad A(L_0,K_0)=2C(H_N)^2+4.
\]

元の全前提を \(\Omega(n)\) とすると、残す未解決命題は

\[
\exists L_0\ \forall n,\quad\Omega(n)\Rightarrow L(n)\le L_0,
\]
\[
\forall L_0\ \exists K_0\ \forall n,\quad
\Omega(n)\land L(n)\le L_0\Rightarrow K(n)\le K_0.
\]

この量化の順で L0、K0、A を選んでから n を導入する。個々の n に応じた上界に弱めない。

### 検証を分けて表示する

| 層 | 記録上の結果 | 残る仕事 |
|---|---|---|
| 元の研究版 K20/K21 | 50 ソースの統合検証で受理。その後 59/66 ソースにも継承。 | 提出形式へ移植した版と同一とは限らないため、新 bridge/main へ自動的に受理を引き継がない。 |
| 提出形式の静的 lint | 指定 base でerrors=[]。修正版も通常の完全checkerでaccepted。 | 送信直前にheadと上流の変化を再確認。 |
| 提出 core 73 定理 | 以前の分離成功に加え、今回の一ファイル全体検証に含まれて成功。 | 別に新73定理として加算しない。 |
| 実祖先 | 旧8,996行祖先のexit137記録を保持。今回、正確な祖先依存を含む完全checkがexit0。 | 旧失敗の原因を数学的なものと推定しない。 |
| bridge / main / 完成一式 | 積注釈1行を修正した版で `verdict=accepted`。mainの公理はpropext / Classical.choice / Quot.soundのみ。 | 修正版commitをremoteに反映し、GitHub CIを受ける。 |
| 上流 PR | 今回の同一head読戻しは空。修正版はlocalに保存済み、remote更新なし。 | 重複確認後に投稿。GitHub側の受理・マージは未完了。 |

今回の判定は、現mainの通常の公式スクリプトをローカルで完全実行した結果であり、lintだけやresource-constrainedの代替経路ではない。ただしGitHub Actionsの結果、上流PRの受理、マージとは区別する。還元の二子命題は未解決のままである。

## 6. 研究コードの固定点と重複の扱い

### 過去の累計ビルド

| 固定点 | 主要範囲 | 報告された全 Lean ソース数 | 相異なる監査宣言数 | 位置 |
|---|---|---:|---:|---|
| `2e097d213e8b7e4447bcde38f84bdfc2da48dc40` | 両森・葉分類 | 22 | 72 | `diagnostics/erdos1052-leaf-integration-20261130/` |
| `ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c` | 五進約数・強制 | 29 | 96 | `diagnostics/erdos1052-five-divisors-forcing-20261130/` |
| `4e083ca04741753b332511a8abee0e0e41d2d3cf` | 完全商・例外鎖 | 35 | 115 | `diagnostics/erdos1052-bounded-exception-integration-20261130/` |
| `1cce877913a7feb6de4df15d19a2cc4767dd21ae` | 明示 A(L0,K0) | 50 | 200 | `diagnostics/erdos1052-explicit-forest-bound-20261130/` |
| `26c29e860ecabbe4c17f503d67c9d5a238317887` | intercept・無条件 tail | 59 | 246 | `diagnostics/erdos1052-intercept-support-forest-20261130/` |
| `378456cea23de1fc2c0374bb6c5925e84e9a35de` | 三角型表示・prefix・digits | 66 | 293 | `diagnostics/erdos1052-triangular-boundary-20261130/` |

これらは累積版である。22+29+35+50+59+66 や 72+96+115+200+246+293 を成果総数として足さない。最後の 66 ソース / 293 宣言も、293 個の独立した新定理や 293 件の公式受理を意味しない。R2 の core 73 も移植・重複があるため加算しない。[S1 §§2,7–12,17]

配布全体の今回fresh検証は、別の [現ソース監査記録](../verification/FRESH_RELEASE_SOURCE_AUDIT.json) にある6パッケージ・20 proof modules・73異なる公開監査名である。この73とR2移植coreの旧73は別の集計である。歴史的source-budgetの9 modules/29公理出力、phase9の66ソース回収、F07過去CI、R2の完全一ファイル検証を、この20/73へ足し合わせない。

当該研究の共通 pin は Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。R2 の Formal Conjectures pin は `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。旧ログには許可公理 `propext`, `Classical.choice`, `Quot.sound` のみと報告されている。新しい環境での検証結果とは分けて記録する。

### 強い結果に吸収するもの

| 古い成果 | 提出の主結果 | 扱い |
|---|---|---|
| M01 の特定 2 冪倍の約数下界 | K11 | 旧紙上版を別の新規主張として提出しない。 |
| K15 の追加整除仮定付き排除 / M06 | K16–K17 | 強い算術版と、実森への接続を主にする。 |
| M09 の極限による存在 cap | K20–K21 / R2 | 紙上の動機と旧証明は残すが、主提出は明示・形式化版。 |
| M08 一子鎖、M10 固定 β 支持 | M12 / M14 の一般分岐条件 | 仮定が違う部分は系として保存。全てを「L だけで有限」と統合しない。 |
| M05 の概念的尾部 | K25 / K27 / K29–K30 | 定量・形式化の強化を主にする。 |
| M18–M21 の純 2 重要点 | M22–M26 の変化重要点・代表条件 | 改善の履歴として保ち、異なる追加条件を明示。 |
| 固定支持 / 分母 D≤2000 の旧素数 ray 稿 | 仮 M27 | 制限を除去した版を主にする。 |
| 正端点の König 停止証明 | 仮 M29 の有限再帰上界 | 完全に有限な強い版を主にする。 |
| 旧小素数強制、a の下界 | U12 / U15 の再証明証明書 | 方法・適用範囲の追加を説明し、同じ小素数を新発見として再計上しない。 |

## 7. 全 ID の対応表

### K01–K32

| 台帳 ID | 提出単位 | 主張・照合すべき境界 |
|---|---|---|
| K01–K03 | U03、基礎部分 U04 | 奇数 e の合同、94t 排除、閉包と供給一意性。旧実機ログと公式ノートの差分。 |
| K04 | U02、U16 の依存 | v5(2^a+1)≤2 は (E) の下。 |
| K05–K06 | U04、全単位の依存 | 正規化、完全支持、両森の互いに素な分割。 |
| K07 | U04 | 二進源二葉以下の完全分類と実現。 |
| K08–K09 | U04 / U05 | L2≥3、L5≥2、L≥5。仮定 e≥2 / e≥5、8∤e を保持。 |
| K10 | U04 / U16 | Σv2(p+1)=a。 |
| K11–K12 | U05 | τ(v) による根・葉下界と二葉残余。 |
| K13 | U04 | a≥14 は下界。 |
| K14 | U09 | 局所欠損の算術。 |
| K15 | U06 の旧版 | K16 の強い版を優先。 |
| K16–K17 | U06 | 完全商純 2 鎖排除と実森への接続。 |
| K18 | U07 の核 | 倍増正列の符号付き部分和非零。ESS 全体ではない。 |
| K19 | U01 / U06 / U11 の核 | Cunningham 有限障害。 |
| K20–K21 | U01 | 実際の L,K から明示一様 cap、元 n への橋。 |
| K22 | U07 | 正奇数 intercept、4^K≤3β+1、4 項式非退化。 |
| K23 | U09 | 余分な子の集合と局所条件から欠損を集約する有限代数。 |
| K24 | U07 | 正値単項剛性、intercept の源高 cap。 |
| K25 | U08 | L/K 仮定なしの実森一様 tail。 |
| K26 | U09 / U08 | 欠損上界と高い子の一様 tail。 |
| K27 | U08 | 実 prefix 分母による両源 gap。 |
| K28 | U07 / U06 | 完全商 intercept の算術・付値・gcd。 |
| K29–K30 | U08 | 正確な既約根積、両源 completion、有限次境界。 |
| K31 | U07 / U08 | 三角正値核 3 補題、支持一意性 4 補題。M14 の全体ではない。 |
| K32 | U10 | 純 dyadic 完全鎖の bitIndices / 例外数。 |

### M01–M31 と番号なしの §13

| 台帳 ID | 提出単位 | 主張・照合すべき境界 |
|---|---|---|
| M01 | U05 | K11 により強化・形式化済み。 |
| M02 | U09 | 全森 Graham 恒等式。根補正を落とさない。 |
| M03 | U16 | 葉重みの L^(3/2) 下界。 |
| M04 | U18 | 全二進森の \(W_2=H_2+2T_2\)。a≥24でa/2<W₂≤aを回収済み源予算から紙上で再導出。下界の旧Leanログは未確認。M15のintercept digit weightとは別の量。 |
| M05 | U08 | 後続の有限明示 tail を主にする。 |
| M06–M07 | U06 | 純 2 排除、最初のリセット位置。一般 L5≥3 ではない。 |
| M08 | U07 | 固定 b,K の一子完全商鎖有限性。解数上界と高さ上界を区別。 |
| M09 | U01 | K20/K21 により明示・形式化済み。 |
| M10 | U07 | 固定 β 素因数支持による一子鎖有限性。 |
| M11 | U09 | small-child 占有条件付きの全森ペナルティ衝突。 |
| M12–M13 | U07 | 固定 L と固定 intercept 支持、K と最大 intercept 素因数の有界性同値。 |
| M14–M15 | U07 | 三角型正係数証明条件、正 S-unit 加法長 / 二進 weight。 |
| M16 | U07 | 固定群での解の個数の明示評価。指数の最大値ではない。 |
| M17 | U10 | 完全 dyadic 商の例外増大下界。上界ではない。 |
| §13 番号なし | U08 / U11 | d,G を残す重み付き gap と二源 transfer。Lean 候補は未検証。 |
| M18–M21 | U11 | 次の重要頂点・局所極限・条件付き cap 改善。 |
| M22–M24 | U11 | 倍率変化 J と二代表逸脱 D による条件付き cap。 |
| M25–M26 | U11 | 特定合同 SCC と D* 条件付き有限性。 |
| 仮 M27–M29 | U14 | 任意倍率 ray 無理性、E_off 有界コンパクト性、正端点明示上界。 |
| 仮 M30 | U15 | 奇数 e 全分岐ポテンシャル。 |
| 仮 M31 | U16 | 内部例外費用と全葉 packing を合わせた付値不等式。 |

### C01–C15 と補足計算

| 台帳 ID | 提出単位 | 証明書の意味 |
|---|---|---|
| C01 | U03 | e=67t の Lucas–Prattソース回収・今回31素数整数証明書再実行exit0。最終 Lean 監査未確認。 |
| C02 | U18 → 既存単位へ再分類 | 3/7強制と有限排除の原稿・コードを回収。e(a) capは完全収支からe≤a·2^aの歴史的Lean成功記録まで照合。小範囲・補助定理を原H2解決へ昇格させない。 |
| C03–C04 | U12 | 全尾部を含む小素数強制と欠如表。 |
| C05 | U17 | 29 を源から欠く緩和模型。ExactBalance の反例ではない。 |
| C06 | U12 | 全奇数 e の原 H2 に届く 26 根排除。 |
| C07 | U13 | 68 素数条件付き cutoff。26 は接続本数で、異なる親数ではない。 |
| C08 | U13 | 正しい原入力回収・既存 77→72→69 の再現性回復。新排除ではない。 |
| C09 | U13 | Fermat 失敗による安全な候補除外と経路 cap 改善。通過は素数証明ではない。 |
| C10 | U17 | ブロック模型の K 表記訂正。実森定理の撤回ではない。 |
| C11 | U11 / U13 | 重要点の有限算術・条件付き 69 枝。 |
| C12 | U11 / U13 | multiplier variation の検算。 |
| C13 | U11 | 指定 mod 360 ラベル対の SCC。有限残余通過を素数性とはしない。 |
| C14 | U11 / U13 | 69 枝の D* 再計算。一枝改善、閉鎖 0。 |
| 仮 C15 | U14–U16 | 新しい一般定理の有限検算。全称定理の根拠は紙上証明であり有限探索ではない。 |

## 8. 今回の原稿と証明書で、そのまま回収できるもの

| 成果 | 主ファイル | 独立監査・検算 | 投稿文に必ず残す限定 |
|---|---|---|---|
| U14 一般 ray と E_off | [SMOOTH_PRIME_RAY_IRRATIONALITY.md](../../research_resume_20261201/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md) | [RAY_IRRATIONALITY_INDEPENDENT_AUDIT.md](../../research_resume_20261201/task1/RAY_IRRATIONALITY_INDEPENDENT_AUDIT.md) | 複数の無理 Euler 積の積まで無理とは言わない。A_off は存在のみ。 |
| U14 正端点明示 cap | [EXPLICIT_ENDPOINT_CHAIN_BOUND.md](../../research_resume_20261201/task3/EXPLICIT_ENDPOINT_CHAIN_BOUND.md) | [EXPLICIT_ENDPOINT_BOUND_INDEPENDENT_AUDIT.md](../../research_resume_20261201/task1/EXPLICIT_ENDPOINT_BOUND_INDEPENDENT_AUDIT.md) | 固定素数 b、正 C,D,E。一般の両源から b,D,E を一様に抑えることは未証明。 |
| U15 全森 potential | [EXACT_FOREST_POTENTIAL.md](../../research_resume_20261201/root/EXACT_FOREST_POTENTIAL.md) / [証明書 JSON](../../research_resume_20261201/root/exact_forest_potential_certificate.json) | [EXACT_FOREST_POTENTIAL_INDEPENDENT_AUDIT.md](../../research_resume_20261201/task2/EXACT_FOREST_POTENTIAL_INDEPENDENT_AUDIT.md) | 奇数 e、数値 cap >2。既存小素数強制との重複。 |
| U16 packing | [SOURCE_BUDGET_PACKING.md](../../research_resume_20261201/task2/SOURCE_BUDGET_PACKING.md) | `verification.json` の budget_packing / branch_charge 記録 | L/K の絶対上界は導かない。 |
| U17 複数 ray の壁 | [MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS.md](../../research_resume_20261201/task1/MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS.md) | 同ファイルの有限端点部分は強い U14 へ統合 | 弱い整数模型を実際の素数森の反例としない。 |

これらのファイルを主資料、コード・証明書・監査・SHA256 一覧を補足資料とすれば、研究成果を散在させずに審査可能な形で渡せる。既存 `verification.json` の `new_lean_kernel_checks: 0` は、新たな実行記録が得られるまで保持する。

## 9. 提出前の数学的な境界

以下は失敗した主張としてではなく、現時点で**なお必要な次の定理**として正確に残す。

1. 原 H2 の候補全体に対する L の一様上界。
2. 一般の実際の両森について、固定 L から K を一様に抑えること。
3. 圧縮 intercept の固定支持・正加法長・二進 weight・三角型証明条件を、L だけから得ること。
4. 余分な子の個数 L−r から、固定範囲 \([1,X]\) に入る個数 \(N_E(X)\) の有用な下界を得ること。\(\sum(d_p-1)=L-r\) は分岐個数の下界を与えない。相異なる素数であることだけでも一様な正の逆数和下界は得られない。
5. 有限葉の極限に現れ得る複数 ray の積を制御すること。単一 ray の無理性のみからは結論しない。
6. 一般の \(L_5\ge3\) と偶数 e の残余。

R2 は 1 と 2 を**未解決の子として明示する有効な還元候補**である。U07/U11/U14 は、その先にある十分条件や障害をさらに特定する。U12/U13/U15 は厳密な必要条件・限定枝を扱う。これらの貢献を保持したまま、元問題が解けたという結論へ拡大しない。

## 10. 親作業への具体的引継ぎ

1. 最新 GitHub の状態を U01 の同一 head、U02 の fork PR #50、公式ノート #274223、現在の原 H2 型に絞って照合する。既に提出されたものは新規 PR を作らず既存 PR に接続する。
2. 研究基準点 `378456c` の 66 ソース / 293 宣言の manifest と verification を回収し、U02/U04/U05/U06/U08/U09/U10 の実定理名・依存閉包を抽出する。全累計を初めから再発見しない。
3. U01の実祖先・bridge・main統合は修正版で完全acceptedになった。原3fcc99eとの一行差分を保持したlocal bundleから、同じbranchを非強制更新して提出する。他のK成果は、現行catalogに一致する目標か、正当な還元先があるかを確認して投稿単位を決める。
4. U14、U07、U15、U16 は完成原稿・限定・コード・監査をそれぞれひとまとまりにし、上流の形式的提出と研究ノート公開を混同せずに扱う。
5. U13 は正しい回収入力を使い、条件付き成果物として保存する。U18は16headの回収一覧と先行成果提出稿を完成した。源予算9 modules/29公理出力の歴史的再監査を、今回のfresh検証群へ足し合わせず、正確な入力を持つ補助定理単位として扱う。

この一覧は、証明を新しく追加したものでも、上流に何かを送信した記録でもない。原 H2 系列の既存成果を、提出価値・依存・厳密な検証状態・残作業で整理したものである。
