# Friedland予想 — 研究成果の入口 / Research index

**2026-12-01 JST：元予想未解決。** 手動・自動研究共通。公式提出用ではない。

## 最初に読む資料

- [共通研究台帳](../FRIEDLAND_SHARED_LEDGER.md)：対象の厳密な定義、進展、証拠、未解決事項、更新規約。
- [7-slice 系列の元研究記録](../SEVEN_SQUARE_SPLIT_STATUS.md)（11/29時点の記録。最新の提出状況は台帳F-001参照）。
- [元問題](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical) / [現在の親問題](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2) / [提出PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348)。
- [原論文](https://arxiv.org/abs/0805.3777)。

## 成果索引

| ID | 資料 | 検証範囲 |
|---|---|---|
| F-001 | [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) | L: 二子還元のローカル公式チェッカー受理報告、上流未マージ |
| F-002 | [FamilyClosure](../SevenSquareFamilyClosure.lean)、[CI](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203442290) | K-cond: 12条件付き全7-slice正方形 |
| F-003 | [SeedLink](../SevenSquareSeedLink.lean)、[CrossStandalone](../SevenSquareCrossStandalone.lean) | P: 接続の最新カーネル検証未確認 |
| F-004 | [7×9親PR](https://github.com/lefttosolve2/open-math-agents/pull/36794)、[7×85構造CI](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203214963) | U/K/P: 個別範囲、全条件は未完 |
| F-005 | [d=7,11格子直和](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_GRID_ARM_SUM_D7_D11_HANDOFF.md) | M/C: 紙上証明・厳密計算の記録 |
| F-006 | [任意奇数dの格子構成](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_UNIFORM_ODD_GRID_ARMS_PROOF.md) | M/C、Lean P |
| F-007 | [偶数格子増分](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_EVEN_GRID_CHECKPOINT.md) | M/C、Lean P |

## 他の研究成果の回収

[全Friedland関連ブランチ検索](https://github.com/miracleyacchi-lab/open-math-agents/branches/all?query=friedland)。初版時点で検索結果に少なくとも43件。以下は発見済みだが全内容未回収：

- [Cauchy grid increment](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-cauchy-grid-increment-20261201)
- [Gale dual general](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-gale-dual-general-20261201)
- [Heterogeneous Cauchy](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-heterogeneous-cauchy-20261201)
- [Uniform short-axis increment](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-uniform-short-axis-increment-20261201)

後者3件の diagnostics 取得は初版作成時に404。枝名だけで成果を認定しない。次回、枝の実在・commit・ファイルを再取得して照合。資料の原本は既存ブランチを保持し、必要な新規記録を本ディレクトリに加える。索引のみの作成を全原本の移管と呼ばない。

## 運用

研究開始時に索引と台帳を読み、既存結果を照合。終了時に台帳と索引を更新する。手動は7-sliceの有限条件と公式証明、自動は一般成長・格子・長方形等を優先して重複を避ける（固定の担当やリースを変更しない）。証明の進行に合わせて適宜分担を調整。各成果は厳密な仮定・結論・SHA・検証ログ・公理・再現コマンド・未解決点を記録。競合時は最新版再取得・統合、既存記録を削除しない。全予想の証明なしに研究完了としない。


## 2026-12-02 追加回収

**自動研究連携設定済み（従来3時間間隔を維持）。** 次の全45ブランチ目録は top-level diagnostics の取得結果（41件成功・4件404）であり、各ファイルのblob SHAとリンクを持つ。全証明の再検証とは区別する。

- [目録1：Cauchy・deficit・Gale等](BRANCH_INVENTORY_20261202_PART1.md)
- [目録2：格子・引継ぎ・mark等](BRANCH_INVENTORY_20261202_PART2.md)
- [目録3：parametric・長方形・7-slice等](BRANCH_INVENTORY_20261202_PART3.md)
- [目録4：一般化・形式化・提出等](BRANCH_INVENTORY_20261202_PART4.md)

[台帳 §6](../FRIEDLAND_SHARED_LEDGER.md#6-2026-12-02-研究資料の回収と運用連携) に実際に読んだ文書から追記：

| ID | 対象 | 状態 |
|---|---|---|
| F-008 | 3-slice 偶数正方形 | M/C, 新規Lean P |
| F-009 | 4-slice 全正方形 | M/C, 新規Lean P |
| F-010 | 5×5×c, 5≤c≤16 | M/C, Lean P |
| F-011 | 7×9×c, 9≤c≤26 | M/C, Lean P |
| F-012 | 任意次元modular→原命題 | P（新規4宣言） |
| F-013 | plateauと全証明の依存図 | M/P、一般帰納O |
| F-014 | q=2 二行Gale丸め | M/P、先行依存未回収 |

Gale dual general / heterogeneous Cauchy / uniform short-axis はルート一覧を取得できたが diagnostics は存在せず、研究資料の場所は未確認。還元用の4件目はLean本体を別途確認済。今後、他の検索語に該当する研究と全資料の検証を回収する。全14項目は独立な証明数ではない。元予想および7-slice H1は未解決。


## 2026-12-02 手動研究の追加（共通台帳 §7）

最新の実数値と証明書の監査は[共通台帳 F-015〜F-018](../FRIEDLAND_SHARED_LEDGER.md)を参照。分野と元問題の証明を区別する。

- **F-015 (M/C, Lean P)**: [4×m×mの二値基底・明示帰納](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-a4-explicit-linear-20261201/diagnostics/friedland-a4-binary-explicit-20261201)。文献既知範囲の整数証人。
- **F-016 (M/C, Lean P)**: [7×9×cの39内部幅、GF(2)/GF(3)](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-critical-strip-20261201/diagnostics/friedland-seven-nine-critical-strip-20261201)。
- **F-017 (M/C, Lean P)**: [8×m×m 全正方形幅の数学的構成](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-eight-square-all-m-20261201/diagnostics/friedland-eight-square-all-m-20261201)。25有限幅、33/34基底・境界・Crossを再監査。
- **F-018 (新規 M/C, Lean P)**: [8×8×c、8≤c≤49の全臨界帯](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-eight-eight-critical-band-20261202/diagnostics/friedland-a8b8-critical-20261202)。24区間端の係数・数学的射影証明・独立verifier・ログあり。幅42 GF(5) 2688/2688。新証明書SHA256は台帳記載。

上記すべて新規Lean核検証なし、**Friedland元予想と7-slice H1は未解決**。自動研究の担当・実行頻度を変更しない。


## 2026-12-02 F-023 / F-024 : 今回の手動一般化研究

[共通研究チェックポイント F-023/F-024](F023_F024_CHECKPOINT_20261202.md)（commit `6f943d9b12b60d43f402f9e3243d3ca2c76f986b`）、[共通台帳 §9](../FRIEDLAND_SHARED_LEDGER.md#9-2026-12-02-手動研究正方形上位3ランク帯と二パラメータ長方形f-023-f-024)。

- **F-023（M/C, Lean P）**: 全 `n≥3` の `(n+1,n+1,c)` における期待ランク `n²+1,n²,n²−1` の連続した3帯。森／閉路の一階摂動、標識点の一階摂動とZariski開集合を使用。n=3..15の局所正確有限体計算、原本Jacobianの複数幅検証。既存deficit-one/deficit-two研究と重複。
- **F-024（M/C, Lean P）**: 全 `n≥3,t≥1` の厳密な長方形も含む `(n+1,1+nt,n(n−1)t)`、ランク `(n²−1)t` の局所arm構成を再展開し、GF(101)で28形式を検証。既存uniform `(k+1)`-marked研究の同一無限族に当たるため独立成果件数へは加算しない。

正確な個別仮定、証明、境界算術、検証コード名、検証範囲、失敗例、Lean未受理の事実はリンク先参照。全予想は未解決。公式提出PR #169348は変更していない。


## 2026-12-02 F-025 / F-026: 標識点の余り1列と共有点による次段階

[F-025 の完全な紙上証明](F025_SHIFTED_RECTANGULAR_20261202.md) および [F-026 の一般次元障害・共有点実験](F026_SHARED_MARKS_MULTI_RESIDUE_20261202.md) を公開。詳細な仮定・証拠・再現コマンドは各資料と [共通台帳 §10](../FRIEDLAND_SHARED_LEDGER.md)を参照。

- **F-025 (M/C、Lean P、先行研究と重複)**：全 n≥3,t≥1 に対する `(n+1,nt+2,n((n-1)t+1))`、ランク `(n+1)((n-1)t+1)`。既存の uniform marked-pencil theorem の厳密な特別化。局所GF101の28形式と元三軸GF101の6形式を検証。
- **F-026 (部分M/有限C/一般部分O)**：2≤s≤n−1 の余り列を持つ形式では独立ブロック標識点構成が各ブロック `n-s` 次元不足するという一般証明。ブロックを横断する `n-s` 共有点によりGF101の12形式、GF103の7形式で元のヤコビ行列が全行階数。剰余小行列の必要十分条件を抽出したが、全n,t,sの非退化性は**未証明**。

新たなLeanカーネル受理・公式PRのマージ・Friedland元予想の完全解決はない。元の自動研究タスク設定は変更していない。


## 2026-12-02 F-029（自動研究）

- **F-029（M/C、Lean P）** [二外部幅の増補接空間・混合幅分割](F029_AUGMENTED_PENCIL_20261202.md) — commit `56a5c11f1ad093d4f588018b506810234630e59e`、blob `7ac9794e749278291faf7118c941216bd220a143` 読み戻し確認。任意n>=2,a,b>=n+1,R>=n+1でn+1標識点の局所最大階数を証明。F026の基準余核次元を全パラメータで決定し、s0=n-t-1 の二パラメータ部分族を混合幅分割で証明。旧Gale条件と重複あり。局所共有余核の全体独立性・全予想・Lean受理は未完。検証・失敗・残存課題はリンク先。コード・ログ・Lean候補は会話添付 friedland_augmented_pencil_20261202.zip（GitHubへの候補保存は未確認）。


## 2026-12-02 F-031（自動研究） — 任意標識数・両外部幅

- **F-031（M-cond/C、n=2..8 は M/C、Lean P）** [一般有限種還元の証明](F031_MARKED_SEED_REDUCTION_20261202.md)、[再現コード](verify_friedland_mark_seed_reduction.py)、[検証ログ](F031_SEED_VERIFICATION_LOG.txt)、[Lean算術候補](MarkedSeedReductionArithmetic.lean) — commit `4a77f7398c6e19d3e3ab7fa36853ca9a517b996a`。固定nの2n個の core/cross有限種から任意m>=n,a,b>=m,R>=mの局所最大階数へ還元。GF1009全70種（n=2..8）を検証し、同範囲の全mを紙上証明。n=3はLタイル別証明。元H3には幅2..8の混合分割による十分条件を導出。元予想全体、任意n、共有点、Lean受理は未完。詳細は[台帳 F-031](../FRIEDLAND_SHARED_LEDGER.md)。


## 2026-12-02 F-032：全次元の中核・交差基底の数学的証明と新しい38件の有限証明書

[完全なF-032証明](https://github.com/miracleyacchi-lab/open-math-agents/blob/756985343e9f9693caa79e6ac2ce775a99784bdb/diagnostics/friedland-f032-universal-core-cross-20261202/THEOREMS.md)、[共通台帳§13](../FRIEDLAND_SHARED_LEDGER.md)。**M（無条件の一般数学定理）＋C（有限正確階数）、新Lean P、元予想O。**

- 全n≥3について `C(n,n)`（(n−1)(n−2)個の0-third dummy、疎一般化Vandermonde）および `X(n,n)`（n(n−2)個の0-third dummy、循環1パラメータ摂動）が**数式による無条件の数学的証明**を得た。二者とも新規Lean受理ではない。
- 全n≥d≥1（n≥3）においてd(n−2) dummyでn×d交差を張る方式は余核≥max(0,d(n−2d))であり、n>2dでは不可能。元交差接空間の双対は、平坦Vandermonde dummyに対しnd×nd以下の商行列へ厳密縮約できる。
- 新規 F031 seed：n=9の18件・n=10の20件、計38有限条件をGF1009で最大階数かつCのprefix独立性まで確認。n≤10の全seed条件が揃い、F031の既存紙上還元を使用した無限長方形系列への適用が可能（形式Lean未受理）。
- 検証27ファイルZIP SHA256 `2d8148ec4e046587a373cc51a65200ae89a6a8656835bfafd520fd95b76f5524`。新規公式PR・本流マージ・Leanチェックの成功は主張しない。

残存：`C(n,n+j),X(n,n+j)` (1≤j<n) の一様証明、F031/F032のLean形式化、元Friedland予想の全依存。


## 2026-12-02 F-033：C(n,n+1) を2n×2nの同値条件に縮約

- **[F-033 数学的証明・検証](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-c-n-nplus1-residual-20261202/diagnostics/friedland-f033-c-nplus1/THEOREM.md)**（M=一般の核同値およびgamma係数不変性、C=有限整数剰余検証、全n非零性O）。第三軸n、標識数n+1の中核`C(n,n+1)`を、各許容疎Vandermondeの厳密2次元核からなる2n×2n行列`K_n`の可逆性と同値にした。`K_n(gamma)=K_n(1)diag(gamma_p I_2)` が全nで成立。
- GF1009/GF1013の`n=3..17`合計30/30の小行列全階数、元テンソル`n=3..8`の6件全階数、元の右逆`n=3..6`ではAB=Iの131140成分を完全検算。ZIP16ファイルSHA256 `21dfd5fa9733a7f82c35d6093774ab32517a335ddeec3b06341674200b02b2b2`。
- **任意nのdet K_n(1)≠0はまだ証明されていない**。先行F-032の無条件`C(n,n),X(n,n)`とは区別する。公式Lean新規受理なし、元予想未解決。詳細は[共通台帳§14](../FRIEDLAND_SHARED_LEDGER.md)。


## 2026-12-02 F-034 — 全nの C/X 標識seedを整数フローで証明（手動）

[F-034全証明・明示16小例](F034_ALL_DIMENSION_MARKED_SEEDS_20261202.md)（commit `11609763c5cf60a60f6e4e575d28fabc83f2c411`、blob `728fe258efca2011c79e4517e3f819d2f6c985c6`）。**M＋C、Lean P、元予想O。**

- 全nのC(n,M), n≤M<2n（prefix行独立を含む）およびX(n,M), M≥nの存在証明。巡回グラフと標識重複を禁止した整数フローで摂動係数を構成。F031の一般seed前提を全次元で解消。F033の特定行列式の全n非零性は未証明でもCの存在には不要。
- F031の紙上還元による局所最大階数 min(nab,nR+m(a+b−2)) を任意n≥2,m≥n,a,b≥m,R≥mに拡張。元の全テンソルへの結合は分割予算条件付き。例(7,8,9)の予算不足により互いに素な分割だけでは全原命題は解決しない。
- 検算：整数フロー205/205、GF1009の実際の摂動評価行列46/46、明示16小例を独立検証。完全ローカルZIP SHA256 `8d7eb214f0464da14808f212430808d9f6ad9e6dfe38d81839ca43d02dbadba6`。Lean新規受理なし。詳細は[共通台帳§15](../FRIEDLAND_SHARED_LEDGER.md)。


## 方針転換（2026-12-02）

[共通台帳 §16](../FRIEDLAND_SHARED_LEDGER.md)：F-034の互いに素な標識点分割条件は、全立方体 (6k,6k,6k) で項数不足（幅1/2混合でも不足）となる。原予想の反例ではない。追加局所条件の列挙を優先せず、全体の期待ランク項数での直接接空間全射、または共有点を含む全未解決形式の結合定理を目標とする。Lean未検証。


- **F-035-local (2026-12-02 JST, M/C, Lean P)** — [Overmarked three-slice tangent theorem](F035_OVERMARKED_THREE_SLICE_20261202.md): a<=m<=2a-3, m<=b, R>=m, exact maximal derivative rank min(3ab,3R+m(a+b-2)); removes F034's m<=a condition for 3-slice and gives perfect families outside the old disjoint-mark budget in every orientation. [Single check](verify_friedland_overmarked_three.py), [general check](verify_friedland_overmarked_three_general.py), [uncompiled arithmetic Lean candidate](OvermarkedThreeArithmetic.lean). Proof commit 9434c92b6e5f42ac7988e5d243bc3e6594a4dcc0; general verifier commit d41bcd4f39ac496672a4a74974e36deb4b4f857a. Relevant proposed upstream R3.H3.R1 #168847 (open). 1488 tiling checks, 294 general local exact full/prefix checks, 4 general global common-factor cases. No full Lean acceptance; original conjecture unresolved.


## 2026-12-02 F-035 — 大域的対角群摂動（手動）

[F-035数学的証明・任意配置の予算・検証](F035_GLOBAL_DIAGONAL_PERTURBATION_20261202.md)（commit `73f5139e8a514f33f2b67df232e9361caf964314`、blob `ca30a038a674b438b73e949524e15efdecf19dfa`）。M+C、Lean P、元予想O。
- a=kA,b=kB,r=kAB,c≤A+B+floor((A+B−2)/(k−1))に対するr点元接空間全射の直接証明。完全次元形式では期待階数。奇数m≥3の(3m−1,3m,3m)は旧互いに素な分割法の全軸障害を越える。
- 任意配置で一次摂動方程式Eと余核Dの厳密予算を導出、c≥10では均衡配置により期待rでE≥D。ただし係数の独立性未証明。15形式の実験11成功・4失敗、7×8×9の元Jacobianも全行階数。一般の全形式への拡張が次の本質的課題。
- 証明・実行コード・実行ログZIP SHA256 `d888cc3600f22dc9386cc3967e61701d6271516a2622f94fe54eb3f768372ba1`。詳細[共通台帳§17](../FRIEDLAND_SHARED_LEDGER.md)。


ID clarification (2026-12-02): F-035-local refers to the overmarked three-slice theorem (historical filename F035_OVERMARKED_THREE_SLICE_20261202.md); the concurrent manual F-035 global diagonal perturbation record is distinct and preserved. Both are restricted mathematical results, not a full proof.


## 2026-12-02 F-036-global — 大域的な補対格子と非均一長方形の証明（手動）

[F-036-global証明](F036_GLOBAL_COMPLEMENT_RECTANGLES_20261202.md)（commit `ec0eaee482d263d68b83ebce518b37b7bfde5129`、blob `4e91c746a71ecc79188c175db82b1afc01a55160`）。M+C、Lean P、元予想O。
- 互いに素な空き長方形を持つ全体格子のr点接空間を、2パラメータによる四式消去で大域的に張る。均一群 `a=kA,b=kB,r=k(k−1)AB,c≤(k−1)(k(A+B)−2)`、非均一の均衡シフト `c≤min_g(2+(r−a)/A_g+(r−b)/B_g)`。全t≥1の厳密長方形系列 (30t+12,30t+18,750t²+665t+139) で r=900t²+828t+180。局所定理に依存しない。
- 元Jacobianの4形式全行階数、非均一(12,12,77)の4個の472次余核全可逆、旧2失敗形式の別軸・random z再検算も記録（有限、一般不可能性ではない）。disjoint-hole幾何の制約を明記。ZIP SHA256 `a1da1282985db1d8f8f357e43ae093c226d0266bd9cd0fd079ab434813ab99ab`。
- 全形式の証明・Lean未完。詳細[共通台帳§18](../FRIEDLAND_SHARED_LEDGER.md)。


## 2026-12-02 F-037-global — 一次摂動の全支持障害を越える無限族（手動）

[F-037-global証明](F037_GLOBAL_OBSTRUCTION_AND_GROWTH_20261202.md)（commit `0cfd9891d561cbcf9aace0d5e314c83b42c63871`、blob `09d3df66246587e66d54a23c52e2144a2358938f`）。M+C、Lean P、元予想O。
- F035の指定一次摂動系は任意支持・全係数で核≥max(0,ΣG(e_j))。短い2軸の向きで旧失敗例(5,15,35)≥50、(6,18,49)≥45、無限の近傍形式も一般証明。別構成・高次摂動・Friedlandそのものの不可能性ではない。
- 同一標識因子に対する有限基底と反復幅増分を用い、全t≥2の grank(5,3t,6t+6)=10t、全k≥0の grank(6,18+66k,50+150k)=75+275k および等階数plateauを元テンソル全体で証明。以前の2失敗形式を数学的に解決。
- GF1009の基底・増分3組、2小例の元行列を直接検証、同一係数のGF1013縮約検算も成立。ローカル証明・literal係数・コード・ログZIP SHA256 `5b1b1840a0a5586a185a6f034456539dd836833cbe612b21f84f9aa4682c58fe`。公式Lean受理なし、全形式の証明未完。[共通台帳§19](../FRIEDLAND_SHARED_LEDGER.md)。


## 2026-12-02 F-038-global — ユークリッド最適増分と2標識帯の一般証明

[F-038証明](F038_EUCLIDEAN_INCREMENT_TWO_BANDS_20261202.md)（commit `a4ba752f18e247b713ab46cfc89272da4c454ff7`、blob `726f9ad12cbeffb0242d55d9e753ef0e4b32944b`）。M+C、Lean P、元予想O。最適増分を整数配分で一様構成し、m=(a−1)(n−1)+1−h (h=0,1)の開始条件を差Vandermondeで厳密証明。n≥3,a≥n+1,b≥a,n|b,c=m(a+b−2)/(an−m)が整数なら grank(a,b,c)=mb/n。第一軸も無界の完全次元系列、有限開始探索なし。1425配分・4602行予算、20基底＋20増分＋旧6増分の正確な2素数検証、全元行列2件。ZIP SHA256 `0626d9250870f6a06c9a219078c2ceb825e28b045c9fcbfe06e2fa8a7f47602d`。一般h≥2・丸め・全予想・Lean未完。[台帳§20](../FRIEDLAND_SHARED_LEDGER.md)。


## 2026-12-02 F-039-global — 増分丸めと二軸成長（手動）

[F-039証明](F039_ROUNDED_PACKING_TWO_AXIS_GROWTH_20261202.md)（commit `cdafff37ed40f7fc0820c06db90971b87eddbab1`、blob `84f619d105bb7e24b1e68451bdf3537843df77f1`）。M+C、Lean P、元予想O。ユークリッド相互帰納で任意pの最小ceil(dp/n)増分を構成し、F038の基底から第一軸も成長。n+1≤A≤(n−1)^2の丸め端点と、A=n−1+q,b=nL,c=floor((n−1)(A+b−2)/q) のh無界族（整数端点またはq²≤A、n≥4,2≤q≤n−1,L≥n）。48,000配分・196元混合階数・118,332算術・4局所組上げ・元全体1件。追加大例はタイムアウト、成功未主張。ZIP SHA256 `4be298149e1ca065e4bc23f5f85430c18dace3b9e16c18d948a0aefb5159c5cd`。任意m/全体分割/全形式とLeanは未完。[台帳§21](../FRIEDLAND_SHARED_LEDGER.md)。


## 2026-12-02 F-040-global — 共有点による二軸丸めの解消・過剰標識の厳密障害

[F040証明](F040_SHARED_ROUNDING_OVERMARK_OBSTRUCTION_20261202.md)（commit `bc7f633ead673f697f8a10bf9e4c81c8de84b3e3`、blob `c7a33b61ed066e305805e2fd95616e043d2a328e`）。M+C、Lean P、元予想O。共通重みlistと最後の部分groupの残余像独立性から、旧baseを仮定しR0+PQ+ceil((Q(An−m)+P(Bn−m))/n)項のjoint growthを証明（行数条件あり）。全t≥0の grank(7,15+30t,22+33t)=55+110t、同じ旧baseからの個別ceilより1項節約。過剰標識m≥m0でexact max rank=anB−max(0,d(B−m)−min(n,d)(R−m))をF038/F039から証明。完全次元予算でもm(m−m0)の余核が残る例、F037族の幅3分割は全tで失敗。23,790配分、12実strip検算、138過剰標識最大階数検算、元全7×15×22 rank2310。ZIP SHA256 `4755c7882d049fe9513c1abaea86ea744b3e1bd916230fdee7884d54c4fae334`。全m・全形式・Lean未完。[台帳§22](../FRIEDLAND_SHARED_LEDGER.md)。


## 2026-12-02 F-041-global — 小さい共通配分による最適二軸成長
[F041証明](F041_SMALLER_COMMON_PACKING_20261202.md)（commit `860fc0e36d596da0b83dfab84ccb8affc1923b95`、blob `51ba1ef153989ee63656326f7664465bbd458223`）。M+C、Lean P、元予想O。F040の行数条件をk+n/gcd(n,s)≤min(A,B)へ改善し、全F038基底(h0=0,1)の任意二軸成長にexact ceilの最小項数を証明。混合幅十分条件と全n,P,K0の完全次元族、grank(7,15+10t,30+15t)=63+42t。56,480配分、17,841共有、9,960旧予算不成立、12元strip・6元base・元全(7,15,30)3150×3276 rank3150 GF1013。ZIP SHA256 `a60c42f66543385689d837573ddf83e03bcaeea63c0bef3f7dd3655b31d4e3e2`。任意m基底・全形式・Lean未完。[台帳§23](../FRIEDLAND_SHARED_LEDGER.md)。


## 2026-12-02 F-042-global — 任意形式の余核幾何と構成上界

[F042証明](F042_GLOBAL_ANNIHILATOR_GEOMETRY_20261202.md)（commit `3082cc27e234c94655fe72b2ef46cde299cd2d2a`、blob `3de8476223e923a028bb01ec9267b23bca768bd3`）。M+C、Lean P、元予想O。全critical形式の元接空間余核≅実Gale map kernel、任意部分集合のintersection dimensionとmin nonzero matrix rankを厳密決定、全軸flattening rank1障害を排除。全subset次元予算は既知欠損例でも成立するため十分でない。高rank tuple rowspace Y_kのincidenceを大域研究対象とする。F034の先行紙上証明を用いると低qのflattening rank≥min(a,floor(d/q)) (同値の3以上)および全critical形式の明示上界Rplus=min(B+1,R+ceil((L−1)s/(s+C)))。詳細式・証明・依存を原稿に記載。232,990整数形式、399万予算検算、元J/Gale14件一致、670intersection検算。ZIP SHA256 `07aba5aa81d40f8480de903d812cbaa8e009c1e1d4d202468a9dacc2937f5c7f`。完全証明・Lean未完。[台帳§24](../FRIEDLAND_SHARED_LEDGER.md)。


## F-043-global（前回429の復旧）— 微分剛性と高次Schur
[F043証明](F043_DIFFERENTIAL_RIGIDITY_AND_HIGH_RANK_20261202.md)（commit `ad0c02d3d07b3a90940951ccee93adc866f97d5c`、blob `6183e0742f36bc839e54329dc695c6b51418063d`）。M+C、Lean P、元予想O。Hessian共通核、最終項条件、実二次Schur階数増加、同時flattening-rank incidence。12微分/8二次検算、基本rank条件通過25,774候補中2,148追加排除（形式数ではない）。8,131形式のbridge screenでは旧F034を越える例0。ZIP SHA256 `7e29f91576efb1a9710c6c4172d35fde93ccfe91ed89f719f5f917b18755ba0f`。[台帳§25](../FRIEDLAND_SHARED_LEDGER.md)。


## F-044-global — 全rのnormal spanとGale微分剛性
[F044証明](F044_GALE_RIGIDITY_UNIFORM_NORMAL_SPAN_20261202.md)（commit `f1cab3dcb97b3cec806996b1523360e50640106b`、blob `ca2059efed80dc8993d9e2de698909d7ff9e3ea5`）。M+C、Lean P、元予想O。q1で全a,b≥4のnormal-lineの任意d個独立を反対称cycle微分から証明、全c≤rのr項期待rank。全3≤r≤(a−1)(b−1)でΣN_i=V（3個またはd1個のspan）を一般証明。Gale左右核全成分直交からtallの欠損なら各kernel block射影は非零真部分空間、δ≤r ell、σ+δ≤hk(q−ell)。q1以外の全排除は未証明。18 line-span/8元J/50一般span/4例外Gale検算、特殊greedy群の失敗記録。ZIP SHA256 `95e25147bac67e2ab67dddef640bdd404af46a809b9162ecf7f5b88aeed6e43a`。[台帳§26](../FRIEDLAND_SHARED_LEDGER.md)。


## F-045-global — 構造的相殺障害・左右Gale核・全形式product-code同値

[F045証明](F045_STRUCTURAL_OBSTRUCTIONS_TWO_SIDED_GALE_CODE_20261202.md)（commit `3b55909a996e1b81366625aa0b62542c9903f7ea`, blob `39eca349203be5f554b890790b16b820206dd5c0`）。M+C、Lean P、元予想O。全奇数d≥5の抽象2plane配置で全subset rank・全W Hall・generic hyperplane section独立でもodd skew相殺によりrank2d−1。実Segreの反例ではない。同期第一第二power-vector nodesの元corank下界が全4≤a≤b≤cの期待rで正を証明。左右Gale核のfull-sparkからδ≤c ell、δ+σ≤h muとcomponent spans直交、2以上d−2以下。4,308形式で旧表示2不等式を強化、**新規ゼロ上界0**。元問題≡3独立generic subspacesのtensor productが全添字相異なるentry支持空間と交わらないこと。8抽象/12同期/14元J-Gale-code、GF5全42,176 subspacesのHall例、同期算術298,392件。ZIP SHA256 `e877dcc7fe9eae701985de9140c3174b1efe386c74dc587a93cc802f081c7ee1`。全予想・Lean未完。[台帳§27](../FRIEDLAND_SHARED_LEDGER.md)。
