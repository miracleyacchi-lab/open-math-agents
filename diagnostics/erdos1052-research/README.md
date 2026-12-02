# Erdős 1052 — 研究成果の入口 / Research index

**2026-12-01 JST｜原 H2 未証明。** 自動・手動研究の共通の閲覧場所。このディレクトリは研究資料用であり、上流の公式提出ブランチとは分離する。

## まず読むもの

- [共同研究台帳（全経過・厳密な仮定・証明・検証区分）](../ERDOS1052_SHARED_LEDGER.md)
- [原H2の正確な型](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/target_H2.txt)
- [マージ済み上流親還元 PR #42923](https://github.com/lefttosolve2/open-math-agents/pull/42923)
- [担当問題（変更なし）](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2)

## 形式検証と主要成果の参照

| 段階 | 公開証拠 | 内容 |
|---|---|---|
| phase4 | [2e097d2](https://github.com/miracleyacchi-lab/open-math-agents/tree/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130) | 実際の完全数から二源森、葉数 L2>=3,L5>=2、22モジュール・72監査宣言 |
| phase5 | [ea0bc1d](https://github.com/miracleyacchi-lab/open-math-agents/tree/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c/diagnostics/erdos1052-five-divisors-forcing-20261130) | 円分群、五進二葉残余、29モジュール・96宣言 |
| phase6 | [4e083ca](https://github.com/miracleyacchi-lab/open-math-agents/tree/4e083ca04741753b332511a8abee0e0e41d2d3cf/diagnostics/erdos1052-bounded-exception-integration-20261130) | 純経路停止、S-unit条件付き有限性、35モジュール・115宣言 |
| phase7 | [1cce877](https://github.com/miracleyacchi-lab/open-math-agents/tree/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130) | L,K有界から明示的指数上界、50モジュール・200宣言 |
| phase8 | [26c29e8](https://github.com/miracleyacchi-lab/open-math-agents/tree/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130) | 一様尾部、intercept support、59モジュール・246宣言 |
| phase9 | [378456c](https://github.com/miracleyacchi-lab/open-math-agents/tree/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130) | 既約根積、正S-unit加法長、66モジュール・293相異なる監査宣言 |
| R2 | [提出用ブランチ](https://github.com/miracleyacchi-lab/open-math-agents/tree/reduction/erdos1052-h2-r2-forest-3fcc99e) | 原H2をL,K上界へ還元。2026-12-01再取得した公開先頭は3fcc99e。別チャットの修正1a2101eローカルaccepted報告は公開・公式CI確認とは区別する。 |
| 自動研究 | [台帳§13–16](../ERDOS1052_SHARED_LEDGER.md) | 付値ギャップ、重要頂点強制、倍率変化、合同グラフ。条件付き69枝は全H2ではない。 |

数字は各段階の累計監査宣言数であり、合算しない。紙上証明の全てがLeanで受理済みという意味ではない。

## 2026-12-01の未反映研究の回収

- [2026-12-01 自動研究の回収記録](RECOVERY_20261201.md)（作成・公開確認後に利用）
- 研究資料の原本（ZIP、コード、全証明、厳密計算結果、SHA256、検証ログ）の一括格納先はこのディレクトリの `archive/`。索引だけの公開を原本全件公開と取り違えないこと。GitHubへの直接git通信が利用できない環境では、回収用パッケージをUCRT64から非破壊で反映する。
- 未反映研究は原本と記録を照合し、検証状態を明記する。以前の報告は査読済み・カーネル受理済みと自動的に認定しない。

## 分担と今後の更新

手動研究：R2のL上界・L有界からK上界、形式証明と公式検証。自動研究：完全源・円分因子・指数方程式・付値収支による独立した直接的アプローチ。共通成果は利用するが同一の作業を重複計上しない。

全研究チャットは開始時に親還元と最新版台帳、ここから参照する新規記録を確認する。終了時は成果を `diagnostics/erdos1052-research/` に追加（大きな既存ブランチはコミット固定リンクで参照）、台帳に仮定・結論・証明範囲・公理監査・SHA・再現コマンド・未解決点を追記し、この索引を更新する。既存ファイルを削除しない。競合時は最新版を再取得。失敗時は未反映差分を保存。公式One-fileの提出ブランチと混ぜない。

K=Lean受理の証拠あり、M=紙上、C=厳密計算、P=候補、O=未解決。原H2の一様なa上界はO。一般のL上界、L有界⇒K有界、一般L5>=3もO。担当・リースを変更しない。


<!-- erdos1052-archive-recovery-20261201 -->

## 2026-12-01 原本回収・新規研究

- [原本24件のSHA256一覧と閲覧リンク](RECOVERY_ARCHIVES_20261201.md)
- [研究報告・コード・検証ログ](reports/)
- [二源別の頂点数による明示上界](reports/source_count_matveev_20261201/README.md)

原H2は未証明。過去の形式検証数の重複加算なし。



<!-- erdos1052-anchored-binary-cut-index-20261201 -->
## 追加成果：二進符号付き切断の例外解消（2026-12-01）

- [素数3による非退化性と付値多重度上界](reports/anchored_binary_cut_20261201/README.md)：M（紙上証明）、C（整数検証）、P（未コンパイルのLean算術候補）。原H2未証明。
- [実行コード](reports/anchored_binary_cut_20261201/audit.py)・[検証結果](reports/anchored_binary_cut_20261201/verification.json)・[Lean候補](reports/anchored_binary_cut_20261201/Erdos1052AnchoredBinaryCut.lean)。公開blobを実行版と照合済み。共同台帳の追記commit 4a373252c4fcb4b31545d95152b5ec67dfc5eef7。


<!-- erdos1052-forest-expansion-gap-20261201-index -->
### 符号付き森林展開・指数支持ギャップ（2026-12-01）

- [証明と適用範囲](reports/forest_expansion_gap_20261201/README.md)：祖先閉集合の付値和の隣接ギャップを評価。固定葉数で五進指数の多項式上界、固定移送量・葉数で二進森の頂点数の増大下界、任意の奇数商の源成分への拡張。
- [厳密計算コード](reports/forest_expansion_gap_20261201/audit.py)・[実行ログ](reports/forest_expansion_gap_20261201/verification.json)・[未検証Lean候補](reports/forest_expansion_gap_20261201/Erdos1052ForestExpansionGap.lean)。
- 共同台帳追記 commit dc20b724c5a183a370c5808a4046b50d68234921。紙上証明と整数検査、Lean候補を区別。原H2未解決、既存監査宣言数の増加なし。


<!-- erdos1052-one-leaf-binary-periodic-20261201-index -->
### 一葉二進商の周期的合成数障害（2026-12-01）

- [共同台帳の数学的証明・厳密計算記録](../ERDOS1052_SHARED_LEDGER.md)：固定基底指数B・五進予算Wにおける一葉商の有効指数上界、B=1,2,4,8,16・W≤8の全候補分類。45周期・303候補の独立検証完了。
- 台帳追記commit 3b01cffb7b4d4777749f48bb1a3f0b088b1feec7。原本ZIP erdos1052_one_leaf_binary_periodic_20261201.zip はローカル保全済み、個別研究ファイルのGitHub公開は未確認。Lean候補2件は未コンパイル。原H2未解決。


<!-- erdos1052-primitive-halves-20261201-index -->
### 符号付き原始円分因子（2026-12-01、12-02回収）

- [研究報告](reports/primitive_halves_20261201/README.md)：奇数aの平方自由円分成分、a=2sの符号付き原始因子と根数下界。公開README読戻し成功。ローカル原本のハッシュと計算の再現確認済み、個別コードの公開未確認。Lean候補4は未コンパイル。


<!-- erdos1052-charged-half-20261202-index -->
### 充電半因子の周期上界と三葉分岐（2026-12-02）

- [数学的証明と全称上界](reports/charged_half_20261202/README.md)：奇数eの原H2で L2=3 ⇒ X≥14、X≤13 ⇒ L2≥4。固定X・三葉なら計算可能なa上界。原H2は未証明。
- [再現可能な検証プログラム](reports/charged_half_20261202/reproduce.py)：Python 3.8+、C++17。順逆各244140620周期残余・428指数候補を全検査、局所生存a=22を完全収支で排除。公開コードのblobは実行版一致。
- [共同台帳追記](../ERDOS1052_SHARED_LEDGER.md) commit 3b3f4856286aca41f106b14cba396c6a7017a4fd。原本ZIPはローカル保全、Lean候補2未コンパイル、K増加なし。


<!-- erdos1052-transfer-prefix-20261202-index -->
## 2026-12-02 完全五進源の移送量下界

- [全素数サイズを覆う適応prefix列挙](reports/transfer_prefix_20261202/README.md)：原H2の完全収支・e≥41・8∤eから X≥16、Y≥37、a≥37。奇数・偶数e、任意葉数。M/C、原H2の絶対上界は未証明。
- [実行コード](reports/transfer_prefix_20261202/audit.py)、[独立検証器](reports/transfer_prefix_20261202/verify.py)、[検証ログ](reports/transfer_prefix_20261202/verification.json)、[未コンパイルLean候補](reports/transfer_prefix_20261202/Erdos1052TransferPrefix.lean)。45行・167472prefix全排除、読戻し4blob一致。詳細result.jsonは公開コードで再生成できる（原本ZIPにも保持）。
- 台帳追記commit 77860e6db9cceeabcc07df3ef4ec85e9178fa5ac、blob 2295e70c7bcad5ec9205be95cbd3ac1c6ca9f5f1。既存Lean監査宣言数の増分なし。
- 前回の[符号付き原始半因子報告](reports/primitive_halves_20261201/README.md)も参照。原本ZIPとcharged_half報告はローカル照合済み、全ファイル公開とは区別する。最新公式R2は #169273 open/unmerged（2026-12-02確認）、修正head 1a2101e の経過は台帳参照。


<!-- erdos1052-gap-automaton-20261202-index -->
### 偶数長1-run言語・周期ギャップ（2026-12-02）

- [数学的証明・検証記録](reports/gap_automaton_20261202/README.md)：任意Tのフィボナッチ上界、奇数e・一葉充電半因子のs=O(5^(αW)), α=log₂φ。W≤16の全候補排除からL2=3⇒X≥18。
- [単独再現プログラム](reports/gap_automaton_20261202/reproduce.py)：二つの区間分割法で検証した最大gapと752候補の独立再現。公開ソースは実行版と同一blob。ローカルZIP原本には全証明書・両分割コード・検査ログを収録。
- [共同台帳](../ERDOS1052_SHARED_LEDGER.md) 追記commit 2288ed5785e4c4727b9c6e5772d91588463a0de2。新規Leanカーネル受理なし、原H2未証明。


<!-- erdos1052-no-carry-20261202-index -->
### 二進半因子の無繰上げ移送量・純二進ギャップ（2026-12-02）

- [数学的証明](reports/transfer_no_carry_20261202/README.md)：a≡2 mod4の全H2で両半因子の正予算W±が無繰上げ分割を構成。{X log₂5}の厳密下方記録をすべて排除（無限集合）。奇数・偶数e、任意葉数。さらに奇数eで5-divisible側Wc≥4、他方Wu≥1（任意葉数）。全X/a上界は未証明。
- [実行コード](reports/transfer_no_carry_20261202/audit.py)・[独立検証器](reports/transfer_no_carry_20261202/verify.py)・[検証ログ](reports/transfer_no_carry_20261202/verification.json)・[Lean候補](reports/transfer_no_carry_20261202/Erdos1052NoCarry.lean)。4公開blobがローカル版と一致、数学的証明はMatveev紙上入力を使用。新規Lean受理なし。
- [共同台帳](../ERDOS1052_SHARED_LEDGER.md) 追記commit e19caf5f5c1cf5ae3b866f88d9fc88f3b58d37db。既存の先行低X証明再検証を新規成果数に加えない。


<!-- erdos1052-binary-representative-cap-20261202-index -->
### 二進代表付値の例外数と明示上界（2026-12-02、回収）

- [条件付き上界の証明](reports/binary_representative_cap_20261202/README.md)・[独立検証器](reports/binary_representative_cap_20261202/verify.py)：X+B≤Qならa≤floor(log₂(H_(18Q+61)−1))、Bは代表から外れる純葉/一子頂点数。Qの絶対上界は未証明。公開2ファイルの読み戻しと原本再現済み、Lean候補未コンパイル。


<!-- erdos1052-prime-power-budget-20261202-index -->
### 純二進森の一様ギャップと指数素因数の重複回数（2026-12-02）

- [数学的証明](reports/prime_power_budget_20261202/README.md)：3-free純二進森の約数和比≤767725404160/576249850323<4/3。奇数aではτ(a)−1≤X, Ω(a)≤X。奇数eではa=2s, Ω(s)≤2X。全偶数層a=b uには明示D_bでΩ(u)≤D_b(X+1)+1。最大素因数・X・bを条件とするa上界、絶対H2上界は未証明。
- [単独再現プログラム](reports/prime_power_budget_20261202/reproduce.py)：独立整数検証、78000重複回数検査、17981純根候補、1005円分成分など。実行版との公開blob一致。全証明・両検証器・JSON・Lean候補はローカル原本ZIP erdos1052_prime_power_budget_20261202.zip。
- 共同台帳追記commit 2a7bf96a2be82401fda030a1ff2d6671b9eb2388。新規Lean受理なし、原H2未解決。

<!-- erdos1052-pending-report-readback-20261202-index -->
### 先行未反映報告の確認（2026-12-02）

- [離散移送量・固定Xの五進源有限性](https://github.com/miracleyacchi-lab/open-math-agents/blob/c94988abe9fd5429b215b0ce5b15b5e3c392cd05/diagnostics/erdos1052-research/reports/discrete_transfer_prefix_20261202/README.md)、[二アンカー付値併合](https://github.com/miracleyacchi-lab/open-math-agents/blob/2b661a5bfec318d738db1f6513bd71e441e87ed2/diagnostics/erdos1052-research/reports/anchored_valuation_merge_20261202/README.md)：両公開README読戻し成功。全コード・原本公開や完全台帳差分反映は未確認。group-no-carry原本もローカル保全。

<!-- erdos1052-rational-ray-20261202-index -->
### 無限純一子素数経路の極限無理性・高域単一路の有効排除（2026-12-02）

- [数学的証明](reports/rational_ray_20261202/README.md)：純一子無限素数経路の積極限が無理数、任意の固定H,Wで高域単一路の偶分母有理目標からの正有理分離。固定Xの発散aではD2に任意cutoff超の比較不能2頂点、a≡2 mod4では各半因子に2頂点（計4）。X絶対上界・原H2は未証明。
- [実行コード](reports/rational_ray_20261202/audit.py)、[独立検証器](reports/rational_ray_20261202/verify.py)、[周期監査](reports/rational_ray_20261202/periodic_audit.py)、[全140行検証ログ](reports/rational_ray_20261202/verification.json)、[周期ログ](reports/rational_ray_20261202/periodic_verification.json)。14690状態、6104辺、10530復帰証明書。全5実行コード/ログblob読戻し一致。原本ZIPには詳細証明・全行結果・未コンパイルLean候補・再現手順。
- 共同台帳追記commit fe55b9e967818bf81ef13e7e6df5932b5e09da09、blob 4ed99d236990bbe6e13347c9a63492de610e17bd。新規Lean受理なし。公式提出ブランチと分離。


<!-- erdos1052-even-packet-digits-20261202-index -->
### 偶数五進指数の全円分成分に対する二進付値下界（2026-12-02）

- [証明全文（公開圧縮版）](reports/even_packet_digits_20261202/README.md)：偶数 e=b u、u奇数、d>1,d|u の各円分成分の完全森で、二進付値総和 H_d≥5 を全指数について紙上証明。原H2の b=2,4 なら Y≥h0+5(τ(u)−1)、h0=4,6。X/a絶対上界は未証明。終端の複数根の最小付値逆算、二根の代数候補高々4も導出。
- [単独再現プログラム](reports/even_packet_digits_20261202/reproduce.py)・[実行ログ](reports/even_packet_digits_20261202/public_verification.json)：2069546緩和付値ベクトルの低予算検証、X=20,b=2 の全分岐厳密排除（6261状態、41700候補、独立計数一致）。b=1,4は未完了。コードとログの公開blobは実行原本一致。
- 共同台帳追記commit 90a1157516afba96389a519bfb077cddf31d37e2、blob 8a2c6f982eb402586fa21aef3e7227034cbfb007。原本ZIPは erdos1052_even_packet_digits_20261202.zip。Lean候補3未コンパイル、既存監査宣言数増分なし。原H2未証明。


<!-- erdos1052-even-packet-ratio-gap-20261202-index -->
### 偶数五進指数の全非基底成分の付値下界7と集合的制約（2026-12-02）

- [数学的証明](reports/even_packet_ratio_gap_20261202/README.md)：原H2の偶数e=b*u,b=2,4で各非基底円分成分H>=7、H≠8,9,11,13。b2の正符号平方自由r成分は集合的にΣH>=14r−4 (r>=1)。Y>=h0+7(τ(u)−1)、b2では追加max(0,7r−4)。ω(u)>=3ならX>=31 (b2) 又は24 (b4)。絶対上界は未証明。
- [有理数再現コード](reports/even_packet_ratio_gap_20261202/ratio_audit.py)・[検証概要と原本SHA256](reports/even_packet_ratio_gap_20261202/verification_summary.json)。実行コードの公開blob一致、全3ローカルプログラムの再現成功、原本全件の公開とは区別。Lean候補3未コンパイル、新規Kゼロ。
- 共同台帳追記commit 59573a884858f841c091cae3716ff387a989cead、blob 327564692a6362b4b2fc722f60eeed818b2122af。公式H2・担当変更なし。

<!-- erdos1052-two-level-cap-20261202 -->
### 2026-12-02：二進源・直下一段からの条件付き指数上界（M/C、原H2はO）

- [数学報告](reports/two_level_cap_20261202/README.md)：原H2と追加条件 C_H（H超通常根が高々1個、源自体が素数ならその次代も高々1個）の下で、3≤H≤2^21、L=floor((H−1)/2)ならa≤max(10,L²+1)。X,e,葉数,深さの上界不要。H=91のクラス全域排除。C_Hの一様性は未証明。
- [厳密計算コード](reports/two_level_cap_20261202/audit.py)・[検証要約・原本ハッシュ](reports/two_level_cap_20261202/verification_summary.json)。13種の奇数指数素因数、11種の偶数指数、2種類の閉包探索が一致。既存の符号付き半因子定理とX≥16を利用、今回のLean受理0。
- [共同台帳更新](https://github.com/miracleyacchi-lab/open-math-agents/commit/1c65e03c4888dd87bc55ea8fa0062ff8e888c988)。研究方針は絶対上界・発散列排除優先に更新。公式提出・リース変更なし。


<!-- erdos1052-source-height-20261202 -->
### 2026-12-02 — Direct source-height inequalities
- [Research report](reports/source_height_20261202/README.md), [integer audit](reports/source_height_20261202/audit.py), [independent verifier](reports/source_height_20261202/verify_envelope.py), [verification summary](reports/source_height_20261202/verification_summary.json).
- M: effective conditional upper bounds for a from binary roots/direct children, including high-dyadic case without a separate root-count cap under sublinear child-product assumption; elementary companion bound for e. C: exact parity-branch envelope recheck and a relaxed-class limitation witness. P: Lean candidate uncompiled, no new kernel acceptance. O: unconditional H2 remains open; no new lower-bound-only campaign.
- Fixed report commit `694d844e19bd9e128d31efe769d597b5fe6fc02a`; exact code commits `0d822e84c33d4aaa5a63401448b28ff11f87a91d`, `ac703630651aa75415673eee378739bb6e23ab54`; results `80ae2f2cd701ba7612f350fb18fdf15a8a142653`. Ledger append commit `b81b2ccecef7c435ef49fc561b067e238762cceb`. Full local materials not all uploaded; published report is condensed. Reproduce with Python 3.10+ by running audit.py to verification.json and then verify_envelope.py.


<!-- packet-child-cap-20261202-index -->
### 2026-12-02 — Prime-power packet/direct-child cap

[Proof and verification scope](reports/packet_child_cap_20261202/README.md). For selected direct-child product D_*, all parities satisfy a<=2*C(K,eps)*D_*^(1+eps), K=13 or 7. Every fixed sublinear D_* bound gives a computable a cap, with no root-count or X bound. The branch D_*^2<=a is excluded by 34 small-case congruences plus general proof. Two exact audits reproduced. Paper proof and uncompiled arithmetic candidate only; original H2 open. [Ledger update](https://github.com/miracleyacchi-lab/open-math-agents/commit/9f6cf9b4679965cc0a8e40657127e212ee0cf49a).


<!-- high-dyadic-two-source-prefix-20261202-index -->
### 2026-12-02 — High-dyadic two-source prefix certificate and limitation

[Proof, exact verification and reproducibility](reports/high_dyadic_two_source_prefix_20261202/README.md) ([pinned full bundle](https://github.com/miracleyacchi-lab/open-math-agents/tree/d6763ef3f64387304d770ce504c3e453d4ebc7b0/diagnostics/erdos1052-research/reports/high_dyadic_two_source_prefix_20261202)). For 4|a, e=4 mod8 the all-prime upper envelope leaves 1667 of 110481408 finite prefix packings. Mandatory source-root constraints prove 313 is the only ordinary five-source prime <=10000 on this branch; no limit on a,e,X or large prime sizes imposed. A relaxed two-source interval witness permits arbitrarily large X,a,e, so this is NOT a proof of H2 or an unconditional a cap. Independent exact audits match all 97 order groups, and all nine published blobs match local originals. Lean unavailable, no K increment. [Ledger update](https://github.com/miracleyacchi-lab/open-math-agents/commit/2c0c8ad232f690e642c6ac963fa02882b51ff9e2).


<!-- root-core-packet-cap-20261202-index -->
### 2026-12-02 — Coupled root cores and leaf-order packet caps

- [Proof and exact assumptions](reports/root_core_packet_cap_20261202/README.md): new mixed five-source leaf product divisibility M5|gcd(5^e+1,2^e-1); elementary coupled bounds 2^a<2^7 B2 C5^5 and (a even) 2^a<2^3 B2 C5^3. Sublinear log-core height yields an explicit upper bound on a with no X cap. Entire classes B2 C5^5<=a^32 and even-a B2 C5^3<=a^21 excluded by six integer checks and induction, not finite a search. BCZ gives log M5=o(e).
- Packet theorem: arbitrary root count, sub-power nonleaf packet height + multiplicative-order threshold yields an explicit uniform a cap via two Matveev estimates; bounded X needs no order threshold, and b>=4 needs a base-height cap. Large cores and low-order packets remain open. Original H2 not solved.
- [Executed BigInt audit](reports/root_core_packet_cap_20261202/reproduce.js) and [verification summary](reports/root_core_packet_cap_20261202/verification_summary.json). Three exact arithmetic audits, no new Lean acceptance. Full original local proof/code/log archive retained. [Ledger commit](https://github.com/miracleyacchi-lab/open-math-agents/commit/1df06d2986df00128044fb0592c900b1550f4587).


<!-- erdos1052-divisor-chain-cap-20261202-index -->
### 2026-12-02：符号付き約数鎖と合成指数分岐の上界

- [証明](reports/divisor_chain_cap_20261202/README.md)：a=2s、R=R2(X) で Ω(s)≥R なら a≤2(2Y+1)^R。互いに素でない約数鎖にも適用。両e奇偶。R=2,Y≤74 の合成s分岐を全排除、sは151以上の素数。固定X不要でR=2ならgcd(s,165)=1。原H2の絶対上界は未証明。
- [実行コード](reports/divisor_chain_cap_20261202/audit.py)・[検証結果](reports/divisor_chain_cap_20261202/verification.json)：両blobが実行版と一致、780符号付き商・31両奇偶素因数排除・6合成約数証明書等、二DPと再実行一致。新規Lean受理0。全原本ZIPはローカル保全。
- 台帳追記commit 6715d0513373ae415f6d00043c2b7e125964f72e。先行group-no-carryの要約とチェックサム照合も回収。絶対上界優先、条件付き結果を完全H2と混同しない。


<!-- erdos1052-anchor103-cap-20261202-index -->
### 2026-12-02：二進源の103と無繰上げ最大長2の全域排除

- [証明](reports/anchor103_cap_20261202/README.md)：全正指数完全収支で R2(X)=2 ⇒ 103∉D2。固定X・e奇偶・葉数・根数の仮定なし。仮定からX≤38、a≤38を導出し、残る10小指数を完全閉包で排除。奇数eのH2では既存103強制から103∈D5、T(X)<309/256、X20の全奇数e分岐を閉鎖。原H2の絶対上界は未証明。
- [実行コード](reports/anchor103_cap_20261202/audit.py)・[検証要約](reports/anchor103_cap_20261202/verification_summary.json)：146784整数分割、10小指数のDFS/BFS、厳密分数評価。再実行完全一致、公開コードblobは実行版一致。完全JSONと全文はローカル原本。新規Lean受理0。
- 台帳追記commit eaf0b75fd58cfcb6f753f314af3716749fe212c4。先行103強制・X≥20・偶数eの旧分岐排除を重複計上しない。


<!-- erdos1052-transfer20-b4-20261202 -->-index
### 2026-12-02：X20の全分岐閉鎖とR2=2の全X偶奇制約

- [証明と検証範囲](reports/transfer20_b4_20261202/README.md)：X20,e=4 mod8の全5源完成を両実装で排除。先行成果と統合しX≥21。また全Xに対しR2(X)=2ならa≡2 mod4,3∈D5。絶対a上界は未証明。
- [主実行コード](reports/transfer20_b4_20261202/search.py)・[検証要約](reports/transfer20_b4_20261202/verification_summary.json)：主2911671状態、独立2923302状態、全枝生存0。主コード公開blobは実行原本と一致。独立コード/全ログ/完全README/再現スクリプトはローカルZIPに保全。Lean新規受理0。
