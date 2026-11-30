## 7. 手動研究の統合：ea0bc1d（2026-11-30）

着手時に台帳 head 4b5b869a7ba5c5808c65e5062f758fc3bcd189bb を取得して照合。
以下は自動研究と重複させないため、直前の手動研究の完成物を登録したもの。

一次証拠：[コミット ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c](https://github.com/miracleyacchi-lab/open-math-agents/commit/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c)。
親は 2e097d2。研究ブランチ research/erdos1052-five-divisors-forcing-ea0bc1d。
成果の基準パスは diagnostics/erdos1052-five-divisors-forcing-20261130/。

| ID | 正確な主張 | 状態・一次ファイル |
|---|---|---|
| K11 | ExactData a e P, b>0, Odd v, e=b*v から τ(v)≤r₅≤L₅。b=2^s は任意の s でよい。元の IsUnitaryPerfect n と唯一の重複奇素数5から actualFiveLeaves n へ接続。 | K。CyclotomicPackets.lean, FiveDivisorCount.lean, UpstreamDivisorCount.lean。M01 をこの強い範囲で形式化済み |
| K12 | v>1, Odd v, e=2^s*v で L₅≤2 なら v は素数。v が非素数なら L₅≥3。a>0,e≥2,8∤e を加えれば L≥6。また一般に L≥3+τ(v)。 | K。FiveLeafResidual.lean, FiveDivisorCount.lean |
| K13 | ExactData, a>0,e≥2,8∤e から a≥14。元の n の padicValNat 2 に接続。 | K。SmallBinaryLowerBound.lean。上界ではない |
| K14 | 内部頂点 p+1=M Q, R=∏(q−1) の局所有理式 δ=1−ρ=(M(Q−R)−2)/(M Q−2)。リセットは δ≥1/(2q−1)、5進内部頂点は δ≥4/(5q−1)、二子 q,r の分岐は δ≥(q+r−2)/(qr−1)>1/min(q,r)。 | K：局所代数の明示的引数・不等式。GrahamPenalties.lean。全森の恒等式・対数予算への接続は M。葉に正の内部損失を課さない |
| K15 | b∈{1,2,4}, N 偶数、2^h(5^b+1)(2^R−1)=5^b(5^N−1)、4*5^(b−1)∣R、4*5^b∤R は矛盾。付値版は R>0 を明示する。 | K：条件付き算術核。PureFiveChainObstruction.lean。源・完全鎖から式と整除条件を導く接続はこのコミットでは M |
| M06 | e=2^s p, s∈{0,1,2}, p 奇素数、完全素数商 Q=(5^e+1)/(5^(2^s)+1) の残余一子成分が、倍率2だけでメルセンヌ葉に至ることは不可能。 | M+C、核心は K15。five_two_leaf_attack.md, five_two_leaf_check.py。全指数の証明であり有限検索ではない |
| M07 | M06 の残余一子鎖では m=s+v₂(p−1) 段が倍率2で、q_j=1+(Q−1)/2^j。深さ m に純2進内部リセット h≥2 が必須。H_Q≥m+4。成分が3を含まず純2進なら h_reset≥5, H_Q≥m+10。 | M。損失 (2^h−2)/(q_m−1) は小さくなり得るので、一様損失や L₅≥3 を未証明のまま仮定しない |
| C03 | ExactBalance の実際の支持で a≥6,e≥3 なら7∈P（8∤e不要）。H2 必要範囲 a≥14,e≥41,8∤e では13,19,31のうち少なくとも二つ、および19または79が存在。 | M+C。forcing_proof.md, forcing_check.py, forcing_certificates.json。全無限尾部と任意に大きい例外素数βを覆う。Lean 化は未実施。C02の7強制を正確な範囲・証拠付きで確認 |
| C04 | 15素数の欠如ごとの未排除β表。13欠如⇒e≡4 mod8,β=11,19と31が存在。19欠如⇒β=11,13,31,79が存在。 | M+C。同上。既存の親なし3分岐とe≡2 mod4結果の再現を新発見と数えない。個別13,19,31の全場合強制は未達 |
| C05 | 52素数の完全な後続閉包、唯一のβ=11、13欠如、親なし313、(a,c,e)=(182,1,68) の両付値台帳と表示H2指数条件を満たすが、R(14,41)<F(P)<2。29∣2^182+1 なのに29∉P。 | C。forcing_limit_control.py/json。完全源を満たさない緩和例であり、ExactBalance/H2の反例でも非有界性証明でもない |

### 実行検証の範囲

[verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c/diagnostics/erdos1052-five-divisors-forcing-20261130/verification.json)、
[AUDIT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c/diagnostics/erdos1052-five-divisors-forcing-20261130/AUDIT.md)。

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。
同梱 verify.py を、ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin、
--mathlib /workspace/scratch/ad552cdbcb96/mathlib で実行。
ローカル .olean を再利用しない新規出力先で29ファイル全てビルド成功。
96個の相異なる宣言に対する公理は propext, Classical.choice, Quot.sound のみ。
四つの整数・有理数検証器は全て exit 0。親22個の Lean ソースは変更なし。
83ファイルの Git blob / manifest / ブランチ先端を読戻し確認。
この96は以前の72を包含する監査数であり、72+96とは数えない。
公式チェッカーに提出・受理されたという主張ではない。

### 訂正・既存課題の更新

- 正しい商の大きさは B^p/(B+1)<Q<B^(p−1)。
- p∣Q−1 から純鎖の葉に伝わるのは ord_p(2)∣r−1。p∣r−1 ではない。
- バックログ1の残余は、倍率2だけの鎖を除外済み。所定位置の純2進リセットを経る完全一子鎖が残る。
- M01 の約数下界は K11 により完成。再度同じ形式化に着手しない。
- 一般の L₅≥3、全称の a≤A、原 H2 は引き続き O。

### 現在の手動研究の担当範囲（phase5）

1. 完全商 Q の最初のリセット以後の算術。個別合同条件の列挙ではなく全指数の構造的排除を狙う。
2. K15 の式から整除条件を導く部分、および完全商の算術式から K15 へ至る接続を Lean 化する。これは既存の τ(v) 形式化とは別の残り。
3. 自動研究の cbe0f9b0 とその依存コミットを読み、68素数・69枝という条件付き範囲を確認し、実際の二森定理・全場合の強制と照合する。自動側の既存有限枝計算は繰り返さない。

終了時に最新台帳を再取得し、この段階の成果・検証・未解決点を追記する。
