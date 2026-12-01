# Erdős 1052：v₅(2ᵃ+1)≤2 の Lean 4 形式化・検証記録

## 完成した成果

PR #41 の絶対上界を、元リポジトリが指定する Lean / Mathlib 環境で形式化した。
実際に `lake --wfail build Erdos1052FiveSourceBound` を実行し、終了コード0で成功した。
さらに、最終定理を含む9宣言の公理依存を検査し、全てが標準の許容範囲に収まった。

Erdős 1052・H2 全体の証明探索は、ユーザーの指定により PR #49 までで一区切りとする。
今回の成果は次の有限的な補題の形式証明であり、H2 の全解決を意味しない。

## 1. 正確な命題

P を2,5以外の相異なる奇素数の有限集合、a≥1、e≥0 とする。

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p
\]

ならば

\[
\boxed{v_5(2^a+1)\le2.}
\]

最終宣言は次の通り。補題を含めた完全なコードは `Erdos1052FiveSourceBound.lean` にある。

```lean
theorem unitary_balance_source_bound {a e : ℕ} {P : Finset ℕ}
    (_ha : 1 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (hbalance : (2 ^ a + 1) * (5 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    padicValNat 5 (2 ^ a + 1) ≤ 2 := by
  exact source_padicValNat_five_le_two (fun p hp => (hP p hp).1) hbalance
```

名前空間は `Erdos1052FiveSourceBound`。
`Finset` により有限性と重複禁止を表現する。素数かつ2でないことが奇数条件を含意する。
`padicValNat 5` は、この版の Mathlib にある自然数の5進付値である。

中核定理 `source_padicValNat_five_le_two` は、実際には a≥1 と2・5の除外を必要とせず、
P の各要素の素数性と同じ恒等式だけから結論を証明している。
最終宣言はユーザー指定の仮定を明示した特殊化である。追加の隠れた仮定はない。

## 2. ご指定の証明との対応

| 数学上の段階 | Lean の宣言・方法 |
|---|---|
| 2の冪を mod125 で指数100の周期に還元 | `two_pow_mod_125` |
| 125∣2ᵃ+1 ⇒ a≡50 mod100 ⇒ a=50u、u奇数 | `exists_odd_mul_fifty_of_125_dvd` |
| 2⁵⁰+1∣2ᵃ+1 | `two_pow_fifty_add_one_dvd_of_125_dvd`、`Odd.nat_add_dvd_pow_add_pow` |
| 41と101が源を割る | `forty_one_and_one_hundred_one_dvd_of_125_dvd`、固定数値は `norm_num` |
| 通常素数の所属と平方非整除 | `simple_prime` |
| 41,101 がそれぞれ3を供給して矛盾 | `source_41_101_collision`、`no_pair_bad`、`no_nine` |
| 125が源を割らない | `not_dvd_125_of_balance` |
| 因数分解指数が2以下 | `source_factorization_five_le_two` |
| Mathlib の付値で2以下 | `source_padicValNat_five_le_two` |

### 法125の部分は、全ての指数を対象にしている

まず任意の自然数 a に対して

\[
2^a\bmod125=2^{a\bmod100}\bmod125
\]

を証明する。これは `Nat.mod_add_div`、`pow_add`、`pow_mul` と
`2^100 % 125 = 1` の厳密計算から導く。

その後、`Fin 100` の全剰余類について

```lean
∀ r : Fin 100, (2 ^ (r : ℕ) + 1) % 125 = 0 → (r : ℕ) = 50
```

を通常の `decide` で証明する。有限計算を任意の指数へ直接外挿しているわけではなく、
先に証明した周期式を介して a mod100 に適用している。

最後に

\[
a=50\bigl(2(a/100)+1\bigr)
\]

を得る。この手順に LTE を別途形式化する必要はない。

### 3の重複を防ぐ部分

右辺の2と5の冪は3を供給しない。
P は素数の有限集合なので、3は P に含まれていても一度だけ現れる。
供給補題は `Finset.mul_prod_erase` でその一因子を取り除き、
残りに同じ素数が存在しないことを使って平方非整除を証明する。

41と101が P に属すれば、異なる二つの因子42,102から3が一つずつ出る。
従って9が左辺を割り、平方非整除と矛盾する。

供給補題は既存の `FiveSupport` の証明を独立の証明本体として再利用した。
元のファイルでのクレジット @jacklarmer (Codex) を残している。
未完成の削減命題を前提にしていない。

## 3. 固定した環境

| 項目 | 検証した値 |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Lean コンパイラのコミット | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| 元のカタログ | `data/catalog.json` の `meta.upstreamCommit` と一致 |

元プロジェクトの `autoImplicit = false`、`relaxedAutoImplicit = false` を維持してビルドした。
`--wfail` により警告も失敗として扱った。
今回追加した対象だけをビルドし、元の未解決問題ファイルや依存パッケージは変更していない。

インポートは次の四つのみ。

```lean
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
```

## 4. 実行結果と公理監査

実際のビルド結果：

```text
✔ [1090/1091] Built Erdos1052FiveSourceBound (1.5s)
Build completed successfully (1091 jobs).
```

配布用チェッカーを通した再現検証も終了コード0。

```text
LAKE_BUILD_ACCEPTED
AXIOM_AUDIT_ACCEPTED: 9 declarations; standard whitelist only
ERDOS1052_FIVE_SOURCE_BOUND_LEAN_ACCEPTED
```

最終定理の `#print axioms` は次の結果になった。

```text
'Erdos1052FiveSourceBound.unitary_balance_source_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

`sorryAx`、新規公理、`native_decide` への依存はない。
`propext`、`Classical.choice`、`Quot.sound` は元リポジトリのチェッカーが許可する標準の三つ。
全ての中間結果から最終定理まで、同じ許容リストで検査している。

検証したソースの SHA-256：

```text
61fddefd691b508de3149b6b4edb0aec421432321dd224fac824576ba75e6cae
```

## 5. 再現方法

元リポジトリの作業用チェックアウトで、固定版の Formal Conjectures が準備済みなら：

```bash
python3 -I -X utf8 diagnostics/check_erdos1052_five_source_bound.py
```

別の場所にあるチェックアウトを使う場合：

```bash
python3 -I -X utf8 diagnostics/check_erdos1052_five_source_bound.py --fc /path/to/formal-conjectures
```

不足する Mathlib キャッシュだけを取得する場合は `--fetch-cache` を付ける。
必要なインポート四つの依存先だけを対象とする。
Lake が PATH にない場合は `--lake /path/to/lake` を指定できる。

チェッカーは以下を行う。

1. カタログ、Formal Conjectures、Lean、Mathlib の固定版を照合する。
2. 元の Lake オプションを確認し、証明モジュール用の `lean_lib` を追加する。
3. 配布ソースをコピーして `lake --wfail build Erdos1052FiveSourceBound` を実行する。
4. 9宣言の型と実際の公理依存を検査する。
5. ソースの一致とコンパイル済みモジュールの存在を確認し、ログと JSON を出力する。

固定版が異なる場合、検証したものと同じ環境だと誤認しないよう停止する。
バージョンが異なる環境での成功は、この記録では主張していない。

## 6. ファイル

* `Erdos1052FiveSourceBound.lean`：213行の完全な証明。補題の省略なし。
* `Erdos1052FiveSourceBoundAudit.lean`：型と公理依存の検査対象。
* `check_erdos1052_five_source_bound.py`：標準ライブラリのみの再現用チェッカー。
* `erdos1052_five_source_bound_build_output.txt`：実際のビルドと公理検査の出力。
* `erdos1052_five_source_bound_verification.json`：固定版、ソースハッシュ、判定を含む機械可読記録。
* `.github/workflows/verify-erdos1052-five-source-bound.yml`：同じ検証を行う独立CI。

証明の完了はローカルの実際の Lean ビルドで確認した。CI の完了を待って成立すると主張しているわけではない。

## 参考

* [PR #41：元の v₅ 上界の紙上証明](https://github.com/miracleyacchi-lab/open-math-agents/pull/41)
* [PR #49：H2 研究の直前の到達点](https://github.com/miracleyacchi-lab/open-math-agents/pull/49)
* [元リポジトリの検証仕様](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)
* [Formal Conjectures の固定コミット](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

今回の終了点は、元の仮定からの v₅(2ᵃ+1)≤2 が Lean カーネルで検証された状態である。
