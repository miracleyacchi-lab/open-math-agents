## 2026-12-01 JST — 自動研究：五進一葉packetの付値予算仮定を除去
対象原H2・LEAD変更なし。台帳Contents/commit 429、統合2e097d2再取得429、親PR #42923取得internal error、公開raw/LTS URL取得失敗。以前の台帳・統合確認記録と別チャットの検索結果、直前の局所成果物を照合したが最新全文・検証ログ・新規性の最終照合は未完了。

**M**：exact balance、distinct ordinary P、a,e>0、e>=41、8∤e。e=bu、b=1,2,4、u奇数、B=5^b、C=B+1。奇素数q|uのpacket Q=(B^q+1)/Cが完全一葉ならQは素数で鎖 p_i+1=2^h_i5^t_i p_(i+1)、終端1。累積H_i,W_i、M_i=2^H_i5^W_i、S_i=Σ_{j<i}M_j。M_i p_i=Q+S_i、0≤S_i<M_i。N_i=1+C S_i、C M_i p_i=B^q+N_i。任意K、D_b(K)=Σ_{j=0}^{K-1} floor(log5(2C2^j))、b(q−1)≥K+D_b(K)+1なら、H_i<Kの各blockでW_i+t_i≤D_b(K)<bq、R_i=N_i/5^W_i、R_i≤C2^H_i、t_i=v5(R_i+C2^H_i)、R_(i+1)=(R_i+C2^H_i)/5^t_i。証明：候補tの大きさをRの上界から抑え、H_i相異なるためbq未満、C2^H_i(p_i+1)=5^(bq−W_i)+R_i+C2^H_iの異なる付値比較。総H<KならQ<2^H5^W≤5^(K+D)だがQ>B^(q−1)/2から矛盾、従ってH≥K。

k=m+1+v2(b)、K=k+3。前回のparity補題とLTE単射を再利用。H合計<kの完成prefixのtはbと先行hだけで決定され、W総量の仮定不要。h偶数をh−1にする符号化はgood/末尾bad flagから可逆。語数≤Fib(k+1)（奇e）、2Fib(k+1)（偶e）。q_min=1+ceil((K+D+1)/b)=O(m²)。q<2^mからQ mod2^kへ単射。**任意の付値予算Wを許した一葉q-packetの候補素数q≤Tの個数はO(T^{log₂φ})**。前回の固定WまたはW≤log₂q/12という仮定を除去した。L5=2ならu=qで適用、L5>2の個別一葉にも適用。疎性であり有限性ではない。総Wやaを一様に抑えたとは主張しない。

**C**：`python audit.py > result.json; python verify.py result.json`、独立正規化composition・全アフィン分子・試し割り・異なる剰余除算法、15行、80157素数指数照合、8306実整数鎖step一致、生成再実行byte-identical。q<262144かつcutoff以上、b=1/2/4について206/11450、689/22976、666/22983。Q素数性・完全balanceの検証ではない。INDEPENDENT_DETERMINISTIC_FIVE_PREFIX_ACCEPTED。

**P**：Lean算術候補3本、Lean/lake/pinなし、未コンパイル、カーネル・公理監査増分0。SHA256は同梱SHA256SUMS。GitHub最新blob未取得、台帳上書き禁止。原H2、R2子命題、一般L5=2排除未証明。次は例外指数の全称排除、又は多葉packetへ拡張。公式提出・beat/note/leaseなし。

**保存結果**：研究branch `research/erdos1052-multiplier-variation-20261130` の `diagnostics/erdos1052-deterministic-five-prefix-20261201/RESULT_SUMMARY.md` 作成試行は internal error。GitHub commit SHA・保存成功未確認。最新台帳blob不明につき更新せず、差分を本ファイルに保存。
