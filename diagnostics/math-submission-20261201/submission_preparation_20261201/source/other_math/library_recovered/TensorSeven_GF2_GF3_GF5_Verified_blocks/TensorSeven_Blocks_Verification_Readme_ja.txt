2026-11-28 | 7×m×m テンソル接空間の独立計算証明書

【対象と正確な計算結果】
  基点 7×28×28: GF(5), 接空間 5488×5670, 行階数5488。
  基点 7×29×29: GF(5), 接空間 5887×6110, 行階数5887。
  偶数次元側の BORDER: GF(3), A:812×829, B:829×812, A B=I_812。
  奇数次元側の BORDER: GF(3), A:840×859, B:859×840, A B=I_840。
  共通の CROSS: GF(2), A:28×28, A B=I_28。

【検証方法】
  すべての計算をPython標準ライブラリだけで再現可能。
  python3 -I -X utf8 verify_tensor_7_28_gf5.py
  python3 -I -X utf8 verify_tensor_7_29_gf5.py
  python3 -I -X utf8 verify_border_7_pure_python.py 28
  python3 -I -X utf8 verify_border_7_pure_python.py 29
  python3 -I -X utf8 verify_tensor_cross_fixed.py
  ※ 7×28/29 の各GF(5)行列階数計算は数十秒かかる。BORDERとCROSSは約1秒。

【数学的帰結の方向性（Lean未形式化）】
  既存のSixSliceTensor.grow（R1.H2.R2のLean還元に含まれる）を、
  各基点・BORDER・CROSSの複素接空間全射性に適用すると、
    7×(28+2t)×(28+2t) は 90+7t 個の点で接空間が全体を張る。
    7×(29+2t)×(29+2t) は 94+7t 個の点で接空間が全体を張る。
  有限体の最大行階数は整数係数の非零小行列式を与えるため、
  対応する複素接空間でも全射性が得られる。

  ただし必要な階数は以下のとおり。
    偶数 m=2k, k≥14:
      ceil(7m²/(2m+5))=7k-8 （増分+7がずっと続く）。
    奇数 m=2k+1, k≥14:
      ceil(7m²/(2m+5))=7k-4  （14≤k≤41; 29≤m≤83）
                            =7k-5  （k≥42; m≥85）。
    恒等式 7(2k+1)²=(4k+7)(7k-5)+(42-k) が根拠。
  奇数 m=83→85 では必要な点数は283→289（増分6）なので、
  毎回7点追加するgrowだけでは以降の期待階数を達成できない。
  m≥85の奇数系列にはさらに新構成が必要。

【提出状態】
  このZIPは計算証明書およびLean証明の候補を含むが、
  GF(3)/GF(5) の大規模証明書をLeanカーネルが検証したわけではない。
  H2の一般命題は未完成、正式な解決PRは提出していない。
  TensorSevenOddRank.lean と TensorSevenEvenRank.lean は未型検査の算術証明候補。
  前の7×8×8用の完全Lean証明は別途ローカル検証中。

【参考の公的コード】
  https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean
  https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/
