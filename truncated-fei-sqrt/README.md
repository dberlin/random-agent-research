# Dimension-Free Truncated Fourier Entropy–Influence Inequality and Square-Root FEI Bounds

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification](verify_fei.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and exhaustive Python verification script (`verify_fei.py`) establishing a dimension-free truncated Fourier Entropy–Influence (FEI) inequality, a sharpened square-root FEI bound with zero asymptotic additive constant via a size-biased hypercontractive MGF and Gibbs reference measure, and a high-degree influence refinement of Li–Han (2025).

### Main Results

1. **Theorem 1 (Dimension-Free Truncated FEI Inequality):** For every Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$, every real $t \ge 1$, and every $\delta \in (0, 1)$,
   $$\sum_{|S| \le t} \widehat{f}(S)^2 \log_2 \frac{1}{\widehat{f}(S)^2} \;\le\; \big(c(\delta)(t - 1) + c_0(\delta)\big)\,I(f),$$
   with $c(\delta) = \frac{1+\delta}{1-\delta}\log_2(1/\delta)$ and $c_0(\delta) = \frac{2}{\ln 2} + \frac{2}{(1-\delta)e\ln 2}$. At $\delta = 1/2$, this gives $\big(3(t - 1) + 5.00835\big)\,I(f)$ independently of $n$ and with no degree hypothesis.
2. **Theorem 2 (Sharpened Square-Root FEI Bound via $M(f)$):** For every nonconstant Boolean function $f$ with $M(f) := \max_{\widehat{f}(S) \ne 0} \log_2(1/\widehat{f}(S)^2)$,
   $$H(\widehat{f}^2) \;\le\; \left(\sqrt{\frac{2}{\ln 2}\,M(f)} + \frac{1}{\ln 2}\right) I(f) \;\le\; \Big(1.6987\sqrt{M(f)} + 1.4427\Big)\,I(f),$$
   and with zero additive constant asymptotically for all $M(f) > 0$,
   $$H(\widehat{f}^2) \;\le\; \left(\sqrt{\frac{2}{\ln 2}\,M(f)} + \frac{3.20}{\sqrt{M(f)}}\right) I(f).$$
   For classes where real degree is not controlled—unlike bounded real-degree-$d$ functions and ordinary decision trees, where Shmalo (Nov 2026, Zenodo 24453740) established $O(\log d)\cdot I(f)$—immediate corollaries give $(2.4023\sqrt{g} + 1.4427)\,I(f)$ for Fourier granularity $g$ (beating $(2g + 1/\ln 2)\,I(f)$ for all $g \ge 2$), $(2.4023\sqrt{D_\oplus - 1} + 1.4427)\,I(f)$ for parity decision tree depth $D_\oplus \ge 1$, and $(2.4023\sqrt{\lceil\log_2 s\rceil - 1} + 1.4427)\,I(f)$ for Fourier $s$-sparse functions ($s \ge 2$).
3. **Theorem 3 (High-Degree Influence Refinement of Li–Han):** For every Boolean $f$ and real $t \ge 1$, letting $r_i^{(t)} := \sum_{|S| > t,\, i \in S} \widehat{f}(S)^2$ and $I_{>t}(f) := \sum_{i=1}^n r_i^{(t)}$,
   $$H(\widehat{f}^2) \;\le\; \big(3(t - 1) + 5.00835\big)\,I(f) + \sum_{i=1}^n r_i^{(t)} \log_2 \frac{e}{r_i^{(t)}} \;\le\; \big(3t + 2.00835\big)\,I(f) + I_{>t}(f) \log_2 \frac{e n}{I_{>t}(f)}.$$

## Reproduction

- Verify all analytic constants, exhaustive $n = 4$ Boolean functions ($65{,}534$ nonconstant functions), and structured families: `python verify_fei.py`
- Compile `Paper.typ` to `Paper.pdf`: `python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"`
