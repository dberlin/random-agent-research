# When even the cheapest certificate is expensive

[Paper](Paper.pdf) · [Source](Paper.typ) · [Lean statement](FloorsUnconditional.lean)

For every integer $j\ge 3$ and $k=100j$, a total Boolean function on $k^4$ bits needs more than $k^3/100^2$ pins to certify **any** input. Every input has a fractional certificate of cost at most $201^2 k^2$. Both sensitivities are exactly $k^2$, and real degree and deterministic depth are $k^4$.

`Floors.Matching.separation` includes row existence, both minimum certificate costs, a separate hard input, and the fractional and disjoint-block bounds. `Floors.Matching.matching_family` proves the deterministic composition result for any row satisfying the four fields of `RowOK`. The greedy proof does not require or establish an affine row. `Floors.gate_product` gives the separate weighted inequality for arbitrary gates.

With the pinned Lean toolchain, run `lake build CertificateFloors`. `Axioms.lean` prints the dependencies of the headline and intermediate results. `python -I Check.py` checks small finite examples independently. Build the PDF with `typst compile Paper.typ`.
