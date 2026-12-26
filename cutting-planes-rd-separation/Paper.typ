#let author = "Daniel Berlin"
#let title = "Exponential Separation of Cutting Planes from Semantic R_d(CP*) up to Polynomial Width"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.96in, y: 0.85in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)

#let ZZ = $bb(Z)$
#let RR = $bb(R)$
#let NN = $bb(N)$
#let EE = $bb(E)$
#let cX = $cal(X)$
#let cY = $cal(Y)$
#let cC = $cal(C)$
#let dom = math.op("dom")
#let val = math.op("val")
#let maj = math.op("maj")
#let poly = math.op("poly")
#let WIN = math.op("WIN")
#let CP = math.op("CP")
#let Res = math.op("Res")
#let out = math.op("out")
#let RdCP = $op("R")_d (CP^*)$
#let preceq(x) = $scripts(prec.eq)_(#x)$
#let npreceq(x) = $scripts(prec.eq.not)_(#x)$
#show table.cell: set par(justify: false)

#align(center)[
  #text(size: 15.5pt, weight: "bold", hyphenate: false)[
    Exponential Separation of Cutting Planes from Semantic $op("R")_d (CP^*)$ \
    up to Polynomial Width $d = m^(1\/10 - o(1))$
  ]

  #v(0.4em)
  #author \
  26 December 2026
]

#v(0.5em)

*Abstract.* Recent work \[1\] resolved a long-standing question of Buss–Clote and Bonet–Pitassi–Raz by constructing explicit $4$-CNF formulas $Psi_w$ of size $Theta(m)$ (encoding a layered Max/Min function $WIN$ on $m = (k + 2) W$ input bits) that admit $O(m)$-line syntactic Cutting Planes ($CP$) refutations (with $O(m^(1\/10 + o(1)))$-bit coefficients) yet require $2^(Omega(m^(1\/10 - o(1))))$ lines in semantic $CP^*$ (single linear inequalities with polynomially bounded coefficients). That lower bound relied crucially on the one-dimensional monotone staircase order $a_g (x) > b_g (y)$ of a single linear inequality, leaving open whether *disjunctions* or *arbitrary Boolean combinations* of $d$ small-coefficient inequalities—i.e., the semantic system $op("R")_d (CP^*)$, which strictly generalizes both $CP^*$ and $k$-DNF Resolution $Res(k)$—can simulate unrestricted $CP$.

We prove that they cannot, even up to *polynomial width* $d = m^(1\/10 - o(1))$. Replacing the staircase order on $a_g (x)$ by *exact-fiber* spreadness, exact-fiber shifting, and exact-fiber column density, we establish three main results. First (*Theorem 1*), for arbitrary fan-in $F >= 2$, every $R$-valued fan-in-$F$ dag solving the layered Max/Min search game of \[1\]—where each node $g$ is defined by an *arbitrary* binary relation $(a_g (x), b_g (y)) in E_g$ with $|a_g (cX)| <= R$—must satisfy $S dot R > 2^(w - 3)$. Second (*Theorem 2*), while $Psi_w$ has an $O(m)$-line strictly syntactic $CP$ refutation, every semantic refutation of $Psi_w$ of length $S$ whose lines are *arbitrary Boolean combinations* $F_g (ell_(g,1), dots, ell_(g,d))$ of at most $d >= 1$ integer linear inequalities with Alice-side coefficients in $[-W_max, W_max]$ ($W_max >= 1$, and unrestricted Bob-side coefficients, thresholds, and $2$-premise semantic rules over $\{0, 1\}$) obeys the simultaneous tradeoff
$ S > 2^(w - 3) / (v W_max + 1)^d = 2^(w - 3 - d lg(v W_max + 1)), $
where $v = Theta(m)$ is half the variable count and $w = Theta(m^(1\/10) (log m)^(-7\/10))$. In particular, $S = 2^(Omega(m^(1\/10 - o(1))))$ holds both for *polynomial width* $d = m^(1\/10 - o(1))$ with $W_max = poly(m)$ and for *constant width* $d = O(1)$ with *subexponential coefficients* $W_max = 2^(Omega(m^(1\/10 - o(1))))$. Third (*Corollary 3*), the monotone Boolean function $WIN$ has $O(m)$-size monotone real circuits yet requires size $> 2^(w-3)\/R - m = 2^(Omega(m^(1\/10 - o(1))))$ in any generalized monotone circuit whose wires carry values in arbitrary $R$-element posets whenever $2 <= R <= 2^(w\/2)$. We also analyze the exact barriers at unbounded fan-in ($F = omega(n\/w)$), unrestricted-coefficient width-$2$ disjunctions ($R >= 2^w$), and why $Psi_w$ rules out any coefficient-blind $CP$ line-count lower-bound method, and verify 18 core combinatorial and quantitative lemmas in Lean 4.36 (`CuttingPlanesRdSeparation.lean`, zero warnings, zero `sorry`).

= Introduction and main results

Cutting Planes ($CP$) \[2, 3\] is a foundational propositional proof system modeling integer linear programming over $\{0, 1\}^n$. Each line is an integer linear inequality $sum_i c_i x_i >= c_0$, derived from clause and Boolean axioms by positive integer linear combinations and Chvátal–Gomory division with rounding. The bounded-coefficient fragment $CP^*$ restricts all coefficients to be polynomially bounded in the formula size $m$. For nearly three decades after Buss–Clote \[3\] and Bonet–Pitassi–Raz \[4\], it remained open whether $CP$ is exponentially stronger than $CP^*$.

In recent work \[1\], this question was resolved via an explicit family of unsatisfiable $4$-CNF formulas $Psi_w$ of size $Theta(m)$ (encoding a layered Max/Min game on $m = (k + 2) W = Theta(w^10 (log w)^7)$ input bits): $Psi_w$ admits an $O(m)$-line syntactic $CP$ refutation (with $O(k)$-bit coefficients, $k = m^(1\/10 + o(1))$), yet every semantic refutation by single inequalities with coefficients $< 2^(k\/3)$ requires $> 2^(w - 3) = 2^(Omega(m^(1\/10 - o(1))))$ lines. The lower bound of \[1\] reduces semantic $CP^*$ refutations to *triangle-dags* \[5, 6, 7\], whose nodes are sets $Delta_g = {(x, y) : a_g (x) > b_g (y)}$ defined by the one-dimensional linear order on $RR$.

A natural and substantially stronger proof system is $op("R")_d (CP^*)$ (and its semantic generalization), introduced in the study of Krajíček's $op("R")(CP)$ \[8\] and bounded-width disjunctive cutting planes \[9, 10\]: each proof line is a disjunction—or, even more generally, an *arbitrary Boolean combination* $F_g (ell_(g,1), dots, ell_(g,d))$—of at most $d$ small-coefficient integer linear inequalities, inferred by arbitrary sound $2$-premise (or $F$-premise) semantic rules over $\{0, 1\}$. Notice that even at $d = 2$, the falsifying set $Delta_g$ of a conjunction or disjunction of two linear inequalities is *no longer a one-dimensional staircase* $a_g (x) > b_g (y)$: replacing $x$ by $x'$ with larger $a_(g,1)(x')$ may simultaneously decrease $a_(g,2)(x')$ or flip the Boolean function $F_g$. Consequently, the monotone replacement arguments of \[1\]—which require $a_g (x') >= a_g (x)$ and $b_g (y') <= b_g (y)$—do not directly apply to $op("R")_d (CP^*)$.

== Our contribution: exact-fiber adversary lifting

We show that the monotone staircase order on $a_g (x)$ can be replaced completely by *exact-fiber* arguments. Instead of requiring $a_g (x') >= a_g (x)$, we fix the exact Alice-side value $r = a_g (x) in Sigma_g$ (paying a factor of $R = |Sigma_g|$ in the union bound over fibers) and work inside the exact fiber $\{x' : a_g (x') = r\}$ and the exact compatible column set $Y_(g, r) = \{y' : (r, b_g (y')) in E_g\}$. Crucially, we keep the column-density threshold $theta = (4 N L + 4)^(-w)$ *independent of $R$*, so the spread lemma of \[1\] holds verbatim for all $R$ and all fan-ins $F >= 2$, while the column exception measure per node stays $R dot (N L + 1)^w theta = R dot 4^(-w)$. Across $S$ nodes with $S dot R <= 2^(w - 3)$, the total row exception measure is at most $S R dot 2^(1 - w) <= 1\/4$ and the total column exception measure is at most $S R dot 4^(-w) <= 2^(-w - 3)$. This yields the clean product lower bound $S dot R > 2^(w - 3)$ for *arbitrary* binary relations $E_g subset.eq Sigma_g times Gamma_g$!

== Statements of main results

We state our three main theorems. Throughout, $lg$ denotes $log_2$ and $[n] = \{1, dots, n\}$.

*Theorem 1 ($R$-valued fan-in-$F$ dag lower bound).* _Let $w >= 4$, $k >= 1$, $F >= 2$, $n >= max\{(2F + 2) w, k + 1\}$, $M = 2^k$, and $N = 1 + (w + 1) n$. Let $L$ be a multiple of $4 F n w$ satisfying_
$ L >= 11 F n w^2 ln(4 N L + 4) quad quad (L >= 22 n w^2 ln(4 N L + 4) "for" F = 2), $
_and suppose $M >= w (4 N + 2)^w$. Let $g = 1, dots, S$ be an $R$-valued fan-in-$F$ dag on $cX times cY$ for the layered Max/Min game (Section 2): each node $g$ has $Delta_g = \{(x, y) : (a_g (x), b_g (y)) in E_g\}$ for arbitrary functions $a_g : cX -> Sigma_g$ ($|Sigma_g| <= R$), $b_g : cY -> Gamma_g$, and an arbitrary relation $E_g subset.eq Sigma_g times Gamma_g$; each node is either a leaf (some input bit of $WIN$ is $1$ on $x$ and $0$ on $y$ for all $(x, y) in Delta_g$) or a fan-in-$F$ union node ($Delta_g subset.eq union.big_(t=1)^F Delta_(g_t)$ for earlier nodes $g_1, dots, g_F < g$); and $Delta_S = cX times cY$. Then_
$ S dot R > 2^(w - 3). $

Applying Theorem 1 to the explicit $4$-CNF family $Psi_w$ of \[1\] yields a simultaneous quantitative separation of ordinary syntactic $CP$ from semantic $op("R")_d (CP^*)$ (and its $F$-premise extension):

*Theorem 2 (Simultaneous quantitative separation of syntactic $CP$ from semantic $op("R")_d (CP^*)$).* _For all sufficiently large $w$, set $lambda = ceil(lg w)$, $k = 8 w lambda$, $n = k + 1$, and $L = 320 n w^2 lambda$, giving an explicit unsatisfiable $4$-CNF $Psi_w$ of size $Theta(m)$ on $N_"var" = 2 v = Theta(m)$ variables ($v = |P| = |Q|$), where $m = (k + 2) W = Theta(w^10 lambda^7)$ is the number of input bits of $WIN$, with $w = Theta(m^(1\/10) (log m)^(-7\/10)) = m^(1\/10 - o(1))$ and $k = m^(1\/10 + o(1))$. Then:_
1. _(Syntactic $CP$ upper bound \[1\]). $Psi_w$ admits an $O(m)$-line refutation using strictly permitted syntactic $CP$ rules (clause axioms, Boolean axioms $0 <= x_i <= 1$, positive integer linear combinations, and Chvátal–Gomory division with rounding) with maximum coefficient at most $2^(2 K) = 2^(O(k))$._
2. _(Semantic $op("R")_d (CP^*)$ lower bound). For any integers $d >= 1$ and $W_max >= 1$, every semantic refutation of $Psi_w$ of length $S$ whose lines are arbitrary Boolean combinations $F_g (ell_(g,1), dots, ell_(g,d))$ of at most $d$ integer linear inequalities $bold(a)_(g,i) dot P + bold(b)_(g,i) dot Q >= gamma_(g,i)$ with Alice-side coefficients in $[-W_max, W_max]$ (and arbitrary Bob-side coefficients $bold(b)_(g,i) in ZZ^v$, thresholds $gamma_(g,i) in ZZ$, Boolean combinators $F_g : \{0, 1\}^d -> \{0, 1\}$, and $2$-premise semantic rules over $\{0, 1\}$) satisfies_
   $ S > 2^(w - 3) / (v W_max + 1)^d = 2^(w - 3 - d lg(v W_max + 1)). $
   _In particular, whenever $d lg(v W_max + 1) <= (1 - epsilon) w$ for a constant $epsilon in (0, 1)$, we have $S > 2^(epsilon w - 3) = 2^(Omega(m^(1\/10 - o(1))))$. Two notable regimes follow immediately:_
   - _*Regime 1 (Polynomial width, polynomial coefficients):* For $W_max = poly(m)$ and polynomial width $d <= w \/ (2 lg(v W_max + 1)) = Omega(m^(1\/10) (log m)^(-17\/10)) = m^(1\/10 - o(1))$, every semantic $op("R")_d (CP^*)$ refutation requires $S = 2^(Omega(m^(1\/10 - o(1))))$ lines. In particular, syntactic $CP$ is exponentially separated from $k$-DNF Resolution $Res(k)$ and semantic $op("R")_d (CP^*)$ up to polynomial width $d = m^(1\/10 - o(1))$._
   - _*Regime 2 (Constant width, subexponential coefficients):* For constant width $d = O(1)$, every semantic $op("R")_d (CP^*)$ refutation requires $S = 2^(Omega(m^(1\/10 - o(1))))$ lines even with subexponential coefficients $W_max = 2^(Omega(m^(1\/10 - o(1))))$._
3. _($F$-premise extension). More generally, for any integer fan-in $2 <= F <= 4 lambda - 1$, instantiating the same construction with $n = k + 1$ and $L = 160 F n w^2 lambda$ yields an explicit $4$-CNF $Psi_(w, F)$ with $F$-dependent parameter counts $m = (k + 2) W = Theta(F^2 w^10 lambda^7)$ and $N_"var" = 2 v = Theta(m)$ that admits an $O(m)$-line syntactic $CP$ refutation yet satisfies the same lower bound $S > 2^(w - 3 - d lg(v W_max + 1))$ for arbitrary $F$-premise semantic inference rules (and similarly for any $F >= 2$ provided $n >= max\{(2F + 2) w, k + 1\}$, $M >= w (4 N + 2)^w$, and $4 F n w | L$ with $L >= 11 F n w^2 ln(4 N L + 4)$)._

*Remark 1 (Width $d$ versus proof space and line bit-size).* In Theorem 2, $d$ counts *only the number of linear threshold predicates per line*, not the formula size or bit-size of the line. Because the Boolean combining function $F_g : \{0, 1\}^d -> \{0, 1\}$ is completely unrestricted, each line may have arbitrarily large DNF/CNF representation or circuit complexity (up to $2^(2^d)$ distinct Boolean functions per line), and the Bob-side coefficients $bold(b)_(g,i)$ and thresholds $gamma_(g,i)$ may be arbitrarily large integers. Thus semantic $op("R")_d (CP^*)$ strictly contains standard disjunctive $op("R")_d (CP^*)$ (clause-width-$d$ disjunctions of $CP^*$ inequalities) as well as $d$-DNF Resolution $Res(d)$ (where $W_max = 1$).

Finally, because Theorem 1 requires no total order on $Sigma_g$, it immediately separates monotone real circuits from generalized monotone circuits carrying values in arbitrary $R$-element preorders or posets:

*Corollary 3 (Generalized $R$-valued poset monotone circuits).* _For the parameter choice of Theorem 2 and any integer $R >= 2$ (note that $R = 1$ allows only constant wires and cannot compute the non-constant function $WIN$), the monotone Boolean function $WIN$ on $m$ inputs has an $O(m)$-size monotone real circuit, yet every generalized monotone circuit for $WIN$ whose wires carry values in arbitrary $R$-element preorders (or posets) $(Sigma_g, preceq(g))$ ($|Sigma_g| <= R$) and whose fan-in-$2$ gates compute monotone maps $f_g : Sigma_(g_1) times Sigma_(g_2) -> Sigma_g$ has size_
$ S > 2^(w - 3) / R - m. $
_In particular, whenever $2 <= R <= 2^(w\/2)$, every such circuit requires size $S > 2^(w\/2 - 3) - m = 2^(Omega(m^(1\/10 - o(1))))$._

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Proof / circuit model*], [*Allowed lines / wires*], [*Upper bound*], [*Lower bound*],
  [Syntactic $CP$ \[1\]], [Single inequality, $O(k)$-bit coeff.], [$O(m)$ lines], [—],
  [Semantic $CP^*$ \[1\]], [Single inequality, coeff. $< 2^(k\/3)$], [—], [$> 2^(w-3)$],
  [*Semantic $op("R")_d (CP^*)$ (Regime 1)*], [*Any Boolean comb. of $d = m^(1\/10 - o(1))$ ineq., $W_max = poly(m)$*], [—], [*$2^(Omega(m^(1\/10 - o(1))))$*],
  [*Semantic $op("R")_d (CP^*)$ (Regime 2)*], [*Any Boolean comb. of $d = O(1)$ ineq., $W_max = 2^(Omega(m^(1\/10 - o(1))))$*], [—], [*$2^(Omega(m^(1\/10 - o(1))))$*],
  [*$R$-valued poset circuits ($2 <= R <= 2^(w\/2)$)*], [*Arbitrary $R$-element poset wires*], [$O(m)$ real gates], [*$2^(Omega(m^(1\/10 - o(1))))$*],
)
]
]

= The layered Max/Min game and $R$-valued fan-in-$F$ dags

We recall the layered Max/Min game and its hard row/column distributions from \[1\], generalized to arbitrary fan-in $F >= 2$, and formally define $R$-valued fan-in-$F$ dags.

== The layered Max/Min game, rows, and columns

Fix integers $w >= 4$, $k >= 1$, $F >= 2$, $n >= max\{(2F + 2) w, k + 1\}$, $M = 2^k$, and $N = 1 + (w + 1) n$. The game graph has $N$ *vertices* arranged in layers $0, 1, dots, w + 1$: layer $0$ consists solely of the *root* $o$, and each layer $1, dots, w + 1$ has $n$ vertices numbered $0, dots, n - 1$. Each vertex $u$ has $L$ *copies* $(u, j)$, $j in [L]$, where $L$ is a multiple of $4 F n w$ satisfying
$ L >= 11 F n w^2 ln(4 N L + 4). $

In the game, two players Max and Min build a path from layer $0$ to layer $w + 1$: Max first chooses a copy $(o, j)$ of the root and collects weight $c(j)$; from a copy $(u, j)$ outside the last layer, Min chooses a vertex $v$ in the next layer, Max chooses a copy $(v, j')$ and collects $c(u, j, v, j')$, and play moves to $(v, j')$; at a copy $(u, j)$ in layer $w + 1$, Max collects $c(u, j)$ and the game ends. Max wins iff the total collected weight is nonnegative. Each weight $c in [-2 M, 2 M)$ is encoded by the $k + 2$ binary bits of $c + 2 M in [0, 4 M)$. There are $W = L + n L^2 + w n^2 L^2 + n L$ weights and $m = (k + 2) W$ Boolean input bits; the Boolean function $WIN : \{0, 1\}^m -> \{0, 1\}$ outputs $1$ iff Max has a winning strategy. Note that $WIN$ is monotone, with weight $-2 M$ encoded as all-$0$ and $2 M - 1$ as all-$1$.

*Rows ($cX$).* A *row* $x in cX$ assigns to each vertex $u$ a *label* $(j_u, p_u) in [L] times \{0, dots, M - 1\}$ (its true copy and its *potential*). It defines the weights
$ c_x (j_o) = -p_o, quad quad c_x (u, j_u, v, j_v) = p_u - p_v, quad quad c_x (u, j_u) = p_u, $
and sets all other weights to $-2 M$. By always playing the true copy $j_u$, Max achieves total weight $0$, so $WIN(x) = 1$ for every $x in cX$.

*Columns ($cY$).* A *column* $y in cY$ assigns to each copy $(u, j)$ an *entry* $(s_(u,j), q_(u,j)) in \{0, dots, n - 1\} times \{0, dots, 2 M - 1\}$. For $u$ outside the last layer, the *successor* of $(u, j)$ is vertex $s_(u,j)$ in the next layer. The column defines
$ c_y (j) = -q_(o,j), quad quad c_y (u, j, v, j') = cases(q_(u,j) - q_(v,j') & "if" v "is the successor of" (u, j)\,, 2 M - 1 & "otherwise",) $
and in the last layer $c_y (u, j) = 2^s floor(q \/ 2^s) - 1$, where $(s, q) = (s_(u,j), q_(u,j))$ (bit positions numbered from $0$, least significant first). If Min always follows the successor, the telescoping sum gives total weight $<= -1$, so $WIN(y) = 0$ for every $y in cY$. As shown in \[1, Lemma 2.2\], whenever $0 <= p < q < 2 M$ and $s$ is the highest bit position where $p$ and $q$ differ, every $1$-bit of $p + 2 M$ is also a $1$-bit of $2^s floor(q \/ 2^s) - 1 + 2 M$.

== $R$-valued fan-in-$F$ dags

*Definition 1 ($R$-valued fan-in-$F$ dag).* _An $R$-valued fan-in-$F$ dag on $cX times cY$ is a sequence of nodes $g = 1, dots, S$, where each node $g$ carries arbitrary functions $a_g : cX -> Sigma_g$ with $|Sigma_g| <= R$, $b_g : cY -> Gamma_g$, and an arbitrary relation $E_g subset.eq Sigma_g times Gamma_g$, defining the rectangle-union_
$ Delta_g := \{(x, y) in cX times cY : (a_g (x), b_g (y)) in E_g\}. $
_Each node $g$ is either:_
- _a *leaf*: there is a single input bit of $WIN$ that equals $1$ in $x$ and $0$ in $y$ for all $(x, y) in Delta_g$; or_
- _a *fan-in-$F$ union node*: there exist $F$ earlier nodes $g_1, dots, g_F < g$ (not necessarily distinct) such that $Delta_g subset.eq union.big_(t=1)^F Delta_(g_t)$._
_Finally, the sink satisfies $Delta_S = cX times cY$._

== Safe and rooted partial pairs

A *partial row* $alpha$ chooses labels $(j_u, p_u)$ for a subset $I = dom alpha$ of vertices ($|alpha| = |I|$); write $alpha subset.eq x$ if $x$ extends $alpha$. A nonempty set $X subset.eq cX$ extending $alpha$ is *spread over $alpha$* if every partial row $gamma$ on vertices outside $dom alpha$ is extended by at most a fraction $(2 \/ (L M))^(|gamma|)$ of $X$. A *partial column* $beta$ chooses entries $(s_(u,j), q_(u,j))$ for a set $dom beta$ of $|beta|$ copies; the *density over $beta$* of $Y subset.eq cY$ is the fraction of columns extending $beta$ that lie in $Y$. Throughout, we fix the *exact $R$-independent density threshold*
$ theta := (4 N L + 4)^(-w). $

Given a partial row $alpha$ with domain $I$ and a partial column $beta$ on the copies $\{(u, j_u) : u in I\}$, the *gap* at $u in I$ is $z_u := q_(u, j_u) - p_u$. For $u in I$ outside the last layer, let $u^+$ be the successor of $(u, j_u)$; if $u^+ in I$, call $(u, u^+)$ an *arc*. Following \[1\], the pair $(alpha, beta)$ is *safe* if:
1. $0 <= z_u <= M$ for all $u in I$, and $z_o = 0$ if $o in I$;
2. the map $u |-> u^+$ is injective on $I$ (excluding the last layer), and both endpoints of every arc have the same gap;
3. for every $u in I$ in the last layer, $z_u > 0$ and $s_u$ is the highest bit position at which $p_u$ and $q_u$ differ.
The pair $(alpha, beta)$ is *rooted* if every $u in I$ with $z_u = 0$ is reachable from $o$ along arcs (with $o$ reachable iff $o in I$). A pair $(x, y) in cX times cY$ is *safe on $I$* if its restrictions to $I$ and $\{(u, j_u) : u in I\}$ form a safe pair. As in \[1, Lemma 3.5\], if $(x, y)$ is safe on the one or two vertices of a weight, then no bit of that weight is $1$ in $x$ and $0$ in $y$.

= Proof of Theorem 1 (exact-fiber adversary for $R$-valued fan-in-$F$ dags)

We give the complete, self-contained five-step proof of Theorem 1. Everywhere, $mu(dot)$ denotes the uniform normalized measure on $cX$ or $cY$.

== Step 1: Fan-in-$F$ spread lemma (with $R$-independent $theta$)

*Lemma 1 (Fan-in-$F$ spread lemma).* _Let $beta$ be a random partial column with $|beta| <= F w$ such that $Pr[gamma subset.eq beta] <= (2 \/ (L M))^(|gamma|)$ for every partial column $gamma$. Then the columns $y in cY$ that extend no member of the support of $beta$ have measure at most $theta = (4 N L + 4)^(-w)$._

*Proof.* Let $y in cY$ be uniform, and assign each copy $(u, j)$ an independent uniform color in $[h]$, where $h := L \/ (4 F n w) in NN_+$. A copy receives a specified entry and a specified color with probability $1\/H$, where $H := 2 M n h = L M \/ (2 F w)$. For each color $i in [h]$, define
$ Z_i := EE_beta [H^(|beta|) dot bold(1)[beta subset.eq y "and all copies in" dom beta "have color" i]]. $
Over the joint choice of $y$ and the coloring, $EE[Z_i] = 1$. Let $beta'$ be an independent copy of $beta$, and let $beta inter beta'$ denote the partial column on copies where $beta$ and $beta'$ agree. Pairs $(beta, beta')$ disagreeing on any shared copy contribute $0$ to $Z_i^2$, so
$ EE[Z_i^2] <= EE_(beta, beta')[H^(|beta inter beta'|)] <= EE_beta [sum_(gamma subset.eq beta) H^(|gamma|) Pr[gamma subset.eq beta']] <= (1 + H dot 2 / (L M))^(F w) = (1 + 1 / (F w))^(F w) < e. $
By Cauchy–Schwarz, $Pr[Z_i > 0] >= (EE[Z_i])^2 \/ EE[Z_i^2] > 1\/e$. Hence there exists a fixed coloring with $sum_(i=1)^h Pr_y [Z_i > 0] >= h\/e$. Under this fixed coloring, the events $\{Z_i > 0\}$ depend on disjoint sets of copies and are therefore independent over $y$, so
$ Pr_y [forall i in [h], Z_i = 0] = product_(i=1)^h (1 - Pr_y [Z_i > 0]) <= exp(-h / e). $
Because $4 e < 11$, our hypothesis $L >= 11 F n w^2 ln(4 N L + 4)$ implies
$ h / e = L / (4 e F n w) >= 11 / (4 e) w ln(4 N L + 4) > w ln(4 N L + 4) = ln(1 / theta), $
so $exp(-h\/e) <= theta$. #h(1fr) $square$

A *state* $(alpha, beta, X, Y)$ consists of a safe and rooted pair $(alpha, beta)$ with $|alpha| <= w$, a set $X subset.eq cX$ spread over $alpha$, and a set $Y subset.eq cY$ extending $beta$ with density $> theta$ over $beta$.

*Lemma 2 (Fan-in-$F$ extension lemma).* _Let $(alpha, beta, X, Y)$ be a state with $I = dom alpha$, and for each $x in X$ let $J(x)$ be a set of at most $F w$ vertices outside $I$. Then there exists $(x, y) in X times Y$ that is safe on $I union J(x)$._

*Proof.* For $v in.not I$, define $z_v := 0$ if $v = o$, $z_v := z_u$ if $v = u^+$ for some $u in I$, and $z_v := 1$ otherwise (well-defined by injectivity of $u |-> u^+$). Since $(alpha, beta)$ is rooted and $|I| <= w$, vertices of $I$ with gap $0$ lie on a path from $o$ of at most $w$ vertices, hence in layers $<= w - 1$, so their successors lie in layers $<= w$; thus $z_v > 0$ for every $v$ in the last layer $w + 1$.

For each $x in X$, define a partial column $beta_x$ on $\{(v, j_v) : v in J(x)\}$ with $q_v := p_v + z_v < 2 M$. For $v in J(x)$ in the last layer, let $s_v <= k < n$ be the highest bit position where $p_v$ and $q_v$ differ. For all other $v in J(x)$, choose distinct successors not in $I union J(x) union \{u^+ : u in I\}$. At most $|I| + |J(x)| + |I| <= (F + 2) w$ vertices are excluded in any layer, and at most $|J(x)| <= F w$ fresh successors are needed, which is possible because $n >= (2 F + 2) w$. Any $y supset.eq beta union beta_x$ makes $(x, y)$ safe on $I union J(x)$.

For uniform $x in X$, the event $gamma subset.eq beta_x$ fixes the labels $(j_v, p_v) = (j_v, q_v - z_v)$ of $|gamma|$ vertices outside $I$, hence has probability at most $(2 \/ (L M))^(|gamma|)$ because $X$ is spread over $alpha$. Since $dom beta_x inter dom beta = emptyset$ and $|beta_x| <= F w$, Lemma 1 shows that columns extending no $beta_x$ have density at most $theta$ over $beta$. Because $Y$ has density $> theta$ over $beta$, some $y in Y$ extends some $beta_x$. #h(1fr) $square$

== Step 2: Exact-fiber spread rows

Fix a set $X subset.eq cX$ and an arbitrary map $a : cX -> Sigma$ with $|Sigma| <= R$. Say a partial row $alpha$ *exact-attains* $r in Sigma$ (in $X$) if $|alpha| <= w$ and some subset of the *exact fiber* $\{x in X : a(x) = r\}$ is spread over $alpha$.

*Lemma 3 (Exact-fiber spread rows).* _For all $x in X$ outside a set of measure at most $R dot 2^(-w)$, some partial row $alpha subset.eq x$ exact-attains $a(x)$ in $X$._

*Proof.* For each fixed $r in Sigma$, let $Z_r := \{x in X : a(x) = r "and no" alpha subset.eq x "exact-attains" r "in" X\}$. We claim $mu(Z_r) <= 2^(-w)$. Suppose for contradiction that $mu(Z_r) > 2^(-w)$, and let $alpha$ be a partial row (of any size) maximizing $2^(-|alpha|) mu(Z_r | alpha)$, where $mu(Z_r | alpha)$ is the density of $Z_r$ among rows extending $alpha$. Comparing with $alpha = emptyset$ gives
$ 2^(-|alpha|) >= 2^(-|alpha|) mu(Z_r | alpha) >= mu(Z_r) > 2^(-w), $
so $|alpha| < w$ and $mu(Z_r | alpha) > 0$. Comparing $alpha$ with $alpha union gamma$ (for any partial row $gamma$ outside $dom alpha$) gives $mu(Z_r | alpha union gamma) <= 2^(|gamma|) mu(Z_r | alpha)$, so the nonempty set $Z'_r := \{x in Z_r : alpha subset.eq x\} subset.eq \{x in X : a(x) = r\}$ is spread over $alpha$. Thus $alpha$ exact-attains $r$ in $X$, contradicting $x in Z_r$ for any $x in Z'_r$. Summing $mu(Z_r) <= 2^(-w)$ over all $|Sigma| <= R$ values of $r$ gives $mu(union.big_(r in Sigma) Z_r) <= R dot 2^(-w)$. #h(1fr) $square$

== Step 3: Exact-fiber shifting

For a partial row $alpha$, nonempty $C subset.eq dom alpha$, and integer $t$, let $alpha - t bold(1)_C$ denote the partial row obtained by subtracting $t$ from $p_u$ for every $u in C$ (defined when all resulting potentials lie in $\{0, dots, M - 1\}$).

*Lemma 4 (Exact-fiber shifting).* _Assume $M >= w (4 N + 2)^w$. For all $x in X$ outside a set of measure at most $R dot 2^(1 - w)$, there exists $alpha subset.eq x$ such that $alpha$ exact-attains $a(x)$ in $X$ and, for every nonempty $C subset.eq dom alpha$, some $alpha - t bold(1)_C$ with $0 < t < M$ also exact-attains $a(x)$ in $X$._

*Proof.* Fix $r in Sigma$, a vertex set $I$ of size $1 <= |I| <= w$, and a nonempty subset $C subset.eq I$. Call a partial row $alpha$ with $dom alpha = I$ *lowest* for $(r, I, C)$ if $alpha$ exact-attains $r$ in $X$ and no $alpha - t bold(1)_C$ ($t > 0$) does. The translation classes $\{alpha - t bold(1)_C : t in ZZ\}$ (restricted to valid potentials in $\{0, dots, M - 1\}$) partition all partial rows on domain $I$. Each class contains at most one lowest member and *exactly one* member with $min_(u in C) p_u = 0$. The fraction of partial rows on $I$ having $min_(u in C) p_u = 0$ is $1 - (1 - 1\/M)^(|C|) <= |C|\/M <= w\/M$, so the rows extending a lowest partial row for $(r, I, C)$ have measure at most $w\/M$.

The number of pairs $(I, C)$ with $|I| <= w$ and $emptyset != C subset.eq I$ is at most
$ sum_(i=0)^w binom(N, i) 2^i <= sum_(i=0)^w binom(w, i) (2 N)^i = (2 N + 1)^w, $
using $binom(N, i) <= N^i <= binom(w, i) N^i$ for $0 <= i <= w$. Summing over all $|Sigma| <= R$ values $r$ and all pairs $(I, C)$, the measure of rows extending a lowest partial row for some $(r, I, C)$ is at most
$ R dot (2 N + 1)^w dot w / M <= R dot (2 N + 1)^w w / (w (4 N + 2)^w) = R dot 2^(-w), $
since $(4 N + 2)^w = 2^w (2 N + 1)^w$. Combining this with the exception set of Lemma 3 (measure $<= R dot 2^(-w)$) gives total row exception measure at most $R dot 2^(1 - w)$. Any remaining $x in X$ has the required partial row $alpha subset.eq x$. #h(1fr) $square$

== Step 4: Exact-fiber dense columns (with $R$-independent $theta$)

Fix a set $Y subset.eq cY$ and a node $g$ with $a_g : cX -> Sigma_g$ ($|Sigma_g| <= R$), $b_g : cY -> Gamma_g$, and $E_g subset.eq Sigma_g times Gamma_g$. For each $r in Sigma_g$, define the *compatible column set*
$ Y_(g, r) := \{y in Y : (r, b_g (y)) in E_g\}. $

*Lemma 5 (Exact-fiber dense columns).* _For all $y in Y$ outside a set of measure at most $R dot 4^(-w)$, every $r in Sigma_g$ with $y in Y_(g, r)$ and every partial column $beta subset.eq y$ with $|beta| <= w$ satisfy that $Y_(g, r)$ has density strictly greater than $theta = (4 N L + 4)^(-w)$ over $beta$._

*Proof.* Fix $r in Sigma_g$ and a domain $D$ of at most $w$ copies ($|D| <= w$). Partition $cY$ according to the restriction $beta = y|_D$. For each $beta$ on $D$, if $Y_(g, r)$ has density $<= theta$ over $beta$, then the set of $y in Y_(g, r)$ extending $beta$ occupies at most a $theta$-fraction of $\{y in cY : beta subset.eq y\}$. Averaging over all choices of $beta$ on $D$, the set of $y in Y_(g, r)$ whose restriction $beta = y|_D$ has density $<= theta$ has total measure at most $theta$.

Since there are $N L$ copies in total, the number of domains $D$ with $|D| <= w$ is
$ sum_(i=0)^w binom(N L, i) <= sum_(i=0)^w binom(w, i) (N L)^i = (N L + 1)^w. $
Summing over all $|Sigma_g| <= R$ values $r$ and all domains $D$, the total measure of column exceptions at node $g$ is at most
$ R dot (N L + 1)^w dot theta = R dot ((N L + 1) / (4 N L + 4))^w = R dot 4^(-w). $
#h(1fr) $square$

== Step 5: Adversary induction

*Proof of Theorem 1.* Suppose for contradiction that an $R$-valued fan-in-$F$ dag $g = 1, dots, S$ satisfies $S dot R <= 2^(w - 3)$. Append node $S + 1$ as a copy of $S$ (a fan-in-$F$ union node with all $F$ premises equal to $S$, so $Delta_(S+1) = Delta_S = cX times cY$).

Set $X_1 := cX$ and $Y_1 := cY$. For $g = 1, dots, S$, obtain $X_(g+1)$ from $X_g$ by removing the exceptions to Lemma 4 for $a_g$ on $X_g$ (letting $alpha_g (x) subset.eq x$ be the resulting partial row for each $x in X_(g+1)$), and obtain $Y_(g+1)$ from $Y_g$ by removing the exceptions to Lemma 5 for $(a_g, b_g, E_g)$ on $Y_g$. Say a state $(alpha, beta, X, Y)$ is *at $g$* if $X subset.eq X_g$, $Y subset.eq Y_g$, and $X times Y subset.eq Delta_g$.

By Lemmas 4 and 5 and the assumption $S dot R <= 2^(w - 3)$,
$ mu(X_(S+1)) >= 1 - S R dot 2^(1 - w) >= 1 - 2^(w - 3) dot 2^(1 - w) = 3 / 4, $
$ mu(Y_(S+1)) >= 1 - S R dot 4^(-w) >= 1 - 2^(w - 3) dot 2^(-2 w) = 1 - 2^(-w - 3) > theta. $
Because $mu(X_(S+1)) >= 3\/4$, for any partial row $gamma$ with $|gamma| >= 1$ the fraction of $X_(S+1)$ extending $gamma$ is at most $(L M)^(-|gamma|) \/ (3\/4) = (4\/3)(L M)^(-|gamma|) <= (2 \/ (L M))^(|gamma|)$, so $X_(S+1)$ is spread over $emptyset$. Hence $(emptyset, emptyset, X_(S+1), Y_(S+1))$ is a state at $S + 1$.

Let $g in \{1, dots, S + 1\}$ be minimal such that there exists a state $(alpha, beta, X, Y)$ at $g$, and write $I = dom alpha$.

_Leaf step._ Suppose $g$ is a leaf, so some input bit of some weight is $1$ in $x$ and $0$ in $y$ for all $(x, y) in X times Y$. Let $J(x)$ be the $1$ or $2$ vertices involved in that weight outside $I$ ($|J(x)| <= 2 <= F w$). By Lemma 2, some $(x, y) in X times Y$ is safe on $I union J(x)$, contradicting \[1, Lemma 3.5\].

_Union step._ Thus $g$ is a fan-in-$F$ union node with premises $g_1, dots, g_F < g$. Every $x in X subset.eq X_g$ belongs to $inter.big_(t=1)^F X_(g_t + 1)$, so $alpha_(g_t)(x) subset.eq x$ is defined for all $t in [F]$ with $|alpha_(g_t)(x)| <= w$. Set $J(x) := (union.big_(t=1)^F dom alpha_(g_t)(x)) without I$; then $|J(x)| <= F w$. By Lemma 2, some $(x, y) in X times Y$ is safe on $I union J(x)$. Since $(x, y) in Delta_g subset.eq union.big_(t=1)^F Delta_(g_t)$, pick $t in [F]$ such that $(x, y) in Delta_(g_t)$.

Set $r := a_(g_t)(x) in Sigma_(g_t)$, $alpha' := alpha_(g_t)(x)$, and let $beta'$ be the restriction of $y$ to the copies chosen by $alpha'$. Then $(alpha', beta')$ is safe (as a restriction of $(x, y)$ on $I union J(x)$). Since $y in Y_g subset.eq Y_(g_t + 1)$ and $(r, b_(g_t)(y)) in E_(g_t)$, Lemma 5 ensures that the exact-fiber compatible column set
$ Y' := \{y' in Y_(g_t) : y' supset.eq beta', (r, b_(g_t)(y')) in E_(g_t)\} $
has density strictly greater than $theta$ over $beta'$.

Let $C subset.eq dom alpha'$ be the set of vertices of $dom alpha'$ with gap $0$ that are not reachable from $o$ along arcs of $(alpha', beta')$. Then $o in.not C$, no last-layer vertex lies in $C$ (by safety condition (3)), and every arc of $(alpha', beta')$ has either both endpoints or neither endpoint in $C$ (since endpoints share the same gap and $u |-> u^+$ is injective). If $C = emptyset$, put $alpha'' := alpha'$; otherwise, by Lemma 4 (since $x in X_(g_t + 1)$), pick $0 < t_"sh" < M$ such that $alpha'' := alpha' - t_"sh" bold(1)_C$ exact-attains $r$ in $X_(g_t)$. Subtracting $t_"sh"$ from potentials on $C$ changes no copies, raises the gap on $C$ from $0$ to $t_"sh" in (0, M)$, preserves all equal-gap arcs, and leaves $(alpha'', beta')$ safe and rooted. In both cases, there exists a subset
$ X' subset.eq \{x' in X_(g_t) : a_(g_t)(x') = r\} $
spread over $alpha''$. For every $(x', y') in X' times Y'$, we have $a_(g_t)(x') = r$ and $(r, b_(g_t)(y')) in E_(g_t)$, hence $(x', y') in Delta_(g_t)$. Thus $(alpha'', beta', X', Y')$ is a state at $g_t < g$, contradicting minimality of $g$. Hence $S dot R > 2^(w - 3)$. #h(1fr) $square$

= Proofs of Theorem 2 and Corollary 3

== Parameter choice and the explicit $4$-CNF $Psi_w$

Following \[1, Section 4\], for large $w$ we set
$ lambda = ceil(lg w), quad quad k = 8 w lambda, quad quad n = k + 1, quad quad L = 320 n w^2 lambda. $
Then $N = 1 + (w + 1) n = Theta(w^2 lambda)$, $L = Theta(w^3 lambda^2)$, and $ln(4 N L + 4) = (5 + o(1)) ln w <= 14 lambda$ for large $w$. Hence $L$ is a multiple of $8 n w$ and satisfies $L >= 308 n w^2 lambda >= 22 n w^2 ln(4 N L + 4)$. Moreover, $w (4 N + 2)^w = 2^((2 + o(1)) w lambda) << 2^(8 w lambda) = M$, and $m = (k + 2) W = Theta(w^10 lambda^7)$, giving $w = Theta(m^(1\/10) (log m)^(-7\/10)) = m^(1\/10 - o(1))$ and $k = m^(1\/10 + o(1))$.

Write $overline(c) = c + 2 M$. The game is evaluated by backward induction from the last layer,
$ val(u, j) = min_v max_(j') (overline(c)(u, j, v, j') + val(v, j')), quad quad val = max_j (overline(c)(j) + val(o, j)), $
implemented by a monotone circuit $cC$ of at most $2 W$ binary sum, minimum, and maximum gates whose values lie in $[0, 2^K)$ with $K = k + 2 + ceil(lg(w + 3))$ and $W K = Theta(m)$. Max wins iff $val >= T := 2 M (w + 3)$.

A *word* $A = (A_0, dots, A_(K-1))$ of Boolean variables represents the integer $sum_(i=0)^(K-1) 2^i A_i$. For words $A, B, G$, the $4$-CNF $[A + B = G]$ introduces carry variables $d_0, dots, d_K$ with unit clauses $not d_0, not d_K$ and, for each $i < K$, the 14 clauses (eight of width $4$, six of width $3$) enforcing $G_i = A_i xor B_i xor d_i$ and $d_(i+1) = maj(A_i, B_i, d_i)$. An *encoding* of $cC$ assigns a word to every input (forcing bits $>= k + 2$ to $0$) and every gate $G$ with arguments $A, B$: $[A + B = G]$ for a sum; $[A + A' = G], [B + B' = G]$ for a maximum; $[G + A' = A], [G + B' = B]$ for a minimum, with selector variable $sigma$ and clauses $not sigma or not A'_i$, $sigma or not B'_i$ ($i < K$).

The explicit $4$-CNF $Psi_w$ consists of two disjoint encodings of $cC$ (with words $P_g$ in the *first half* and $Q_g$ in the *second half*), together with:
- *(a)* $[U + U' = P_out]$ with unit clauses setting $U = T$ (first half);
- *(b)* $[Q_out + V' = V]$ with unit clauses setting $V = T - 1$ (second half);
- *(c)* the monotonicity clauses $not P_(g,i) or Q_(g,i)$ for every input $g$ and $i < k + 2$.
Thus $Psi_w$ has $N_"var" = 2 v = Theta(m)$ variables (partitioned symmetrically into $v = |P|$ first-half variables and $v = |Q|$ second-half variables) and $Theta(m)$ clauses. An input assignment extends to a solution of the first half iff $WIN$ accepts it, and to the second half iff $WIN$ rejects it; clauses (c) force the first input to be bitwise $<=$ the second, so $Psi_w$ is unsatisfiable.

== Proof of Theorem 2

*Part 1 (Verified syntactic $CP$ upper bound \[1, Proposition 4.4\]).* We summarize why $Psi_w$ has an $O(m)$-line refutation using *strictly permitted syntactic $CP$ rules* (clause axioms, Boolean axioms $0 <= xi <= 1$, positive integer linear combinations, and Chvátal–Gomory division with rounding):
1. *Adder equations (`lem:adder` of \[1\]):* For each bit position of $[A + B = G]$ (summands $a, b, c$, sum bit $s$, carry $d$, $e = a + b + c$), adding $-d >= -1$ to the three majority clauses $a+b-d >= 0$, $a+c-d >= 0$, $b+c-d >= 0$ and dividing by $2$ yields $e - 2 d >= 0$; combining two majority clauses with $a - b - c - s >= -2$ and Boolean bounds gives $3 a - 3 s - 3 d >= -5$, hence $a - s - d >= -1$ by division, and symmetrically $e - 3 s - 3 d >= -3$; finally $7(e - s - 2 d) = 4(e - 2 d) + (e - s) + 2(e - 3 s - 3 d) >= -6$ rounds to $e - s - 2 d >= 0$. By symmetry under negation, $e - s - 2 d = 0$. Weighting position $i$ by $2^i$ derives $A + B = G$ in $O(K)$ syntactic $CP$ lines.
2. *Case-elimination via leading-bit induction (`lem:cases` of \[1\]):* From $Q - P + 2^K tau >= 0$ for both $tau in \{sigma, 1 - sigma\}$, decompose $Q - P = 2^(K-i) H_i + D_(K-i)$ where $H_i$ is the difference of the top $i$ bits and $-D_r >= -(2^r - 1)$ holds from Boolean bounds. Inductively from $H_(i-1) >= 0$ we get $H_i = 2 H_(i-1) + Q_(K-i) - P_(K-i) >= -1$; adding the bound on $D_(K-i)$ and dividing by $2^(K-i)$ yields $H_i + 2^i tau >= 0$; adding $(2^i - 1)$ copies of $H_i >= -1$ and dividing by $2^i$ yields $H_i + tau >= 0$; summing over $tau in \{sigma, 1 - sigma\}$ gives $2 H_i >= -1$, which rounds to $H_i >= 0$. At $i = K$ this derives $Q - P >= 0$ in $O(K)$ syntactic $CP$ lines.
3. *Bottom-up derivation:* Derive $Q_g - P_g >= 0$ gate by gate (inputs from clauses (c); sums from adder equations; max/min gates via `lem:cases` on the selector $sigma$). Combining $Q_out - P_out >= 0$ with $P_out >= T$ from (a) and $-Q_out >= 1 - T$ from (b) yields $0 >= 1$ in $O(W K) = O(m)$ lines, with every coefficient bounded in absolute value by $2^(2 K) = 2^(O(k))$.

*Part 2 (Semantic $op("R")_d (CP^*)$ lower bound).* Fix for each row $x in cX$ a satisfying assignment $P(x) in \{0, 1\}^v$ to the first half of $Psi_w$ matching the input bits of $x$, and for each column $y in cY$ a satisfying assignment $Q(y) in \{0, 1\}^v$ to the second half matching $y$.

Consider any semantic refutation of $Psi_w$ of length $S$ whose lines $g = 1, dots, S$ have the form $F_g (ell_(g,1), dots, ell_(g,d))$, where each $ell_(g,i)$ is an integer linear inequality $bold(a)_(g,i) dot P + bold(b)_(g,i) dot Q >= gamma_(g,i)$ with $||bold(a)_(g,i)||_infinity <= W_max$. For each line $g$, define
$ a_g (x) &:= (bold(a)_(g,1) dot P(x), dots, bold(a)_(g,d) dot P(x)) in ZZ^d, \
  b_g (y) &:= (bold(b)_(g,1) dot Q(y) - gamma_(g,1), dots, bold(b)_(g,d) dot Q(y) - gamma_(g,d)) in ZZ^d, $
and let $E_g subset.eq Sigma_g times ZZ^d$ be the falsifying relation
$ E_g := \{(bold(u), bold(v)) in Sigma_g times ZZ^d : F_g (bold(1)[u_1 + v_1 >= 0], dots, bold(1)[u_d + v_d >= 0]) = 0\}. $
Then $(x, y) in Delta_g$ iff $(P(x), Q(y))$ falsifies line $g$. Every clause of type (c) gives a leaf; every other axiom of $Psi_w$ is satisfied by all $(P(x), Q(y))$ and thus has $Delta_g = emptyset$ (trivially a leaf); every $2$-premise semantic inference gives a fan-in-$2$ union node; and the final contradiction has $Delta_S = cX times cY$.

To bound $R = max_g |a_g (cX)|$, fix any single linear form $bold(a) dot P(x)$ with $bold(a) in [-W_max, W_max]^v$ and $P(x) in \{0, 1\}^v$. Let $S_+ := sum_(j : a_j > 0) a_j$ and $S_- := sum_(j : a_j < 0) (-a_j)$. Then every value $bold(a) dot P(x)$ is an integer in $[-S_-, S_+]$, an interval containing exactly
$ S_+ + S_- + 1 = sum_(j=1)^v |a_j| + 1 = ||bold(a)||_1 + 1 <= v W_max + 1 $
integers. Taking the $d$-fold product over $i = 1, dots, d$, each map $a_g$ takes at most
$ R <= (v W_max + 1)^d $
distinct values. Applying Theorem 1 (with $F = 2$) yields
$ S > 2^(w - 3) / R >= 2^(w - 3) / (v W_max + 1)^d = 2^(w - 3 - d lg(v W_max + 1)). $
Whenever $d lg(v W_max + 1) <= (1 - epsilon) w$, we immediately obtain $S > 2^(epsilon w - 3) = 2^(Omega(m^(1\/10 - o(1))))$. Regimes 1 and 2 follow by substituting $W_max = poly(m)$ (giving $lg(v W_max + 1) = O(log m)$ and $d <= w \/ (2 lg(v W_max + 1)) = Omega(m^(1\/10) (log m)^(-17\/10))$) and $d = O(1)$ (allowing $W_max = 2^(Omega(w)) = 2^(Omega(m^(1\/10 - o(1))))$).

*Part 3 ($F$-premise extension).* For $2 <= F <= 4 lambda - 1$, $n = k + 1 = 8 w lambda + 1 >= (2 F + 2) w$, and $L = 160 F n w^2 lambda$, we have $4 F n w | L$, $N = Theta(w^2 lambda)$ (so $M = 2^(8 w lambda) >= w (4 N + 2)^w$ as before), and $ln(4 N L + 4) = (5 + o(1)) ln w <= 14 lambda$, hence $11 F n w^2 ln(4 N L + 4) <= 154 F n w^2 lambda <= L$ for large $w$. The resulting formula $Psi_(w, F)$ has $F$-dependent size parameters $m = (k + 2) W = Theta(F^2 w^10 lambda^7)$ and $v = Theta(m)$; both the syntactic $CP$ upper bound of Part 1 and the exact-fiber lower bound of Part 2 (now invoking Theorem 1 with fan-in $F$) apply verbatim. More generally, the same proof applies to any $F >= 2$ whenever $n >= max\{(2 F + 2) w, k + 1\}$, $M >= w (4 N + 2)^w$, and $4 F n w | L$ with $L >= 11 F n w^2 ln(4 N L + 4)$ for the resulting $F$-dependent $v, m$. #h(1fr) $square$

== Proof of Corollary 3 (generalized $R$-valued poset monotone circuits)

*Proof.* The $O(m)$-size monotone real circuit for $WIN$ is constructed in \[1, Proposition 4.5\] by computing each weight $overline(c)$ from its $k + 2$ bits in $O(k)$ additions, applying $cC$, and thresholding at $T$.

Conversely, let $R >= 2$ and let $C$ be any generalized monotone circuit of size $S$ (number of gates) computing $WIN$ whose wires carry values in arbitrary preorders $(Sigma_g, preceq(g))$ with $|Sigma_g| <= R$ and whose fan-in-$2$ gates compute monotone functions $f_g : Sigma_(g_1) times Sigma_(g_2) -> Sigma_g$. Associate to each input bit and each gate $g$ the functions $a_g (x) := val_g (x) in Sigma_g$, $b_g (y) := val_g (y) in Sigma_g$, and the non-dominance relation
$ E_g := \{(u, v) in Sigma_g times Sigma_g : u npreceq(g) v\}. $
Input wires yield leaves (on $\{0, 1\}$, $a_g (x) lt.eq.not b_g (y)$ means $a_g (x) = 1$ and $b_g (y) = 0$). Any constant wire $g$ (evaluating to a fixed element $c_g in Sigma_g$) satisfies $c_g preceq(g) c_g$ by preorder reflexivity, hence $Delta_g = emptyset$, which is vacuously a leaf and needs no extra dag nodes beyond the $m$ input wires and $S$ gates (or, if included among the $S$ gates, is a valid leaf). For any gate $g$ with inputs $g_1, g_2$, if $(x, y) in Delta_g$ (i.e., $f_g (a_(g_1)(x), a_(g_2)(x)) npreceq(g) f_g (b_(g_1)(y), b_(g_2)(y))$), monotonicity of $f_g$ forces either $a_(g_1)(x) npreceq(g_1) b_(g_1)(y)$ or $a_(g_2)(x) npreceq(g_2) b_(g_2)(y)$, so $Delta_g subset.eq Delta_(g_1) union Delta_(g_2)$. The output wire has $Delta_out = cX times cY$ because $WIN(x) = 1$ and $WIN(y) = 0$. Thus the $m$ input wires together with the $S$ gates form an $R$-valued fan-in-$2$ dag of size $S + m$. By Theorem 1, $(S + m) dot R > 2^(w - 3)$, so $S > 2^(w - 3)\/R - m$. #h(1fr) $square$

= Structural barriers

Our exact-fiber framework also illuminates three sharp boundaries where the method necessarily breaks down:

1. *Unbounded-fan-in semantic rules ($F = omega(n\/w)$).* In Theorem 1, Lemma 2 requires $n >= (2 F + 2) w$ so that fresh distinct successors can be chosen for all $|J(x)| <= F w$ vertices outside $I union J(x) union \{u^+ : u in I\}$, and Lemma 1 requires $L >= 11 F n w^2 ln(4 N L + 4)$. When $F = omega(n\/w)$, the adversary can no longer simultaneously extend all $F$ premises' remembered vertex sets within a single layer of width $n$. Indeed, with unbounded fan-in $F = Theta(m)$, a single semantic rule directly infers $0 >= 1$ from all clauses of $Psi_w$ in one step.
2. *Unrestricted-coefficient width-$2$ disjunctions ($R >= 2^w$).* When coefficients are unrestricted, $R$ can reach $2^(Omega(k)) >> 2^w$, and even a width-$2$ disjunction of the form
   $ (a(x) - b(y) >= 1) or (b(y) - a(x) >= 1) $
   is falsified *exclusively on the equality diagonal* $a(x) = b(y)$. Here the union bound $S R <= 2^(w - 3)$ vacates completely, and exact-fiber shifting cannot preserve membership in the diagonal: shifting a row's potentials changes $a(x)$ and immediately exits the fiber $a(x) = b(y)$.
3. *Inapplicability of coefficient-blind $CP$ line-count lower-bound methods.* Unlike formulas proved hard for unrestricted $CP$ or Lovász–Schrijver length (such as \[11\]), $Psi_w$ admits an $O(m)$-line *ordinary syntactic $CP$ refutation* (Theorem 2, Part 1, using $O(k)$-bit coefficients and $O(k)$-round Chvátal–Gomory derivations). While a short syntactic $CP$ refutation does *not* by itself rule out low-degree linear pseudo-expectations or high Chvátal–Gomory rank (as shown by Grigoriev's Knapsack lower bounds and $Omega(k)$ CG-rank phenomena), it immediately rules out any *coefficient-blind* $CP$ *line-count* (proof-size) lower-bound method. Consequently, every proof-length lower bound for $Psi_w$ must fundamentally exploit the small-range constraint $R$ on Alice-side evaluations.

= Formal verification in Lean 4.36

To provide machine-checked assurance for the combinatorial, measure-theoretic, and quantitative core of Theorems 1 and 2 and Corollary 3, we formalized 18 core theorems in Lean 4.36 (`CuttingPlanesRdSeparation.lean`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms only. Table 2 maps the verified Lean theorems to the corresponding steps of this paper.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper result*], [*Verified Lean 4.36 theorems (`CuttingPlanesRdSeparation.lean`)*], [*Count*],
  [Combinatorial counting bounds ($(I, C)$ pairs and column domains $D$)], [`shift_pair_count_le`, `shift_pair_count_lt`, `col_domain_count_le`], [3],
  [Theorem 1 Steps 2–3 (Exact-fiber shift measure, total row exceptions, $mu(X_(S+1)) >= 3\/4 =>$ spread over $emptyset$)], [`shift_measure_bound`, `row_total_exception_bound`, `spread_over_empty_of_ge_three_quarters`], [3],
  [Theorem 1 Steps 1 & 4 (Fan-in-$F$ spread exponent $h\/e >= ln(1\/theta)$, column exception bounds, $mu(Y_(S+1)) > theta$)], [`col_per_node_bound`, `col_total_exception_bound`, `col_surviving_gt_theta`, `spread_exp_condition`], [4],
  [Theorem 1 Step 5 (Exact-fiber membership and rectangle inclusion $X' times Y' subset.eq Delta_(g_t)$)], [`exact_fiber_membership`, `exact_fiber_rectangle_subset`], [2],
  [Theorem 2 (Alice linear sum range $[-S_-, S_+]$, tuple cardinality $<= (v W_max + 1)^d$, simultaneous tradeoff)], [`alice_linear_sum_range`, `alice_linear_sum_card_le`, `rd_cp_star_tuple_card_le`, `rd_cp_star_lower_bound`, `simultaneous_tradeoff_exp`], [5],
  [Corollary 3 ($R$-valued poset monotone circuit size lower bound)], [`poset_monotone_circuit_lb`], [1],
)
]
]

_Scope of formalization._ This is a *partial formalization* (in `namespace CuttingPlanesRdSeparation`) machine-checking the 18 core combinatorial, measure, cardinality, and exponent lemmas in Table 2; the full game/adversary induction of Section 3 and the syntactic $CP$ upper bound of Section 4 (building on \[1\]) remain paper proofs.

= Conclusion

By replacing the one-dimensional staircase order of single linear inequalities with exact-fiber spreadness, shifting, and column density—while keeping the column-density threshold $theta = (4 N L + 4)^(-w)$ independent of $R$—we have shown that ordinary syntactic Cutting Planes ($CP$) is exponentially stronger than semantic $op("R")_d (CP^*)$ even up to *polynomial width* $d = m^(1\/10 - o(1))$, and even for arbitrary Boolean combinations of $d$ small-coefficient inequalities under arbitrary $F$-premise semantic rules. Determining whether an analogous separation holds for $op("R")_2 (CP)$ with *unrestricted* coefficients, or improving the width exponent beyond $m^(1\/10 - o(1))$, remain compelling open problems.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] Anthropic Crypto-Notes. _Cutting planes need large coefficients._ 2026. `https://github.com/anthropics/crypto-notes/tree/main/notes/000177-cutting-planes-need-large-coefficients` \
\[2\] W. Cook, C. R. Coullard and G. Turán. _On the complexity of cutting-plane proofs._ Discrete Applied Mathematics 18(1), 1987, pp. 25–38. \
\[3\] S. R. Buss and P. Clote. _Cutting planes, connectivity, and threshold logic._ Archive for Mathematical Logic 35(1), 1996, pp. 33–62. \
\[4\] M. L. Bonet, T. Pitassi and R. Raz. _Lower bounds for cutting planes proofs with small coefficients._ Journal of Symbolic Logic 62(3), 1997, pp. 708–728 (STOC 1995). \
\[5\] P. Pudlák. _Lower bounds for resolution and cutting plane proofs and monotone computations._ Journal of Symbolic Logic 62(3), 1997, pp. 981–998. \
\[6\] A. Garg, M. Göös, P. Kamath and D. Sokolov. _Monotone circuit lower bounds from resolution._ Theory of Computing 16(13), 2020, pp. 1–30 (STOC 2018). \
\[7\] D. Sokolov. _Dag-like communication and its applications._ Computer Science Symposium in Russia (CSR 2017), LNCS 10304, Springer, 2017, pp. 294–307. \
\[8\] J. Krajíček. _Discretely ordered modules as a first-order extension of the cutting planes proof system._ Journal of Symbolic Logic 63(4), 1998, pp. 1582–1596. \
\[9\] N. Fleming, P. Kothari and T. Pitassi. _Semialgebraic proofs and efficient algorithm design._ Foundations and Trends in Theoretical Computer Science 14(1–2), 2019, pp. 1–221. \
\[10\] Y. Filmus, P. Hrubeš and M. Lauria. _Semantic versus syntactic cutting planes._ STACS, 2016, pp. 35:1–35:13. \
\[11\] Anthropic Crypto-Notes. _Lovász–Schrijver proofs need exponential length._ 2026. `https://github.com/anthropics/crypto-notes/tree/main/notes/000176-lovasz-schrijver-exponential-length`
