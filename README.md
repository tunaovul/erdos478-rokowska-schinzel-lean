# The Rokowska–Schinzel theorem on distinct factorials mod p in Lean 4

[![Lean Action CI](https://github.com/tunaovul/erdos478-rokowska-schinzel-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tunaovul/erdos478-rokowska-schinzel-lean/actions/workflows/lean_action_ci.yml)

A complete Lean 4 / Mathlib proof of a 1960 theorem of B. Rokowska and A. Schinzel on primes $p$
for which $2!, 3!, \ldots, (p-1)!$ are distinct modulo $p$. These primes come up in
[Erdős problem #478](https://www.erdosproblems.com/478). Such a prime $p > 5$ must satisfy
$p \equiv 5 \pmod 8$, $(\frac{5}{p}) = -1$ and $(\frac{-23}{p}) = 1$, and the one nonzero residue
that the factorials miss is $-(\frac{p-1}{2})!$. No such prime is known. The main question of
problem #478 is open. This repository does not settle it.

## The theorem

Let $p > 5$ be a prime such that $2!, 3!, \ldots, (p-1)!$ are pairwise distinct modulo $p$. Then

1. $p \equiv 5 \pmod 8$,
2. $5$ is not a square modulo $p$,
3. $-23$ is a square modulo $p$,
4. the $p - 2$ factorials take every nonzero residue except one, and the missing residue is
   $-(\frac{p-1}{2})!$.

Edge cases:

- The list starts at $2!$ because with $1!$ the hypothesis would always fail. Wilson's theorem
  gives $(p-1)! \equiv -1$, hence $(p-2)! \equiv 1 = 1!$.
- $p = 5$ is excluded. There $2!, 3!, 4! \equiv 2, 1, 4$ are distinct, $5 \equiv 5 \pmod 8$ and the
  missing residue is $3 \equiv -2!$, but $5 \equiv 0$ is a square and $-23 \equiv 2$ is not.
  So conclusions 2 and 3 fail at $p = 5$, which is the only known prime with distinct factorials.
- $p = 7$ does not satisfy the hypothesis, since $3! = 6$ and $6! = 720 \equiv 6 \pmod 7$.
- No prime $p > 5$ satisfying the hypothesis is known. Trudgian found none below $10^9$, and
  Andrejić and Tatarevic none below $10^{11}$. It is conjectured that none exists, so the theorem
  constrains a set that is conjecturally empty. A 2026 preprint claims a proof that none exists
  ([arXiv:2604.26429](https://arxiv.org/abs/2604.26429)). I know of no independent check of it. If
  it is right, the theorem holds vacuously.

```lean
def statement : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p →
    Set.InjOn (fun k : ℕ => (k.factorial : ZMod p)) (Set.Icc 2 (p - 1)) →
      p % 8 = 5 ∧ ¬ IsSquare (5 : ZMod p) ∧ IsSquare (-23 : ZMod p) ∧
      ∀ x : ZMod p, x ≠ 0 →
        ((∀ k ∈ Finset.Icc 2 (p - 1), (k.factorial : ZMod p) ≠ x) ↔
          x = -(((p - 1) / 2).factorial : ZMod p))

theorem Erdos478RS.rokowska_schinzel : Erdos478RS.statement
```

The hypothesis says that $k \mapsto k! \bmod p$ is injective on $\{2, \ldots, p-1\}$. Since $p > 5$,
`¬ IsSquare (5 : ZMod p)` is the Legendre symbol condition $(\frac{5}{p}) = -1$. Since
$p \equiv 5 \pmod 8$ rules out $p = 23$, `IsSquare (-23 : ZMod p)` is $(\frac{-23}{p}) = 1$. The
last clause says that a nonzero residue is missed by all of $2!, \ldots, (p-1)!$ exactly when it
equals $-(\frac{p-1}{2})!$. The division `(p - 1) / 2` is exact because $p$ is odd. The statement
uses Mathlib only.

## Background

Let $A_p = \{k! \bmod p : 1 \le k < p\}$. Erdős problem #478 asks whether
$|A_p| \sim (1 - 1/e)p$. That question is open. The problem page lists
$(\sqrt 2 - o(1))\sqrt p$ as the best known lower bound. Wilson's theorem gives
$|A_p| \le p - 2$, with equality exactly when $2!, \ldots, (p-1)!$ are distinct. Primes with
this property are sometimes called socialist primes. Whether any exist beyond $p = 5$ is also
open.

Rokowska and Schinzel took up Erdős's question about these primes in a two-page note. Its
theorem is conclusions 1 and 4. Conclusions 2 and 3 are a remark after the proof, where they also
check that no prime $5 < p < 1000$ qualifies.

## The proof

Write $m = (p-1)/2$.

1. Reflection. Wilson's theorem gives $k!\,(p-1-k)! \equiv (-1)^{k+1}$ for $0 \le k \le p - 1$. At
   $k = m$ this is $(m!)^2 \equiv (-1)^{m+1}$.
2. Collisions. If $a < b \le p - 1$ with $b \ge 2$ and $a! \equiv b!$, the hypothesis and
   $(p-2)! \equiv 1$ force $a \le 1$ and $b = p - 2$.
3. $m$ is even. If $m$ were odd, then $(m!)^2 \equiv 1$, so $m!$ would equal $(p-2)! \equiv 1$ or
   $(p-1)! \equiv -1$, a collision.
4. The missing residue. The $p - 2$ factorials are distinct and nonzero, so they miss exactly one
   nonzero residue $r$. The product of all nonzero residues is $-1$, so $r$ times the product of
   all the factorials is $-1$. Pairing $k$ with $p - 1 - k$ evaluates that product as
   $m!\,(-1)^{m/2}$. Since $(m!)^2 \equiv -1$, the case $m/2$ even gives $r \equiv m!$, which is
   not missing. So $m/2$ is odd, $p = 2m + 1 \equiv 5 \pmod 8$ and $r \equiv -m!$.
5. $5$ is not a square. If $s^2 \equiv 5$, then $x = (s-1)/2$ satisfies $x(x+1) \equiv 1$, and the
   least representative $j + 1$ of $x$ gives $(j+2)! \equiv j!$. Step 2 would then give
   $p = j + 4 \le 5$.
6. $-23$ is a square. A root of $x(x+1)(x+2) \equiv 1$ gives $(j+3)! \equiv j!$ in the same way.
   So the cubic $y^3 - y - 1$, which is $x(x+1)(x+2) - 1$ at $y = x + 1$, has no root modulo $p$.
   Take a root $a$ in the algebraic closure of $\mathbb F_p$. The Frobenius map $t \mapsto t^p$
   permutes the roots $a$, $a^p$, $a^{p^2}$ cyclically, so the product of their differences is
   fixed by it and lies in $\mathbb F_p$. Its square is the discriminant of $y^3 - y - 1$, which
   is $-23$. This is the case of the Voronoi–Skolem theorem that the 1960 note cites.

The proof is `Erdos478RS.rokowska_schinzel` in `Erdos478RS/Proof.lean` (295 lines). Step 6 is
`Erdos478RS.isSquare_neg23_of_no_root` in `Erdos478RS/Cubic.lean` (101 lines). The statement is
in `Erdos478RS/Statement.lean`.

The only axioms used are the standard three:

```
'check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean and depends on
formal-conjectures, which brings in Mathlib at the commit it pins. The proof imports Mathlib only.

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

CI runs the same steps and fails unless the list of axioms is exactly the three above.

## How it was made

This proof was produced by Claude agents (Anthropic) in a workflow I set up. I chose the target
and approved the Lean statement before any proving began. The statement was written from
secondary sources (Guy's *Unsolved Problems in Number Theory* and Trudgian's paper) and was later
compared with the 1960 note, which it matches. An agent given only the statement wrote the proof
in about 15 minutes, and Lean's kernel checked it. The workflow has four fixed rules:

- An approved statement is locked and never edited during proving.
- A proof counts only when Lean's kernel accepts it.
- The final theorem may use only the three standard axioms.
- Public proof repositories are searched for earlier formalizations before anything is published.

The mathematics is Rokowska's and Schinzel's. This repository contributes the formal proof. A
search in December 2026 (GitHub code, repository and commit search, formal-conjectures, Left to
Solve, the Palomar registry, the erdosproblems.com forum, arXiv) found no earlier Lean
formalization of the theorem. One of its four conclusions, that $5$ is not a square, follows from
an earlier Lean result listed below. Corrections are welcome.

## Related formalizations

- [`Erdos478FactorialCollisions.lean`](https://github.com/vincentkoc/solved-conjectures/blob/e7ad3b75c49035de9080878d293723e4cb8c8c18/research/erdos/478/Erdos478FactorialCollisions.lean)
  in vincentkoc/solved-conjectures (November 2026) proves $|A_p| \le p - 4$ for every prime
  $p > 5$ such that $5$ is a square modulo $p$. That implies conclusion 2. The same directory has
  the reflection identity of step 1, in
  [`Erdos478ReflectedParityValues.lean`](https://github.com/vincentkoc/solved-conjectures/blob/e7ad3b75c49035de9080878d293723e4cb8c8c18/research/erdos/478/Erdos478ReflectedParityValues.lean),
  and a theorem that primes with distinct factorials have relative density zero (not built here).
  The directory was later removed from the main branch and remains in the repository's history.
- [`MathlibExt/NumberTheory/SocialistPrime.lean`](https://github.com/facebookresearch/atlas-lean/blob/b71c2dc14f21fe62afc70d4f96a0ad96b900229a/MathlibExt/NumberTheory/SocialistPrime.lean)
  in facebookresearch/atlas-lean defines these primes as `Nat.IsSocialistPrime`. It proves no
  theorem about them.
- formal-conjectures states the main question as `Erdos478.erdos_478` in
  [`FormalConjectures/ErdosProblems/478.lean`](https://github.com/google-deepmind/formal-conjectures/blob/54914c8e4fcb429392af49d784274db329ae9feb/FormalConjectures/ErdosProblems/478.lean)
  and cites the 1960 note without stating it. The page
  [`Erdos478.erdos_478`](https://lefttosolve.com/p/Erdos478.erdos_478) on Left to Solve tracks Lean
  work on that question.

## References

- B. Rokowska and A. Schinzel, *Sur un problème de M. Erdös*, Elem. Math. 15 (1960), 84–85.
  [e-periodica](https://www.e-periodica.ch/view/edm-001/1960/15/144)
- T. Trudgian, *There are no socialist primes less than $10^9$*, Integers 14 (2014), A63.
  [arXiv:1310.6403](https://arxiv.org/abs/1310.6403)
- V. Andrejić and M. Tatarevic, *On distinct residues of factorials* (2016).
  [arXiv:1603.04086](https://arxiv.org/abs/1603.04086)
- A. Grebennikov, A. Sagdeev, A. Semchankau and A. Vasilevskii, *On the sequence $n! \bmod p$*,
  Rev. Mat. Iberoam. (2024), 637–648.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer (2004), problems A2 and F11.
- [Erdős problem #478](https://www.erdosproblems.com/478)

## License

Apache License 2.0.
