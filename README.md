# Cloitre's conjectures for an explicit prime-like sequence, in Lean 4

For real `l > 0` and `κ ≥ 1` let `a n = 2 * ⌊(n + l * sin n) * log n / κ⌋ + 1`.
B. Cloitre studied this family (with `κ = 2`) in
[On a k-tuple conjecture for some explicit integer sequences](https://oeis.org/A218851/a218851.pdf) (2012).
[OEIS A218851](https://oeis.org/A218851) is the case `κ = 1`, `l = c₀ = 1/(2 sin(1/2))`.

| Claim in the paper | Result | Theorem |
|---|---|---|
| Conjecture 1, `l < c₀`: every gap occurs finitely often | true | `Cloitre1.conjecture1_part1` |
| Conjecture 1, `l ≥ c₀`: every gap `2m`, `m ≥ 1`, occurs infinitely often | true | `Cloitre1.conjecture1` |
| Conjecture 2, `l < c₀`: every pattern occurs finitely often | true | `Cloitre1.conjecture2_part1` |
| Conjecture 2, `l ≥ c₀`: every pattern occurs infinitely often | false for every `l ≥ c₀` | `Cloitre1.conjecture2_part2_false` |
| Conjecture 3, `l = c₀`: gap counts are asymptotic to `C_m N / (log N)^2` | false | `Cloitre.conjecture3_false` |

- `CloitreConj12.lean`: Conjectures 1 and 2.
- `CloitreConj3.lean`: Conjecture 3.

There is no `sorry`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check: `lake exe cache get`, then `lake build`.

## Prior work

For the OEIS form of the sequence, Conjecture 2 was first disproved on
[Left to Solve](https://lefttosolve.com/p/oeis-a218851) by kent234535
([pull request 207195](https://github.com/lefttosolve2/open-math-agents/pull/207195)).
A shorter proof by weizj99 is now in that repository.

## Use of AI

The proofs and the Lean code were produced with the AI model Claude (Anthropic). The Lean kernel has checked them.
No mathematician has reviewed them yet.
