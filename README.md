# Commuting nonexpansive maps in L¹ without common approximate fixed points

Lean 4 formalization of the three theorems and three corollaries in the paper dated December 26, 2026.

**Paper contributor** Sławomir Borzdyński

The proofs contain no `sorry` and use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Statements

All main results are in [`BaillonL1/Main.lean`](BaillonL1/Main.lean), with the numbering of the paper.
[`Challenge.lean`](Challenge.lean) contains the statements of Theorems 1.1, 1.2, 1.3 and Corollary 1.4 with `sorry` in place of the proofs. It can be read on its own.

| Paper | Lean | Content |
|---|---|---|
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_for` | Two commuting isometric embeddings of the weakly compact set `0 ≤ f ≤ 1` in `L¹[0,1]` whose values are always at distance 1 (a question of Baillon). |
| Theorem 1.2 | `theorem_1_2` | Two commuting maps on a closed convex set in `L¹[0,1]` which strictly decrease all positive distances and have no common approximate fixed points (a question of Kirk). |
| Theorem 1.3 | `theorem_1_3`, `theorem_1_3_optimal` | `k` commuting isometric embeddings with largest displacement at least `1 - 1/k`, and the optimality of this constant. |
| Corollary 1.4 | `corollary_1_4` | For strict tolerances at most one, the universal criterion is that their sum exceeds `k - 1`. |
| Corollary 4.1 | `corollary_4_1` | Fixed point sets in ultrapowers which are not nonexpansive retracts (a question of Wiśnicki). |
| Corollary 4.2 | `corollary_4_2` | Any Lipschitz retraction onto either fixed point set has Lipschitz constant at least three. Existence is left open. |

The six declarations listed in `comparator.json` use only mathlib definitions in their statements.
Theorem 1.1 is stated both existentially and with the formulas for every measure-preserving parametrization, including equality at the constant function one half.
Corollaries 4.1 and 4.2 use the ultrapower, induced map and retraction definitions in `BaillonL1/Ultrapower.lean`. They are proved in the project outside `Challenge.lean`.
Theorem 1.3 uses compact families of test functions. Its transport proof in Section 5 and Remark 2.1 are outside the formalization.

## Scope of the bounds

For each positive integer `k`, Theorem 1.3 constructs commuting isometric embeddings of a nonempty closed convex set of diameter one in a real Banach space. For all points `x, y` in that set, the sum of the distances from the `Tᵢ x` to `y` is at least `k − 1`. Thus the infimum of the largest displacement is at least `1 − 1/k`. This construction for arbitrary `k` does not assert that the space is L¹.

For any nonempty convex set of diameter at most one in a real normed space, the reverse bound on the infimum follows from approximate fixed points of the average. Neither commutativity nor completeness is needed for this implication. A weighted average gives simultaneous strict displacement bounds `‖Tᵢ x − x‖ < rᵢ` for any nonexpansive self-maps whenever each `rᵢ ≤ 1` and their sum exceeds `k − 1`. These assumptions imply positivity. One family from Theorem 1.3 rules out every smaller sum and equality. The paper states these results for `k ≥ 2`.

## Files

Files in `BaillonL1`:

| File | Content |
|---|---|
| `OrderInterval.lean` | The map `S` and the identity `S (1 - S f) = 1 - S (S f)` |
| `OrderMap.lean` | Integrals, monotonicity and the dual map |
| `Levels.lean` | The two maps of Theorem 1.2 on an `ℓ¹`-sum of copies of `L¹[0,1]` |
| `Embedding.lean` | An isometric embedding of this `ℓ¹`-sum into `L¹[0,1]` |
| `Statements.lean` | Theorems 1.1 and 1.2 |
| `WeakCompact.lean` | Weak compactness of the order interval |
| `ApproxFixedPoints.lean` | Approximate fixed points of a nonexpansive map |
| `Ultrapower.lean` | Ultrapowers and the two retraction bounds |
| `Expressions.lean` | Formal expressions and their distance |
| `SumBound.lean` | The estimate `∑ᵢ d(Tᵢx, y) ≥ k - 1` |
| `MoreMaps.lean` | Theorem 1.3 and weighted bounds for Corollary 1.4 |
| `Main.lean` | The main results |

`Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml` follow the format of the [Palomar registry](https://palomar-registry.org/how-to-submit).

## How to check

```
lake exe cache get
lake build
lake env leanchecker -v BaillonL1 Solution
```

To see the axioms used by the main results, save the following lines as `Axioms.lean` outside this directory and run `lake env lean path/to/Axioms.lean` here.

```lean
import Solution
#print axioms BaillonL1.theorem_1_1
#print axioms BaillonL1.theorem_1_1_for
#print axioms BaillonL1.theorem_1_2
#print axioms BaillonL1.theorem_1_3
#print axioms BaillonL1.theorem_1_3_optimal
#print axioms BaillonL1.corollary_1_4
#print axioms BaillonL1.corollary_4_1
#print axioms BaillonL1.corollary_4_2
```

The project uses Lean 4.36.0 and mathlib v4.36.0.

## Credits

P. Graham gave a negative answer to the question of Baillon, together with a
[formalization](https://github.com/6/clank-lab/tree/commuting-isometries-v1/results/commuting-isometries).
The organization of `Expressions.lean`, a decreasing sequence of compact sets of test functions, is taken from there.

The paper and proofs were generated entirely by AI under the contributor's supervision.
Anthropic Claude produced the original Lean development. OpenAI Codex reviewed it, generalized the parametrization, added Corollaries 1.4 and 4.2 and ran the local checks.
The project metadata credits Sławomir Borzdyński for the Lean project. The paper lists him as contributor.
Local kernel replay uses Lean itself. No registry verification or independent human review is claimed.

## License

Apache License 2.0, see [LICENSE](LICENSE).
