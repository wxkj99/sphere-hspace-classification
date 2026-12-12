# Which spheres admit an H-space structure?

For every natural number `n`, the pointed sphere `S₊∙ n` admits an H-space structure **if and only if** `n` is 0, 1, 3, or 7. Existence here means propositional truncation. The complete Cubical Agda theorem is in [`MereHSpaceClassificationComplete`](src/MereHSpaceClassificationComplete.agda):

```agda
sphere-HSpace-mere-classification : (n : ℕ)
  → HSpaceExists n ≃ AllowedDimension n
```

Here `HSpaceExists n = ∥ HSpace (S₊∙ n) ∥₁` and `AllowedDimension n = (n ≡ 0) ⊎ ((n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7)))`.

## Type-check

Install Agda **2.8.0.2** with its standard built-in primitives, then run:

```sh
./check.sh
```

All other sources are in the repository. The script uses `--no-libraries` and repository-relative include paths: no network access, Agda registry setup, or separate Cubical checkout is needed. It checks several large dependencies in separate processes before checking the full classification. Each uses `--safe --cubical --guardedness`, one RTS capability and a 16 GiB heap cap. A first build is expensive; rerunning the same command reuses completed local interfaces. Interfaces are not part of the source distribution.

## Read the proof

- **Necessity:** [`HSpaceNecessity`](src/HSpaceNecessity.agda) turns a positive-dimensional sphere H-space into a map of absolute Hopf invariant one, then uses the [Hopf invariant obstruction](src/Hopf/Main.agda) to restrict the dimension. The dimension-zero case is immediate.
- **Existence:** [`MereLowDimensions`](src/MereLowDimensions.agda) constructs structures in dimensions 0, 1 and 3. In dimension 7, [`MereS7Witness`](src/MereS7Witness.agda) uses the [truncated associativity theorem for the Cayley–Dickson multiplication on S³](src/Sphere/AssocFinal.agda). The construction transports to the canonical basepoint inside propositional truncation; it never chooses an untruncated associator.
- **Classification:** [`MereHSpaceClassification`](src/MereHSpaceClassification.agda) combines the two implications into an equivalence of propositions. The [complete entry](src/MereHSpaceClassificationComplete.agda) supplies all witnesses and the necessity proof.

`src/` contains the project sources transitively imported by the complete entry. `vendor/cubical/` contains the required subset of Cubical Agda, revision `da7e236f95a91138f5b284081309c3197ade4794`, with its [upstream license](vendor/cubical/LICENSE).
