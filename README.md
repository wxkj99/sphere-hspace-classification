# Which spheres admit an H-space structure?

**Jiatong Yang** · Version 2

A pointed sphere $S^n$ admits an H-space structure if and only if $n$ is $0$, $1$, $3$ or $7$. The [main theorem](src/MereHSpaceClassificationComplete.agda) in Cubical Agda is

```agda
sphere-HSpace-mere-classification : (n : ℕ)
  → HSpaceExists n ≃ AllowedDimension n
```

The [two propositions](src/HSpaceMereClassification.agda) are defined by

```agda
HSpaceExists n = ∥ HSpace (S₊∙ n) ∥₁
AllowedDimension n = (n ≡ 0) ⊎ ((n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7)))
```

The theorem uses propositional truncation to express existence. Each of the four [witnesses](src/Sphere/Lattice/Witnesses.agda) provides a multiplication, left and right unit laws, and a proof that the unit paths agree at the basepoint.

## Type-check

Install Agda **2.8.0.2** with its standard built-in primitives, then run

```sh
./check.sh
```

The script checks the main theorem and all its imports in one Agda process with `--safe --cubical --guardedness`. It uses one RTS capability and a 2,700 MiB heap limit. All dependencies are local. Set `AGDA` to the compiler path if needed.

## Proof outline

For $n>0$, put $d=n+1$. The multiplication defines a [Hopf bundle](src/HSpaceHopfFibration.agda). The cofiber of its projection has a mod-two [Thom class](src/HSpace/ThomSquare.agda) $t$ of degree $d$ with $t^2\ne0$. Its cohomology vanishes strictly between degrees $d$ and $2d$. The [Adem relations](src/Hopf/Adem.agda) then force $d$ to be a power of two.

Suppose $d$ is a power of two with $d\ge16$. Let $x$ be the degree-one generator of $H^*(\mathbb{RP}^{\infty};\mathbb F_2)$. A [table of 31 triples](src/Hopf/Triple/Tables.agda) yields a [cohomology operation](src/Hopf/Triple/Assemble.agda) from degree $d+1$ to degree $2d+1$ that vanishes on $\sigma t$ and is nonzero on $\sigma(x^d)$. A [diagonal argument](src/Hopf/Pair/Obstruction.agda) rules out this combination. This completes the [necessity proof](src/HSpaceNecessity.agda).

Conversely, signed multiplication tables in dimensions $1,2,4,8$ give the four H-space structures. A [bound on the variation of each coordinate](src/Sphere/Lattice/Margin.agda) keeps the [interpolated product](src/Sphere/Lattice/Product.agda) on the boundary of a cube.

## Sources

The main theorem and its imports account for all 82 Agda modules in `src/`, totaling 6,640 lines including comments and blank lines.

`vendor/cubical/` contains the required subset of Cubical Agda at revision `da7e236f95a91138f5b284081309c3197ade4794`. See the [upstream license and exceptions](vendor/cubical/LICENSE). [`LW.Steenrod.Grading`](src/LW/Steenrod/Grading.agda) credits its source in the `silly_steen` branch of `aljungstrom/cubical`.
