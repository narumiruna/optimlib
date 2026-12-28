# optimlib guidelines

## Repository structure

Target layout for second-order cone (SOC) work:

```text
optimlib/
├── Optimlib.lean                         # Public entry point
├── Optimlib/                             # Reusable results by mathematical concept
│   └── Cone/
│       ├── Projection.lean               # Projection and dual complementarity for closed convex cones
│       └── SecondOrder/
│           ├── Basic.lean                # SOC definition, membership, closedness and convexity
│           ├── SelfDuality.lean          # SOC self-duality
│           ├── Complementarity.lean      # Projection criterion specialized to the SOC
│           ├── JordanProduct.lean        # Jordan product and square
│           ├── Spectral.lean             # Spectral decomposition and scalar maps
│           ├── Projection.lean           # Spectral formulas for both projections
│           ├── FischerBurmeister.lean    # Jordan square root and complementarity test
│           └── ProjectionDerivative.lean # Right directional derivative of the projection
├── OptimlibTest/
│   ├── Cone.lean                         # Boundary cases and counterexamples
│   └── SecondOrder.lean                  # Spectral calculus and derivative tests
├── Wanted/
│   └── Cone/
│       └── SecondOrder.lean              # Research goals stated with def_wanted and proof_wanted
└── Examples/
    ├── ChenYeZhangZhou2019.lean          # Paper notation and equation (2)
    └── NguyenAlcantaraHaoChen2025.lean   # Equations (4) and (5)
```

- Keep `Optimlib/Cone/Projection.lean` independent of SOC modules.
- Derive the SOC projection criterion in `Complementarity.lean` from the general projection theorem and `SelfDuality.lean`.
- Keep `Wanted/`, `OptimlibTest/` and `Examples/` out of the library's import graph.
- Use only `import Optimlib` in paper examples and public API tests to check that `Optimlib.lean` exports the required results.
