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
│           └── Complementarity.lean      # Projection criterion specialized to the SOC
├── OptimlibTest/
│   └── Cone.lean                         # Boundary cases and counterexamples
├── Wanted/
│   └── Cone/
│       └── SecondOrder.lean              # Research goals stated with def_wanted and proof_wanted
└── Examples/
    └── ChenYeZhangZhou2019.lean          # Paper notation and equation (2)
```

- Keep `Optimlib/Cone/Projection.lean` independent of SOC modules.
- Derive the SOC projection criterion in `Complementarity.lean` from the general projection theorem and `SelfDuality.lean`.
- Keep `Wanted/`, `OptimlibTest/` and `Examples/` out of the library's import graph.
- Use only `import Optimlib` in paper examples and public API tests to check that `Optimlib.lean` exports the required results.
