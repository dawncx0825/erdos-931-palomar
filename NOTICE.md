# Sources and attribution

The [problem statement](JSP773/Statement.lean) and the displayed statement
of `JSP773.erdos_931` in [Solution](JSP773/Solution.lean) reproduce the
main theorem type from [Formal Conjectures, lines 39–42](https://github.com/google-deepmind/formal-conjectures/blob/1888ddd409b7063999cf825847611f92f786f481/FormalConjectures/ErdosProblems/931.lean#L39-L42).
Copyright 2025 The Formal Conjectures Authors. The excerpt is licensed under
the [Apache License, Version 2.0](LICENSE). The namespace,
declaration names, local definitions and proof are changed here. The
variants in that file are outside the scope of this project.

Peilin Liu supplied the strategy and finite data in
[the main note](https://github.com/peilinliu66-dev/number-theory-notes/blob/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/JSP-000773.md)
and [Appendices A–D](https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931).
They are mathematical inputs to the present development. The attached
computations use the selected coefficient tables and witnesses. The
kernel checks the properties required from those values.

Xiru An ([@dawncx0825](https://github.com/dawncx0825)) is the author
and submitter of the accompanying manuscript and directed this
formalization. Claude and OpenAI Codex provided substantial assistance
with derivations, writing and debugging Lean proofs, certificate
generators, testing and exposition. The formalization uses a reduction
through the pinned [OpenAI Lean library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
and Mathlib. Those dependencies retain their own authorship and licenses.
No claim of priority or sole manual authorship is made.

## Lean 4.36 port

The port is based on Xiru An's [Lean 4.34.1 release](https://github.com/dawncx0825/jsp-000773-erdos-931-lean/tree/ca6f672c0cc866417ea855b7bd82f9da4e2d4237).
All JSP773 files have been adapted to Lean modules. Larger files have been
split and some computations now share data and reconstruct witnesses at
elaboration time. The new code is distributed under Apache-2.0. Rights in
the cited manuscripts and the underlying materials remain with their authors.

The OAI directory includes the 747 modules used from the
[OpenAI Lean library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean),
under [Apache-2.0](LICENSE). Compatibility edits also draw on
[markprizmic1-source's unofficial Lean 4.36 port](https://github.com/markprizmic1-source/openai-math-lean436/tree/0a39fb52b8a2f36603dd3e776b2a05e86658d0e1),
under the same license. The port uses these sources for specific results
and makes no claim about verification of other theorems from those projects.

### Changes from the OpenAI revision

The following files include changes from the community port.

- `OAI/NumberTheory/ABC/Decoder/PacketCartier.lean`
- `OAI/NumberTheory/ABC/Decoder/PacketConstruct.lean`
- `OAI/NumberTheory/ABC/Transport/Matrix.lean`
- `OAI/NumberTheory/ABC/Witt/Basic.lean`
- `OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Admissible.lean`
- `OAI/NumberTheory/Transcendence/AGL/Tile.lean`
- `OAI/NumberTheory/Transcendence/Arith/AlgHeight/Roots.lean`
- `OAI/NumberTheory/Transcendence/Arith/Gauge/Exact.lean`
- `OAI/NumberTheory/Transcendence/Arith/Gauge/Minkowski.lean`
- `OAI/NumberTheory/Transcendence/Arith/Geometry/Count.lean`
- `OAI/NumberTheory/Transcendence/Arith/Geometry/Lattice.lean`
- `OAI/NumberTheory/Transcendence/Arith/Local/Adic.lean`
- `OAI/NumberTheory/Transcendence/Arith/Local/Basic.lean`
- `OAI/NumberTheory/Transcendence/Arith/Local/Frob.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Residue.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Value.lean`
- `OAI/NumberTheory/Transcendence/Exponential/Probe/Primes.lean`
- `OAI/NumberTheory/Transcendence/Geo/Spectral/Basic.lean`
- `OAI/NumberTheory/Transcendence/Groups/Affine/Units.lean`
- `OAI/NumberTheory/Transcendence/Hermite.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/Basic.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/Coords.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/Factor.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/PiKronecker.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/Tensor.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/Cube/Geodesic.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Boundary.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Basic.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Tensor.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Operator.lean`
- `OAI/NumberTheory/Transcendence/Shared/Batcher.lean`
- `OAI/NumberTheory/Transcendence/Shared/Compound.lean`
- `OAI/NumberTheory/Transcendence/Shared/Matrix/BlockUnitriangular.lean`
- `OAI/NumberTheory/Transcendence/Shared/Matrix/UnitriangularGrowth.lean`
- `OAI/NumberTheory/Transcendence/Shared/PolyAction/Basic.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Rigidity.lean`
- `OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean`
- `OAI/NumberTheory/Transcendence/Tensor/Tropical/Object.lean`
- `OAI/NumberTheory/Vojta/Geometry/JetCounting/ExponentialMoment.lean`

The following files have additional local edits for Lean 4.36 or the local charge lemma.

- `OAI/NumberTheory/ABC/Curve/Hurwitz/PowerSums.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpecCycle.lean`
- `OAI/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean`
- `OAI/NumberTheory/Vojta/Unbounded/Four/CurveHeight/AdelicCharges.lean`
- `OAI/NumberTheory/Vojta/Unbounded/HigherAbc/CoordinateIndices.lean`
- `OAI/NumberTheory/Vojta/Unbounded/LinearForms/AlgebraicTransport/RowCost.lean`
- `OAI/NumberTheory/Vojta/Unbounded/LinearForms/HorizontalPacket/Frames.lean`
- `OAI/NumberTheory/Vojta/Unbounded/LinearForms/JetCount/ExceptionalPolynomial.lean`
