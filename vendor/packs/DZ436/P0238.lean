-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0225
public import DZ436.P0236
public import DZ436.P0196
public import DZ436.P0201
public import DZ436.P0233
public import DZ436.P0206
public import DZ436.P0234
public import DZ436.P0232
public import DZ436.P0221
public import DZ436.P0203
public import DZ436.P0229
public import DZ436.P0237
public import DZ436.P0230
public import DZ436.P0235
public import DZ436.P0215
public import DZ436.P0144
public import DZ436.P0189
public import DZ436.P0202
public import DZ436.P0217

@[expose] public section

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.All
section


























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/























set_option autoImplicit false

/-!
# Finite abelian local class field theory

This module gathers the public local reciprocity, local existence, and
norm-subgroup statements.  The theorem statements use Mathlib and the public
definitions layer; their proofs may import implementation modules.
-/

end

-- Begin source: ClassFieldTheory.Theorems.All
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-! Stable reader-facing statements of the main class field theory results. -/

end

-- Begin source: ClassFieldTheory.All
section


















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false

/-!
# Class field theory

This is the canonical entry point for the class field theory library.
Its import closure is the complete production-library inventory.

The library contains local class field theory and global class field theory
for number fields, including the Hilbert product formula, general
power-residue reciprocity, and Gauss quadratic reciprocity, together with the
Hasse--Arf and Kronecker--Weber theorems. Shared valuation, ramification,
cohomology, Kummer, local-field, and Lubin--Tate infrastructure lives beside
those theories rather than under a theorem-specific directory.

For a smaller production dependency closure, import
`LocalClassFieldTheory`, `GlobalClassFieldTheory`, `HasseArf`, or
`KroneckerWeber` directly.
-/

end
