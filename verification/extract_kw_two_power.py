"""Extract Roblot's cyclic two-power Kronecker–Weber proof from a Git checkout.

Usage: python verification/extract_kw_two_power.py UPSTREAM_CHECKOUT OVERLAY
The original Mathlib module path is preserved for the project adapter.
"""
from pathlib import Path
import argparse
import subprocess

REVISION = "ed1c90c391b345b5a5e010f3e0be3c7804c4d3b2"
MODULE = Path("Mathlib/NumberTheory/NumberField/Cyclotomic/KroneckerWeber.lean")
STICKELBERGER = "public import Mathlib.NumberTheory.NumberField.Cyclotomic.Stickelberger\n"


def before_docstring(source, declaration):
    declaration_start = source.index("\n" + declaration)
    doc_start = source.rfind("\n/--", 0, declaration_start)
    if doc_start < 0:
        raise ValueError(f"Documentation marker missing for {declaration}")
    return doc_start + 1


def extract(source):
    imports_end = source.index("/-!\n# The Kronecker-Weber theorem")
    header = source[:imports_end]
    if STICKELBERGER not in header:
        raise ValueError("Unexpected upstream import block")
    header = header.replace(STICKELBERGER, "")
    context = source[source.index("@[expose] public section"): source.index("\nsection\n")]
    ramification_start = source.index("\nsection Ramification\n")
    induction_start = before_docstring(source, "theorem prop_kw_exponent_p ")
    dyadic_start = before_docstring(source, "theorem prop_kw_2_power' ")
    dyadic_end = before_docstring(source, "theorem kw_cyclic_odd_primePow_le_cyclotomic ")
    endpoint_start = before_docstring(source, "theorem kw_cyclic_two_pow_le_cyclotomic ")
    endpoint_end = before_docstring(source, "lemma kw_reduce_to_prime_power ")
    result = (
        header
        + "/-! Cyclic two-power Kronecker–Weber, extracted from Xavier Roblot's "
        + f"Mathlib PR 46376 at {REVISION}. -/\n"
        + context
        + source[ramification_start:induction_start]
        + source[dyadic_start:dyadic_end]
        + source[endpoint_start:endpoint_end]
        + "end CyclotomicFamily\n\nend Subfields\n"
    )


    start = result.index("  · rwa [← codisjoint_toDual_iff")
    stop = result.index("\n\nend", start)
    result = result[:start] + """  · rw [disjoint_iff]
    apply Subgroup.eq_bot_of_card_eq
    let H := Ideal.inertia Gal(L/ℚ) 𝔔
    let J := E.fixingSubgroup
    change Nat.card ↥(H ⊓ J) = 1
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : H ⊓ J ≤ J)).toEquiv,
      Subgroup.inf_subgroupOf_right]
    change Nat.card ((Ideal.inertia Gal(L/ℚ) 𝔔).subgroupOf E.fixingSubgroup) = 1
    rwa [subgroupOf_inertia, card_inertia_eq_ramificationIdxIn (under (𝓞 E) 𝔔)]
""".rstrip() + result[stop:]
    result = result.replace(
        "    change IsTotallyReal ↑(K ⊔ F).toSubfield\n    rw [sup_toSubfield]\n    exact isTotallyReal_sup",
        """    let M := K ⊔ F
    let K' := K.restrict (show K ≤ M from le_sup_left)
    let F' := F.restrict (show F ≤ M from le_sup_right)
    have : IsTotallyReal K' := .ofRingEquiv
      (restrictAlgEquiv (show K ≤ M from le_sup_left)).toRingEquiv
    have : IsTotallyReal F' := .ofRingEquiv
      (restrictAlgEquiv (show F ≤ M from le_sup_right)).toRingEquiv
    have htop : K' ⊔ F' = ⊤ := by
      rw [← lift_inj, lift_sup, lift_restrict, lift_restrict, lift_top]
    have hreal : IsTotallyReal ↑(K' ⊔ F') := by
      change IsTotallyReal ↑(K' ⊔ F').toSubfield
      rw [sup_toSubfield]
      exact isTotallyReal_sup
    exact (htop ▸ hreal).ofRingEquiv (topEquiv (F := ℚ) (E := ↥M)).toRingEquiv""",
    )
    result = result.replace(
        "  have : IsTotallyComplex K := isTotallyReal_or_isTotallyComplex.resolve_left hreal",
        "  have : IsTotallyComplex (Qζ 4) := Rat.isTotallyComplex _ (by norm_num : 2 < 4)",
    )
    result = result.replace(
        "    let : Algebra K F := (inclusion le_sup_left).toRingHom.toAlgebra\n"
        "    exact isTotallyComplex_of_algebra K F",
        "    let : Algebra (Qζ 4) F := (inclusion le_sup_right).toRingHom.toAlgebra\n"
        "    exact isTotallyComplex_of_algebra (Qζ 4) F",
    )
    return result


def extract_prereqs(source, determinant):
    """Drop Kummer and odd-prime CM-unit sections while keeping tame inertia."""
    source = source.replace(STICKELBERGER.replace(".Stickelberger\n", ".StickelbergerPrereqs\n"), "")
    source = source.replace("public import Mathlib.FieldTheory.KummerExtension\n", "import GenusInertiaIndex\n")
    source = source.replace(
        "    exact IsInertiaRing.ramificationIdx_eq G P C (under A P) (under C P) <| by\n"
        "      simpa [under_under] using under_ne_bot A hP",
        "    exact GenusInertiaIndex.under_eq_one (A := A) (C := C) G P (under_ne_bot A hP)",
    )
    source = source.replace("theorem NumberField.QuadraticField.discr_ne_one (K : Type*) [Field K] [CharZero K]", "theorem NumberField.QuadraticField.discr_ne_one (K : Type*) [Field K] [NumberField K]")
    kummer = source.index("\nsection\nopen IntermediateField Polynomial\n")
    inertia = source.index("\nsection\n\nnamespace Ideal\nopen scoped Pointwise", kummer)
    cyclotomic_tail = source.index("\nsection\n\n/-- A cyclotomic extension has a primitive root of unity.")
    source = source[:kummer] + source[inertia:cyclotomic_tail]
    dec_start = source.rindex("open IntermediateField in", 0,
                             before_docstring(source, "lemma IsAbelianGalois.exists_isCyclic_primePow_iSup_eq_top"))
    dec_end = source.rindex("open IntermediateField Module in", 0,
                           before_docstring(source, "theorem IntermediateField.finrank_dvd_finrank_of_isGalois_of_sup_eq_top"))
    source = source[:dec_start] + source[dec_end:]
    det_start = before_docstring(determinant, "theorem eq_det_smul_id_of_finrank_eq_one")
    det_end = determinant.index("/-- Conjugating a linear map by a linear equiv", det_start)
    rankone = (
        "namespace LinearMap\n"
        "variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]\n\n"
        + determinant[det_start:det_end]
        + "end LinearMap\n\n"
    )
    insert_at = source.index("@[expose] public section\n") + len("@[expose] public section\n")
    source = source[:insert_at] + "\n" + rankone + source[insert_at:]
    start = source.index("open NumberField IntermediateField in\n/-- Let `K` and `F` be subfields")
    end = source.index("open NumberField IntermediateField in\n/-- Let `K` and `F` be subfields", start + 1)
    proof = (Path(__file__).parent / "templates/kw_unramified_compositum.lean.in").read_text(encoding="utf-8-sig")
    rest = source[end:]
    rest = rest.replace("[NumberField L] (K F :", "[NumberField L] [IsGalois ℚ L] (K F :")
    rest = rest.replace("[NumberField K] [NumberField F] (hKram",
                        "[NumberField K] [NumberField F] [IsAbelianGalois ℚ K] [IsAbelianGalois ℚ F]\n    (hKram")
    rest = rest.replace("    UnramifiedOutside ↑(K ⊔ F) p := by\n",
                        "    UnramifiedOutside ↑(K ⊔ F) p := by\n"
                        "  haveI : IsAbelianGalois ℚ ↥(K ⊔ F) := IsAbelianGalois.sup K F\n")
    return source[:start] + proof.rstrip() + "\n\n" + rest


def extract_algebra_prereqs(source):
    """Keep group and inertia lemmas, with imports independent of Stickelberger."""
    old = STICKELBERGER.replace(".Stickelberger\n", ".StickelbergerPrereqs\n")
    new = (
        "public import Mathlib.FieldTheory.Finite.Basic\n"
        "public import Mathlib.GroupTheory.Nilpotent\n"
        "public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal\n"
        "public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory\n"
    )
    source = source.replace(old, new)
    map_start = source.index("/-- The isomorphism between the semirings of ideals")
    map_end = source.index("/-- The ideal underlying", map_start)
    source = source[:map_start] + source[map_end:]
    mult_comment = source.index("/-- The pointwise action of")
    mult_start = source.rindex("open Pointwise in\n", 0, mult_comment)
    mult_end = source.index("open Pointwise in\n/-- The image of an ideal", mult_comment)
    source = source[:mult_start] + source[mult_end:]
    odd_tail = source.index("\nsection\n\n/-- The numerator of a nonzero fractional ideal")
    return source[:odd_tail]



def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("upstream", type=Path)
    parser.add_argument("overlay", type=Path)
    args = parser.parse_args()
    determinant_file = args.upstream / "Mathlib/LinearAlgebra/Determinant.lean"
    if subprocess.check_output(["git", "hash-object", str(determinant_file)], encoding="utf-8").strip() != "fefcd36b9c15387595ccf545aaa8ecd79f9fa5f1":
        raise ValueError("Determinant source blob differs from the pinned revision")
    determinant = determinant_file.read_text(encoding="utf-8")
    sources = (
        ("KroneckerWeber", "c0ad5420af8a0244d65eba680fd8659247ab9efa", extract),
        ("KroneckerWeberPrereqs", "ac4642772682aeea3e0e3f6abd9895848437f8f9",
         lambda source: extract_prereqs(source, determinant)),
        ("KroneckerWeberAlgebraPrereqs", "fc6fea7b21565e347225586eb6d933c6bfe847ca", extract_algebra_prereqs),
    )
    for name, expected_blob, transform in sources:
        relative = MODULE.with_name(f"{name}.lean")
        original = args.upstream / relative
        actual_blob = subprocess.check_output(
            ["git", "hash-object", str(original)], encoding="utf-8"
        ).strip()
        if actual_blob != expected_blob:
            raise ValueError(f"Source blob {actual_blob} differs from {REVISION}:{relative}")
        output = args.overlay / "OneNormKW" / relative.relative_to("Mathlib")
        output.parent.mkdir(parents=True, exist_ok=True)
        out = transform(original.read_text(encoding="utf-8"))
        for local in ("Cyclotomic.KroneckerWeber", "QuadraticField.Basic"):
            name = "NumberTheory.NumberField." + local
            out = out.replace("import Mathlib." + name, "import OneNormKW." + name)
        output.write_text(out, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
