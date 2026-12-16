module

public import BitGenusBranchTrace
public import BitGenusLatticeTraces

@[expose] public section

/-! Half-lattice coordinates identify Frobenius on geometric two-torsion
with reduction of the actual integral matrix modulo two. -/
noncomputable section
namespace BitGenusBranchTrace
open BitGenusPeriodic LPPActualPicard LPPNativeDeligne
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8400

variable {p : ℕ} {a b : ℤ} (R : Regular p a b) (I : Pairs p a b)

def bits (x : I.1.ideal) : V := fun i => ((latticeBasis R I).equivFun x i : k)

theorem bits_sub (x y : I.1.ideal) :
    bits R I (x-y) = bits R I x - bits R I y := by
  funext i
  simp [bits]

theorem bits_onto (v : V) : ∃ x, bits R I x = v := by
  refine ⟨(latticeBasis R I).equivFun.symm (fun i => (v i).val),?_⟩
  funext i
  rw [bits,LinearEquiv.apply_symm_apply]
  simp

theorem bits_eq (x y : I.1.ideal) :
    bits R I x = bits R I y ↔ halves I x = halves I y := by
  rw [halves_eq,← sub_eq_zero,← bits_sub]
  let B := (latticeBasis R I).equivFun
  constructor
  · intro h
    have d (i : Fin 4) : (2:ℤ) ∣ B (x-y) i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun h i)
    choose c hc using d
    refine ⟨B.symm c, B.injective ?_⟩
    rw [twice_apply,map_add,B.apply_symm_apply]
    funext i
    rw [Pi.add_apply,hc,two_mul]
  · rintro ⟨z,hz⟩
    rw [← hz,twice_apply]
    funext i
    change (↑(B (z+z) i) : k) = 0
    rw [map_add,Pi.add_apply,← two_mul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_mul_right _ _)

def T : Module.End k V := Matrix.toLin' ((integerMatrix R I).map (Int.castRingHom k))

theorem T_bits (x : I.1.ideal) : T R I (bits R I x) = bits R I (integral I x) := by
  funext i
  rw [T,Matrix.toLin'_apply]
  have h := (Int.castRingHom k).map_mulVec (integerMatrix R I) ((latticeBasis R I).repr x) i
  rw [integerMatrix,LinearMap.toMatrix_mulVec_repr] at h
  exact h.symm

theorem trace_T : LinearMap.trace k V (T R I) = (a : k) := by
  refine Eq.trans ?_ (congrArg (fun z : ℤ => (z : k)) (BitGenusLatticeTraces.first R I))
  unfold T
  change LinearMap.trace k V (Matrix.toLin (Pi.basisFun k (Fin 4)) (Pi.basisFun k (Fin 4)) ((integerMatrix R I).map (Int.castRingHom k))) = _
  rw [Matrix.trace_toLin_eq]
  simp [Matrix.trace]

abbrev E := Two (A I)
def representative (z : E I) : I.1.ideal :=
  (halves_onto I z.val.val (congrArg Subtype.val z.property)).choose

theorem represents (z : E I) : halves I (representative I z) = z.val.val :=
  (halves_onto I z.val.val (congrArg Subtype.val z.property)).choose_spec

def coord (z : E I) : V := bits R I (representative I z)

theorem coord_onto (odd : Odd p) (v : V) : ∃ z, coord R I z = v := by
  obtain ⟨x,rfl⟩ := bits_onto R I v
  let z : Two (ambient I) := ⟨halves I x,halves_two I x⟩
  let t : E I := ⟨⟨z.val,two_periodic I R odd z⟩,Subtype.ext z.property⟩
  exact ⟨t,(bits_eq R I _ _).mpr (represents I t)⟩

theorem coord_sub (u v w : E I) (e : u.val - v.val = w.val) :
    coord R I u - coord R I v = coord R I w := by
  rw [coord,coord,coord,← bits_sub,bits_eq,represents]
  change halfMap I _ = _
  rw [map_sub]
  change halves I _ - halves I _ = _
  rw [represents,represents]
  exact congrArg Subtype.val e

theorem coord_F (u v : E I) (e : F I u.val = v.val) :
    T R I (coord R I u) = coord R I v := by
  rw [coord,coord,T_bits,bits_eq,← half_action,represents,represents]
  exact congrArg Subtype.val e

end BitGenusBranchTrace
set_option linter.hashCommand false in
#print axioms BitGenusBranchTrace.coord_F
set_option linter.hashCommand false in
#print axioms BitGenusBranchTrace.trace_T
