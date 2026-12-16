module

public import BitXCodeZModCRT
public import KalaiPhysicalFilter

@[expose] public section

/-! Reassemble an actual pair of modular roots. Only the two residues
and moduli are used. Both the discriminant and the coprimality evidence
are ignored by the arithmetic. -/
namespace BitXCode
open KalaiRootCRT
set_option autoImplicit false
set_option maxRecDepth 18000

abbrev RModularRoot (D : ℤ) (m : ℕ) : Rel (ModularRoot D m) :=
  RS (RZ m) (fun w => w^2=(D : ZMod m))

def kalaiJoinCode : T :=
  .lam (.lam (.lam (.lam (.lam (.lam (crtInvBody (index 4) (index 3) (index 1) .arg))))))

theorem kalai_joinLocal (ρ : T) :
    Realizes (Arrow RI (fun D=>Arrow RN (fun m=>Arrow RN (fun n=>
      Arrow (Erased (m.Coprime n)) (fun _=>Arrow (RModularRoot D m) (fun _=>
        Arrow (RModularRoot D n) (fun _=>RModularRoot D (m*n))))))))
      (@KalaiPhysicalFilter.joinLocal) kalaiJoinCode ρ := by
  apply Realizes.lam
  intro D d _
  apply Realizes.lam
  rintro m u rfl
  apply Realizes.lam
  rintro n v rfl
  apply Realizes.lam
  intro h z _
  apply Realizes.lam
  rintro x a rfl
  apply Realizes.lam
  rintro y b rfl
  exact ⟨_,crtInv_body h (x:=x.val) (y:=y.val)
    (lookup_frame 4 _ rfl) (lookup_frame 3 _ rfl) (lookup_frame 1 _ rfl) .arg,rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.kalai_joinLocal
