module

public import BitYFlagLimit
public import BitYNumberPrice
public import BitYPrivateInitComposeRate

@[expose] public section

noncomputable section
namespace BitYField
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open BitYFlag (RData RTape)
open BitYFlagPhysical (enough)
open BitYBaseCalls (Coefficients)
open BitYSetup.Field (baseForm formBits)
open BitYPre (indexed)
open BitYBackend (Rate Cost)
open Filter
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {k N n m Q r B : ℕ} {ρ x y z u v t a b g : T}

noncomputable def seed (x : T) := x.right.right.right.right.left
noncomputable def build (degree q off base : T) := ((((YPrograms.code.FifthSourcePairCase.fixed.app degree).app q).app off).app
  (((T.arg.fst.lam.app base).app q).app off)).app ((((T.arg.snd.fst).lam.app base).app q).app off)

noncomputable def fixedCode := build (index 11) (index 1) (index 0)
  (T.arg.snd.snd.snd.snd.fst.lam.app (T.arg.fst.lam.app (index 8)))

theorem built (main : Coefficients N n x.left)
    (hn : Within (index 11) ρ (num n) 24)
    (q : Within (index 1) ρ (num Q) 4)
    (off : Within (index 0) ρ (num r) 2)
    (data : Within (index 8) ρ x 18) :
    ∃ v, Within fixedCode ρ v (BitYFlag.buildFee N n Q r+150) ∧
      ∀ i : Fin (n+2+1), Call v (num i.val) (integer (baseForm N n Q r i))
        (BitYBaseCalls.fee N n Q r+60) := by
  have d : Within (T.arg.fst.lam.app (index 8)) ρ x.left 23 := .app .lam data Within.arg.fst
  have z : Within (T.arg.snd.snd.snd.snd.fst.lam.app (T.arg.fst.lam.app (index 8)))
      ρ (seed x.left) 32 := .app .lam d Within.arg.snd.snd.snd.snd.fst
  have c := Within.app .lam z Within.arg.fst
  have e := Within.app .lam z Within.arg.snd.fst
  obtain ⟨γ,di⟩ := BitYBaseCalls.digits_counted main.1 c q off
  obtain ⟨η,ν,co⟩ := BitYBaseCalls.correction_counted main.2 e q off
  let v := BitYBaseCalls.built n Q r (BitYDigit.capture Q r (n+2) N γ)
    (BitYCorrection.saved (BitYBaseCalls.request N n Q r η) ν) ρ
  refine ⟨v,?_,fun i => BitYBaseCalls.fixed N n Q r γ η ν ρ i⟩
  exact (Within.app (.app (.app (.app (.app .lam hn .lam) q .lam) off .lam) di .lam) co .lam).mono
    (by unfold BitYFlag.buildFee; omega)

variable (d : InitGeometry k N)
noncomputable def prime : ℕ := let _ := d.nz; d.data.z.val.1.1
noncomputable def offset : ℕ := let _ := d.nz; d.data.z.val.1.2
noncomputable def xs : List (Option ℤ) := let _ := d.nz; d.data.z.val.2
noncomputable def tail (x : T) := x.right.right.right.right.right.right.left
noncomputable def form : FieldIncidences.Form (d.n+2) := let _ := d.nz; d.data.main.base.form (prime d) (offset d)

theorem eq_base (h : let _ := d.nz; RData k N d.n d.m d.data x)
    (main : Coefficients N d.n x.left) :
    form d = baseForm N d.n (prime d) (offset d) := by
  let _ := d.nz
  have mem := Finset.mem_product.mp (Finset.mem_sigma.mp d.data.z.property).1
  have ht : RTape d.data.z.val (tail x) := h.2.2.2.2.2.2.1
  obtain ⟨v,pay,res⟩ := BitYFlag.computed_draw main ht .nil
  obtain ⟨u,ev,repr⟩ := BitYFlag.draw_exact (hq:=mem.1) (hr:=mem.2) h.1 ht .nil
  have eq := BitYProbeCount.evaluation_unique ev pay.value
  subst u
  funext i
  obtain ⟨_,call,rfl⟩ := repr.2.2.1 i _ rfl
  exact BitYFlag.integer_unique (BitYFlag.apply_unique call (res i).value)

end BitYField
#print axioms BitYField.built
#print axioms BitYField.eq_base
