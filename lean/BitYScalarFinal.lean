module

public import BitYScalarAdapter
public import BitYScalarRate
public import Batteries.Tactic.OpenPrivate
import all BitPublicBackendReserve

@[expose] public section

/-! Apply the counted fold at an actual backend input and absorb its
list costs into the reconstruction budget. -/
namespace BitYScalar
open BitXCode BitYCost BitYBackend Filter
open BitPublicBackendReserve (budget scalarPrice selectPrice selectWidth columnWidth)
open BitPublicModularClock (unitTicks)
open LiteralSelectedRows (absolute)
open LateAuxiliarySchedule (base)
open private absolute_fit absolute_length column_fit from BitPublicBackendReserve

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

variable {k N : ℕ} (z : Final k N)

def ids := absolute z.call.archive z.call.ids
def width := selectWidth z.call.archive z.scalars
def allowance := foldFactor N z.start (ids z).length z.scalars.length (width z)
def total := budget 0 z.call.archive z.call.F z.scalars z.call.payload

theorem fold_payment :
    foldPrice N 0 z.start (ids z).length z.scalars.length (width z)+65≤
      allowance z*(total z+1) := by
  have u : 0<unitTicks 0 N := by unfold unitTicks; positivity
  have b : scalarPrice 0 N z.call.ids.length z.scalars.length (width z)≤total z := by
    unfold total budget BitYBackend.Call.ids width
    dsimp only
    omega
  have i : (ids z).length≤z.call.ids.length := absolute_length _ _
  have il := Nat.le_mul_of_pos_right (2*z.call.ids.length+2) u
  have lo : (ids z).length≤total z := by unfold scalarPrice at b; omega
  have rl := Nat.le_mul_of_pos_right z.scalars.length
    (show 0<32*(0+1)*(2*width z+1) by positivity)
  have hi : z.scalars.length≤total z := by unfold scalarPrice selectPrice at b; omega
  exact fold_paid lo hi

theorem final_app {n a b x y is rs ρ : T} {i j k' l m : ℕ}
    (hn : Within n ρ (num N) i) (ha : Within a ρ (num 0) j) (hb : Within b ρ (num z.start) k')
    (hx : Within x ρ is l) (hy : Within y ρ rs m)
    (hi : RL RN (ids z) is) (hr : RScalarRows N z.scalars rs) :
    Within (app5 mountedFoldCode n a b x y) ρ (foldTree 0 z.start (ids z) z.scalars)
      (i+j+k'+l+m+allowance z*(total z+1)) := by
  have pos := Nat.pos_of_ne_zero z.call.nz.out
  have wi : ∀ q∈ids z,q.size≤width z := absolute_fit _ _ _
  have wr : ∀ q∈z.scalars,q.1.size≤width z :=
    fun q h => (column_fit 0 z.scalars q h).trans (le_max_right _ _)
  have h := mounted_app pos hn ha hb hx hy hi hr wi wr XPrograms.code.BitPublicFinalClock.foldRun
  have paid := fold_payment z
  exact h.mono (by omega)

theorem final_allowance_rate {X : ℕ→Type} (late : 15≤k)
    (value : ∀ N, X N→Final k N)
    (start : Rate 0 (fun N x => (value N x).start.size)) :
    Rate 0 (fun N x => allowance (value N x)) := by
  have r := ((Final.raw_rate late).pull value).mono
    (g:=fun N x => (value N x).scalars.length) (Eventually.of_forall fun N x => (value N x).count)
  have w := ((Final.raw_rate late).pull value).size.mono (g:=fun N x => width (value N x))
    (Eventually.of_forall fun N x => scalar_width _ _ (value N x).indices)
  have l := ((Final.ids late).pull value).mono (g:=fun N x => (ids (value N x)).length)
    (Eventually.of_forall fun _ _ => absolute_length _ _)
  exact factor_rate start l.double r w

end
end BitYScalar

#print axioms BitYScalar.final_app
