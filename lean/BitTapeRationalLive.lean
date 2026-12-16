module

public import BitTapeRationalWidth

@[expose] public section

/-! A deterministic rational continuation from the selected archive
stream, with no dependence of its deadline on the selected sample. -/
namespace BitTape.Rational.Build
open BitTape.Reduce (L)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID Family Archive)
open Pick.Content (Code item together seq many nat coords factors atoms line bundle summary coordinates)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
variable {N w k B j m p : ℕ}

namespace Live
open BitYBackend (Call Rate flat_bound)
open LateAuxiliarySchedule (base)
open BitPublicBackendClock (rationalRun)
open Pick.Content (body)
open Pick (bodies)
open Filter
noncomputable section

def price (x : Call k N) :=
  Engine.price N.size (width x) N.size (x.rows*(width x+1)) x.rows (limit x)

theorem price_rate (late : 15≤k) : Rate (base k) (fun N (x : Call k N)=>price x) :=
  Engine.rate (width_rate late) ((Call.rows_rate late).right ((width_rate late).add (Rate.c 1)))
    (Call.rows_rate late) (limit_rate late)

variable (x : Call k N) (ids : List x.archive.Row)

def words := bodies (body x.archive) ids
def outcome (clock : ℕ) :=
  (rationalRun clock x.F.keyResidue (BitPublicBackendReserve.entries x.archive ids)).1

theorem words_length (good : Ready x) (le : ids.length≤x.rows) :
    (words x ids).length≤x.rows*(width x+1) := by
  have b := Nat.mul_le_mul_right (width x+1) le
  refine le_trans (flat_bound _ _ _ ?_) b
  intro i _
  simp only [ScaleRun.maskRow,List.length_append,bits,List.length_map,List.length_singleton]
  exact Nat.add_le_add_right (good.1 i) _

theorem exec (big : 1<N) (good : Ready x) (le : ids.length≤x.rows) (clock : ℕ) :
    Engine.program.Exec (Engine.setup x.F (width x) (words x ids) [] [])
      (Engine.output x.F (width x) (words x ids) (outcome x ids clock)) (price x) := by
  obtain ⟨signed,fit⟩ := good.2 ids le
  exact (Engine.exec x.F x.archive ids big (pos x) (room x) (fun i _=>good.1 i) fit clock).mono
    (Engine.mono (words_length x ids good le) le signed)

theorem physical (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ x : Call k N,∀ clock : ℕ,
    Engine.program.Paid (Engine.setup x.F (width x) (words x x.ids) [] [])
      (Engine.output x.F (width x) (words x x.ids) (outcome x x.ids clock)) (2*price x) := by
  filter_upwards [eventual late,eventually_gt_atTop 1] with N h big
  intro z clock
  exact (exec z z.ids big (h z) z.picked clock).paid

end
end Live
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Live.physical
#print axioms BitTape.Rational.Build.Live.price_rate
