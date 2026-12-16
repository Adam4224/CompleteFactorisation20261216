module

public import BitYScreenReportRun
import all BitYPrivateGateRate

@[expose] public section

/-! Uniform polynomial factors. The cap in the actual report
program is N^3, but the schedule confidence remains N.size.
All widths below include the separate input a. -/
noncomputable section
namespace BitYScreenReport
open BitXCode BitYCost BitYPre
open BitYPrivate hiding RReport
open BitYPublic (RRead)
open BitYSource (RReport read reportInput ReportFee ReportSpec reportScale reportWidth ReportPrice)
open BitYScreen (Cheap cheap_merged)
open SmallPart (Tree extract)
open BitCantorPaidTreeBound (potential)
open BitPrivateReportInput (rational combined emit)
open FifthPrintedGateWiring (Report)
open LatePrivateReports (neutral stamp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
variable {N base target a W G F : ℕ} {bits : List Bool} {ρ x y z : T} {i j k : ℕ}
open BitYArithmetic (powCost powStepCost size_pow)
open BitYFeasible (Small)
open LateInternalGatePrices (genus elliptic)
open private small_potential extract_unit_small pack_unit_small charge_le genus_coeff fast_coeff
  from BitYPrivateGateRate

structure Args where
  q : Bool
  N : ℕ
  b : ℕ
  y : ℕ
  a : ℕ

namespace Args

def width (s : Args) := s.N.size+s.b.size+s.y.size+s.a.size
def cutoff (s : Args) := if s.q then s.b else s.y
def L (s : Args) := s.N.size
def h (s : Args) := s.N^3
def gw (s : Args) := genusWidth s.cutoff s.L s.h s.a
def fw (s : Args) := feeWidth s.h s.y s.L
def gc (A e : ℕ) (s : Args) := 7*A*s.gw^e*s.L
def fc (m : ℕ) (s : Args) :=
  (potential s.h*(1001*s.fw^m))*(4*(s.h.size+s.y.size+1)^2*s.L)
def total (A e m : ℕ) (s : Args) := s.gc A e+s.fc m+overhead s.N s.a
def gfee (A e : ℕ) (s : Args) := A*s.gw^e*genusScale s.cutoff s.L
def ffee (m : ℕ) (s : Args) := 1001*s.fw^m*fastScale ⟨s.h,s.y,s.L,s.L⟩

theorem poly (A e m : ℕ) : Small width (total A e m) := by
  have c := Small.const (w:=width)
  have n : Small width L := Small.scale.mono (by intro s; unfold L width; omega)
  have n' : Small width (fun s => s.L.size) := n.mono (fun s => size_self _)
  have ca : Small width (fun s => s.h.size) :=
    (((c 3).mul n).add (c 1)).mono (fun s => size_pow s.N 3)
  have a : Small width (fun s => s.a.size) := Small.scale.mono (by intro s; unfold width; omega)
  have b : Small width (fun s => s.cutoff.size) :=
    Small.scale.mono (by intro s; unfold width cutoff; split <;> omega)
  have y : Small width (fun s => s.y.size) := Small.scale.mono (by intro s; unfold width; omega)
  have g : Small width gw := (((a.add b).add n').add ca).add (c 2)
  have f : Small width fw := ((((ca.add y).add n').add n).add ca).add (c 2)
  have pg : Small width (gc A e) := ((c (7*A)).mul (g.pow e)).mul n
  have pf : Small width (fc m) :=
    ((small_potential ca).mul ((c 1001).mul (f.pow m))).mul
      (((c 4).mul (((ca.add y).add (c 1)).pow 2)).mul n)
  have z : Small width (fun s => max 1 s.h.size) :=
    (ca.add (c 1)).mono (fun s => by omega)
  have pow : Small width (fun s => powStepCost (max 1 s.h.size)) :=
    ((c 2).mul (z.mul (((c 64).mul z).add (c 60)))).add (c 77)
  have cube : Small width (fun s => powCost s.N 3) :=
    ((c (Nat.size 3)).mul pow).add (c 18)
  have common' : Small width (fun s => common s.N) := (cube.add ((c 38).mul n)).add (c 400)
  have nodes := (((c 3).mul a).add (small_potential a)).add (c 2)
  have out := (nodes.mul (extract_unit_small a)).add (c 100)
  have first := (((c 4).mul common').add ((c 100).mul a)).add out
  have rest := first.add ((small_potential a).mul (extract_unit_small a))
  have extra : Small width (fun s => overhead s.N s.a) :=
    (rest.add ((a.add (c 1)).mul (pack_unit_small a))).add (c 2000)
  exact (pg.add pf).add extra

theorem bound (A e m : ℕ) (s : Args) (hp : 0<s.L) :
    charge s.q s.N s.a (s.gfee A e) (s.ffee m) ≤
      s.total A e m * (reportScale s.q s.b s.y+1) := by
  have g : s.gfee A e ≤ s.gc A e*genus s.cutoff :=
    (Nat.mul_le_mul_left (A*s.gw^e) (genus_scale_quote s.cutoff s.L hp)).trans_eq
      (genus_coeff _ _ _ _)
  have f : potential s.h*s.ffee m ≤ s.fc m*elliptic s.y := by
    have scale := elliptic_scale_main ⟨s.h,s.y,s.L,s.L⟩ hp
    exact (Nat.mul_le_mul_left (potential s.h) (Nat.mul_le_mul_left (1001*s.fw^m) scale)).trans_eq
      (fast_coeff (potential s.h) (s.fw^m) ((s.h.size+s.y.size+1)^2) s.L (elliptic s.y))
  have fv : (if s.q then potential (s.N^3)*s.ffee m else 0) ≤
      s.fc m*(if s.q then elliptic s.y else 0) := by
    split
    · exact f
    · omega
  have eq : reportScale s.q s.b s.y = genus s.cutoff+(if s.q then elliptic s.y else 0) := by
    unfold reportScale cutoff
    split <;> simp
  rw [eq]
  exact (Nat.add_le_add_right (Nat.add_le_add g fv) (overhead s.N s.a)).trans (charge_le _ _ _ _ _)

theorem outside_bound (A e m : ℕ) (s : Args) :
    overhead s.N s.a ≤ s.total A e m * (reportScale s.q s.b s.y+1) := by
  rw [Nat.mul_succ]
  unfold total
  omega

end Args
end BitYScreenReport
#print axioms BitYScreenReport.Args.poly
#print axioms BitYScreenReport.Args.bound
