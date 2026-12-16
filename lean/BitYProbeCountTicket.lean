module

public import BitYProbeCountForm
public import BitYProbeCountField

@[expose] public section

/-! The report input stores no certificates or bounds at run time.
The constants K and B bound one call and one signed field coefficient.
C bounds a call to either part of the packed tape. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible BitYPre
open NativeProbeLiteralProposal (Tape wordSize Guard)
open NativeProbeLiteralField (cycles)
open NativeProbePrimeAddress (value)
open NativeSampledPolynomial (ofForm)
open NativeProbeBinaryScalar (width)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

structure Ticket where
  N : ℕ
  n : ℕ
  prec : ℕ
  A : ℕ
  correct : Correct
  F : FieldIncidences.Form (n+2)
  f : T
  K : ℕ
  B : ℕ
  cost : ∀ i, Call f (num i.val) (integer (F i)) K
  bound : ∀ i, (F i).natAbs.size ≤ B
  guard : Guard (ofForm F) (2^(prec^8)) (n+2)
  tape : Tape (2^(prec^8)) (n+2) (cycles N)
  u : T
  C : ℕ
  calls : TapeCalls tape u C

namespace Ticket
variable (s : Ticket)
def input := T.pair (num s.N) (.pair (num s.n) (.pair (num s.prec)
  (.pair (num s.A) (.pair s.f s.u))))
def scale := s.N.size+s.n+s.prec+s.A+s.K+s.B+s.C
def d := s.n+2
def X := 2^(s.prec^8)
def b := cycles s.N
def p := value s.tape.1
def bits := wordSize s.X s.d
def idx := s.u.right.left
def root := s.u.right.right

theorem widthN : Small scale (fun s => s.N.size) := Small.scale.mono (by intro s; unfold scale; omega)
theorem sn : Small scale n := Small.scale.mono (by intro s; unfold scale; omega)
theorem sa : Small scale A := Small.scale.mono (by intro s; unfold scale; omega)
theorem sk : Small scale K := Small.scale.mono (by intro s; unfold scale; omega)
theorem sbits : Small scale B := Small.scale.mono (by intro s; unfold scale; omega)
theorem sc : Small scale C := Small.scale.mono (by intro s; unfold scale; omega)
theorem sp : Small scale prec := Small.scale.mono (by intro s; unfold scale; omega)
theorem sd : Small scale d := sn.add (.const 2)
theorem sb : Small scale b := widthN.pow 2
theorem sizeX : Small scale (fun s => s.X.size) := by
  apply ((sp.pow 8).add (.const 1)).mono
  intro s
  exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _))
theorem sizeP : Small scale (fun s => s.p.size) :=
  sizeX.mono (fun s => Nat.size_le_size (Finset.mem_Ioc.mp
    (NativeProbePrimeAddress.member s.tape.1)).2)
theorem smallBits : Small scale bits := by
  apply (sizeX.max sd).mono
  intro s
  exact max_le_max (Nat.clog_le_of_le_pow (Nat.lt_size_self s.X).le)
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)

theorem source : Num input scale N ∧ Num input scale n ∧ Num input scale prec ∧
    Num input scale A ∧ Fast input scale f ∧ Fast input scale u := by
  have h : Fast input scale input := .input
  change Fast input scale (fun s => input s) at h
  unfold input at h
  exact ⟨⟨widthN,h.left⟩,Num.of_small sn h.right.left,Num.of_small sp h.right.right.left,
    Num.of_small sa h.right.right.right.left,h.right.right.right.right.left,
    h.right.right.right.right.right⟩
theorem deg : Num input scale d := source.2.1.add (.const 2)
theorem trials : Num input scale b := source.1.size.power 2
theorem window : Num input scale X := (Num.const 2).pow (source.2.2.1.power 8) (sp.pow 8)

theorem form : FormCalls input scale d F :=
  FormCalls.create deg sd source.2.2.2.2.1 sk cost sbits bound

theorem left : s.u.left = num s.tape.1.val := by
  obtain ⟨_,_,eq,_,_⟩ := s.calls
  rw [eq]
  rfl

theorem address : Num input scale (fun s => s.tape.1.val) := by
  refine ⟨sizeX.mono (fun s => Nat.size_le_size ?_),
    (fstFast source.2.2.2.2.2).output_eq left⟩
  exact s.tape.1.isLt.le.trans (Nat.sub_le _ _)

theorem candidate : Num input scale p :=
  ((window.div (.const 2)).add (.const 1)).add address

theorem index_call (j : Fin s.b) : Call s.idx (num j.val) (num (s.tape.2.1 j).val) s.C := by
  obtain ⟨_,_,eq,c,_⟩ := s.calls
  unfold idx
  rw [eq]
  exact c j

theorem root_call : RootCalls s.tape.2.2 s.root s.C := by
  obtain ⟨_,_,eq,_,c⟩ := s.calls
  unfold root
  rw [eq]
  exact c

theorem reader : Reader input scale p d b bits (fun s => s.tape.2.2) root C :=
  ⟨candidate,deg,trials,sd,sb,smallBits,sc,sndFast (sndFast source.2.2.2.2.2),root_call⟩

theorem select : Fast input scale (fun s => maybe (fun i : Fin s.d => num i.val)
    (NativeProbeLiteralProposal.index s.X s.d s.b s.tape.2.1)) :=
  draw_call deg trials sb (fun s => le_max_right _ _) (fun s => s.tape.2.1)
    smallBits (fstFast (sndFast source.2.2.2.2.2)) sc index_call

end Ticket
end BitYProbeCount
#print axioms BitYProbeCount.Ticket.select
