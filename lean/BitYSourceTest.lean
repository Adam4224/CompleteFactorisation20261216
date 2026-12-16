module

public import BitYSourceRows
public import BitYSparseVolume

@[expose] public section

/-! Uniform tree program for the row test. The trivial one-element
residue ring accepts every product. Zero never enters the source. -/
namespace BitYSource
open BitXCode BitYCost
open BitYPublic (RPair RAtom RWord RRecords)
open BitYFeasible (Fast Small Num)
open BitYFlag (Link Sequence Block Recs Atoms Factors)
open BitYPre (Coeff Modulus)
open BitYProbeCount (packList fstFast sndFast request)
open BitYSparseCode (push)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
noncomputable section

variable {S U α : Type} {e : S→T} {w n : S→ℕ} {R : Rel α} {xs : S→List α}

open BitYSparse (volume)
open BitPrivateRowVerify (passes)

structure Check where
  N : ℕ
  Q : ℕ
  r : ℕ
  a : ℕ
  rs : Records
  v : T
  large : 1 < N
  rep : RRecords rs v

def input (z : Check) :=
  T.pair (num z.N) (.pair (num z.Q) (.pair (num z.r) (.pair (num z.a) z.v)))
def weight (z : Check) := z.N.size+z.Q.size+z.r.size+z.a.size+volume z.rs
def answer (z : Check) := T.bit (test z.N z.Q z.r z.a z.rs)

theorem fast : Fast input weight answer := by
  have base : Fast input weight (fun z=>.pair (num z.N)
      (.pair (num z.Q) (.pair (num z.r) (.pair (num z.a) z.v)))) := .input
  refine tested (n:=Check.N) (q:=Check.Q) (r:=Check.r) (a:=Check.a) (rs:=Check.rs)
    ⟨Check.large,?_,base.left⟩ ⟨?_,base.right.left⟩ ⟨?_,base.right.right.left⟩
    ⟨?_,base.right.right.right.left⟩
    ⟨fun z=>Nat.le_add_left _ _,_,base.right.right.right.right,Check.rep⟩
  all_goals exact Small.scale.mono (fun z=>by unfold weight; omega)

theorem uniform : ∃ p : T, ∃ d : ℕ, ∀ z c,
    Within p (.pair (input z) c) (answer z) ((weight z+2)^d) := by
  obtain ⟨p,_,⟨d,b⟩,u⟩ := fast
  exact ⟨p,d,fun z c => (u z c).mono (b z)⟩

def core := Classical.choose uniform
def exponent := Classical.choose (Classical.choose_spec uniform)

theorem core_run (z : Check) (c : T) :
    Within core (.pair (input z) c) (answer z) ((weight z+2)^exponent) :=
  Classical.choose_spec (Classical.choose_spec uniform) z c

def check (N Q r a x : T) :=
  T.branch (.snd N) (.literal (.bit true))
    (.app (.lam core) (.mk N (.mk Q (.mk r (.mk a x)))))

def checkFee (N Q r a b : ℕ) :=
  (N.size+Q.size+r.size+a.size+b+2)^exponent + 10

theorem one (Q r a : ℕ) (rs : Records) : test 1 Q r a rs=true := by
  have u : BitPrivateRowVerify.unitsTest 1 Q r rs=true := by
    simp [BitPrivateRowVerify.unitsTest,BitPrivateRowVerify.unitTest]
  simpa only [test,u,ite_true,decide_eq_true_eq] using
    (Subsingleton.elim (BitPrivateRowVerify.rowValue 1 Q r rs) (a:ZMod 1))

theorem check_run {N Q r a : ℕ} (pos : 0<N) {rs : Records} {v : T}
    (rep : RRecords rs v) {A B C D E ρ : T} {i j k l m : ℕ}
    (hn : Within A ρ (num N) i) (hq : Within B ρ (num Q) j)
    (hr : Within C ρ (num r) k) (ha : Within D ρ (num a) l) (he : Within E ρ v m) :
    Within (check A B C D E) ρ (.bit (test N Q r a rs))
      (2*i+j+k+l+m+checkFee N Q r a (volume rs)) := by
  have s := hn.snd
  rw [num_pos pos] at s
  change Within (.snd A) ρ (num (N/2)) (i+1) at s
  rcases Nat.eq_or_lt_of_le pos with eq|lt
  · subst N
    rw [one]
    exact (Within.no s Within.literal).mono (by unfold checkFee; omega)
  · let z : Check := ⟨N,Q,r,a,rs,v,lt,rep⟩
    exact (s.positive (by omega) (Within.app .lam (hn.mk (hq.mk (hr.mk (ha.mk he))))
      (core_run z _))).mono (by unfold checkFee; dsimp only [weight,z]; omega)

end
end BitYSource
set_option linter.hashCommand false in
#print axioms BitYSource.check_run
