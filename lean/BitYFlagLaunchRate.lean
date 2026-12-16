module

public import BitYFlagLaunch

@[expose] public section

/-! Uniform cost of the installed trial launch on every supported
strip, including the two residue-mode branches. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitPrivateBudgetedRank (Strip)
open BitYFeasible (Small)

def allowance (s : Strip) :=
  price s.q s.Q s.r + Floor.Strip.price s + 2000 +
    (15*(2*s.V.size+2)+38*(2*s.V.size)+300)+350

theorem scaled : Small Floor.Strip.size allowance := by
  let w := Floor.Strip.size
  have a := Small.scale (w:=w)
  have p : Small w (fun s=>s.q.size) := a.mono (by intro s; unfold w Floor.Strip.size; omega)
  have q : Small w (fun s=>s.Q.size) := a.mono (by intro s; unfold w Floor.Strip.size; omega)
  have r : Small w (fun s=>s.r.size) := a.mono (by intro s; unfold w Floor.Strip.size; omega)
  have v : Small w (fun s=>s.V.size) := a.mono (by intro s; unfold w Floor.Strip.size; omega)
  let c := Small.const (w:=w)
  have mul := (c 700).mul ((p.add (c 1)).pow 2)
  have inv := BitYPre.residueInvSmall (n:=fun s : Strip=>s.q) p
  have div := (r.add q).mul (((c 159).mul p).add (c 192))
  have cost := (((((c 30).mul p).add mul).add inv).add div).add (c 500)
  have pop := ((a.add (c 2)).pow Floor.Strip.exp).add (c 42)
  have d := (c 2).mul v
  have extra := (((c 15).mul (d.add (c 2))).add ((c 38).mul d)).add (c 300)
  exact (((cost.add pop).add (c 2000)).add extra).add (c 350)

def setup (W : ℕ) := (6*W+2)^Classical.choose scaled

theorem setup_rate {X : ℕ→Type} {W : Cost X} (h : Rate 0 W) :
    Rate 0 (fun N x=>setup (W N x)) :=
  (((Rate.c 6).left h).add (Rate.c 2)).pow (Classical.choose scaled)

theorem enough {C : Context} {R : Frame} {m : Mode} {W : ℕ}
    (hq : C.Q∈FifthIncoming.fieldPrimes C.S.height) (hr : C.r∈FifthIncoming.offsets C.S.height)
    (hp : 0 < m.prime) (p : m.prime.size≤W) (v : R.width.size≤W) (h : C.S.height.size≤W) :
    launchCost C R m ≤ setup W := by
  let s := strip C R m
  have q := (BitYFlagPhysical.ranges hq hr).1.trans h
  have r := (BitYFlagPhysical.ranges hq hr).2.trans h
  have d : digits s ≤ 2*R.width.size :=
    BitAuxiliaryPaidTrial.count_digits m _ _ _ _ hp hq hr
  have a : (count s).1.size ≤ 2*R.width.size+2 := by
    have e := (Nat.size_le_size (show (count s).1≤(count s).1-1+1 by omega)).trans
      (BitYArithmetic.size_add _ _)
    unfold digits at d
    have t : Nat.size 1=1 := rfl
    omega
  have l : Floor.Strip.size s ≤ 6*W := by
    have z := (BitYPre.residue_width hp (LateAuxiliaryFloorRank.residue C.Q C.r m)).trans p
    dsimp only [s,Floor.Strip.size,strip]
    omega
  apply le_trans _ ((Classical.choose_spec scaled s).trans (Nat.pow_le_pow_left (Nat.add_le_add_right l 2) _))
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ d)) _) _) _

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.enough
