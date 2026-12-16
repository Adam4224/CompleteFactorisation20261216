module

public import BitYClassBox

@[expose] public section

/-! Charge the two dyadic bands and the residual interval on the
actual three environments, uniformly over legal labels. -/
namespace BitYClassBox
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYClassInner (Job Made Draw retry retryCost)
open BitYPrivate (drawLimitTree)
open BitYPre (pow_apply mul_apply add_apply sub_apply)
open BitYArithmetic (powCost powStepCost)
open KalaiOuterAcceptance (scale)
open KalaiDyadicProposal (bandUpper)
open KalaiBinaryClassCursor (Limits)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 4800000

variable {N i j K n m W : ℕ} {p q r s ρ u v : T} {L : Limits} {P : T → Prop}

def Factors (N : ℕ) (u : T) :=
  ∃ ps : List ℕ, u=.pair (nums ps) (.pair .nil .nil) ∧ (∀ a∈ps,a.Prime) ∧ ps.prod≤2^(scale N+1)

noncomputable def factored (a b t z : T) :=
  ((((((YPrograms.code.KalaiBinaryClassCursor.factored.app T.nil.literal).app T.nil.literal).app
    a).app b).app t).app z)

def Bounded (N : ℕ) (L : Limits) (K : ℕ) :=
  ∀ {lo hi : ℕ} {p q r s ρ : T} {a b c d : ℕ}, lo≤2^(scale N+1) → hi≤2^(scale N+1) →
    Within p ρ (num lo) a → Within q ρ (num hi) b → Within r ρ (num L.blocks) c →
    Within s ρ (num L.chain) d → Made (Factors N) (factored p q r s) ρ (a+b+c+d+K)

theorem mono (h : Made P p ρ i) (le : i≤j) : Made P p ρ j := by
  obtain ⟨f,h,c⟩ := h
  refine ⟨f,h.mono le,fun w => ?_⟩
  obtain ⟨u,t,c,r⟩ := c w
  exact ⟨u,t,c.mono le,r⟩

def powerFee (W : ℕ) := W.size*powStepCost (W+1)+18

theorem power (a : Within p ρ (num n) i) (h : n≤W) :
    Within ((powCode.app (num 2).literal).app p) ρ (num (2^n)) (1+i+powerFee W) := by
  apply (pow_apply (Within.literal (y:=num 2)) a).mono
  unfold powCost powerFee powStepCost
  rw [Nat.size_pow,max_eq_right (by omega : 1 ≤ n+1)]
  have le := Nat.size_le_size h
  gcongr

theorem upper (a : Within p ρ (num n) i) (h : n+1≤W) :
    Within (YPrograms.code.KalaiDyadicProposal.bandUpper.app p) ρ (num (bandUpper n))
      (i+powerFee W+30*W+400) := by
  let e := push (num n) YPrograms.code.KalaiDyadicProposal.bandUpper.right ρ
  have x := add_apply (Within.arg (x:=num n) (f:=T.pair YPrograms.code.KalaiDyadicProposal.bandUpper.right ρ))
    (Within.literal (y:=num 1))
  have y := sub_apply (power x h) (Within.literal (y:=num 1))
  have le := BitYPre.size_self n
  exact (Within.app .lam a y).mono (by rw [Nat.size_pow,show Nat.size 1=1 by decide]; omega)

def allowance (K W : ℕ) := K+powerFee W+powerFee W+1000*W+1800
def retries (K W t : ℕ) := 50+retryCost (allowance K W) t

theorem band (cost : Bounded N L K)
    (a : Within p ρ (num n) i) (b : Within q ρ (drawLimitTree L) j)
    (hi : i≤20) (hj : j≤20) (h : n ≤ scale N) :
    Made (Factors N) ((BitYClassRetry.loop.lam.lam.app (factored ((powCode.app (num 2).literal).app p)
      (YPrograms.code.KalaiDyadicProposal.bandUpper.app p) ((index 0).fst.lam.app q)
      ((index 0).snd.fst.lam.app q))).app ((index 0).snd.snd.fst.lam.app q)) ρ
      (retries K (scale N+1) L.inner) := by
  have bl : Within ((index 0).fst.lam.app q) ρ (num L.blocks) (1+j+3+1) := .app .lam b Within.arg.left
  have ch : Within ((index 0).snd.fst.lam.app q) ρ (num L.chain) (1+j+4+1) := .app .lam b Within.arg.right.left
  have t : Within ((index 0).snd.snd.fst.lam.app q) ρ (num L.inner) 50 :=
    (Within.app .lam b Within.arg.right.right.left).mono (by omega)
  have lo := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show n ≤ scale N+1 by omega)
  have big : bandUpper n ≤ 2^(scale N+1) :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have u := cost lo big (power a (show n ≤ scale N+1 by omega)) (upper a (show n+1 ≤ scale N+1 by omega)) bl ch
  exact retry (mono u (j:=allowance K (scale N+1)) (by unfold allowance; omega)) t

theorem residual (cost : Bounded N L K) {r : T}
    (a : Within (index 5) r (num (scale N)) 12) (b : Within (index 4) r (num i) 10)
    (c : Within (index 3) r (num j) 8) (d : Within (index 2) r (drawLimitTree L) 6)
    (le : 2*i+j ≤ scale N) : Made (Factors N) part3 r (retries K (scale N+1) L.inner) := by
  have bl : Within ((index 0).fst.lam.app (index 2)) r (num L.blocks) 11 := .app .lam d Within.arg.left
  have ch : Within ((index 0).snd.fst.lam.app (index 2)) r (num L.chain) 12 := .app .lam d Within.arg.right.left
  have t : Within ((index 0).snd.snd.fst.lam.app (index 2)) r (num L.inner) 50 :=
    (Within.app .lam d Within.arg.right.right.left).mono (by decide)
  have u := sub_apply (sub_apply a (mul_apply (Within.literal (y:=num 2)) b)) c
  have l : scale N-2*i-j ≤ scale N+1 := by omega
  have val := power u l
  have high := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) l
  have m := cost (lo:=1) (by exact Nat.one_le_pow _ _ (by decide)) high (Within.literal (y:=num 1)) val bl ch
  have wi := BitYPre.size_self i
  have wj := BitYPre.size_self j
  have wx := BitYPre.size_self (2*i)
  have wn := BitYPre.size_self (scale N)
  have wr := BitYPre.size_self (scale N-2*i)
  refine retry (mono m (j:=allowance K (scale N+1)) ?_) t
  unfold allowance
  rw [show Nat.size 2=2 by decide]
  omega

def times (a b : ℕ) := a+b+b+400

def three (N : ℕ) (L : Limits) (K C : ℕ) :=
  let p := retries K (scale N+1) L.inner
  times p (times p (times p C))

noncomputable def afterThree (ρ : T) (N : ℕ) (L : Limits) (i j : ℕ) (x y z : T) :=
  push z fourth (push y third (push x second (initial ρ N L i j)))

def Rest (N : ℕ) (L : Limits) (ρ : T) (C : ℕ) :=
  ∀ i j, 2*i+j ≤ scale N → ∀ x y z, Factors N x → Factors N y → Factors N z →
    Job fourth (afterThree ρ N L i j x y z) C

theorem joined {C : ℕ} (cost : Bounded N L K) (h : Rest N L ρ C) :
    BitYClassProposal.Boxes N L ρ (three N L K C+three N L K C+90) := by
  apply reduce
  intro i j le
  let t := retries K (scale N+1) L.inner
  let e := initial ρ N L i j
  have a : Made (Factors N) part1 e t := band cost (idx 2 (num i) (env:=e) rfl)
    (idx 0 (drawLimitTree L) (env:=e) rfl) (by decide) (by decide) (by omega)
  refine BitYClassInner.bind (j:=times t (times t C)) a ?_
  intro x hx
  let v := push x second e
  have b : Made (Factors N) part2 v t := band cost (idx 2 (num j) (env:=v) rfl)
    (idx 1 (drawLimitTree L) (env:=v) rfl) (by decide) (by decide) (by omega)
  refine BitYClassInner.bind (j:=times t C) b ?_
  intro y hy
  let r := push y third v
  have c := residual cost (idx 5 (num (scale N)) (env:=r) rfl) (idx 4 (num i) (env:=r) rfl)
    (idx 3 (num j) (env:=r) rfl) (idx 2 (drawLimitTree L) (env:=r) rfl) le
  exact BitYClassInner.bind c (fun z hz => h i j le x y z hx hy hz)

end
end BitYClassBox
#print axioms BitYClassBox.joined
