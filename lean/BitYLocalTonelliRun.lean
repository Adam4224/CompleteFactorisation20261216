module

public import BitYLocalTonelliUpdate

@[expose] public section

noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z v s g u f ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Tonelli
open KalaiTonelli (squareIndex squareTimes loop)
variable {c t r a : ZMod p} {U : T}
variable [Fact p.Prime]

theorem visit (hp : p.size ≤ W) (ctx : Spot ρ 16 (num p)) (eq : Spot ρ 0 (comparator p U))
    (η : T) (hn : n ≤ W) (hm : m ≤ W) (c t r : ZMod p) :
    Visit (delay smaller (num n) (fn ρ) η) m c t r (Search.opt (loop n m c t r)) (cost W n) := by
  have pos := (Fact.out : p.Prime).pos
  have cheap := unit_ge W
  induction n generalizing m c t r with
  | zero =>
    let e := zero ρ m c t r
    have u : Spot e 27 (num p) := ctx
    have v : Spot e 11 (comparator p U) := eq
    have test := compare pos (relax hp) v.atIndex (idx 2 (residue p t) (env:=e) rfl)
      (one pos u.atIndex)
    rw [loop]
    split
    · rename_i h
      rw [decide_eq_true h] at test
      have a := idx 1 (residue p r) (env:=e) rfl
      exact (lift_zero (Within.yes test (Within.app .lam a (.mk .arg .literal))) η).mono
        (by simp [cost,tick]; omega)
    · rename_i h
      rw [decide_eq_false h] at test
      exact (lift_zero (Within.no test .literal) η).mono (by simp [cost,tick]; omega)
  | succ n ih =>
    let d := delay smaller (num n) (fn ρ) η
    let e := more ρ n m d c t r
    have u : Spot e 28 (num p) := ctx
    have v : Spot e 12 (comparator p U) := eq
    have ht : Spot e 2 (residue p t) := rfl
    have test := compare pos (relax hp) v.atIndex ht.atIndex (one pos u.atIndex)
    have sz := small hn
    rw [loop]
    split
    · rename_i h
      rw [decide_eq_true h] at test
      have a := idx 1 (residue p r) (env:=e) rfl
      exact (lift_succ (Within.yes test (Within.app .lam a (.mk .arg .literal)))).mono (by
        unfold cost; rw [Nat.succ_mul (n+1)]; unfold tick; omega)
    · rename_i h
      rw [decide_eq_false h] at test
      have k := ask_run hp u hm ht rfl v
      cases l : squareIndex (m-1) t with
      | none =>
        rw [l] at k
        exact (lift_succ (Within.no test (failure k))).mono (by
          unfold cost; rw [Nat.succ_mul (n+1)]; unfold tick; omega)
      | some i =>
        rw [l] at k
        have hi := (First.limit _ _ _ l).trans (by omega : m-1 ≤ W)
        let b := squareTimes (m-i-1) c
        have j := ih (by omega) hi (b*b) (t*(b*b)) (r*b)
        have z := update_run (ρ:=push (num i) update e) (r:=r) (t:=t) (c:=c) (u:=d)
          hp u.next hm hi rfl rfl rfl rfl rfl rfl j
        exact (lift_succ (Within.no test (success k z))).mono (by
          unfold cost; rw [Nat.succ_mul (n+1)]; unfold tick; omega)

theorem run (hp : p.size ≤ W) (ctx : Spot ρ 9 (num p)) (hn : n ≤ W) (hm : m ≤ W)
    {A B C D E F : T} {i j k l s q : ℕ}
    (a0 : Within A ρ (comparator p U) i) (a1 : Within B ρ (num n) j)
    (a2 : Within C ρ (num m) k) (a3 : Within D ρ (residue p c) l)
    (a4 : Within E ρ (residue p t) s) (a5 : Within F ρ (residue p r) q) :
    Within ((((((code.app A).app B).app C).app D).app E).app F) ρ
      (Search.opt (loop n m c t r)) (i+j+k+l+s+q+fee W) := by
  let e := put [comparator p U,num n,num m,residue p c,residue p t,residue p r] code ρ
  let g := push (comparator p U) worker.right e
  have z : Spot g 16 (num p) := ctx
  have v : Spot g 0 (comparator p U) := rfl
  have make : Within (worker.app (index 5)) e (fn g) 20 :=
    (Within.app .lam (idx 5 (comparator p U) (env:=e) rfl) .lam).mono (by decide)
  obtain ⟨_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,ll⟩ :=
    visit hp z v (closure smaller (num n) e) hn hm c t r
  have s := h2.run (enter h1 (idx 4 (num n) (env:=e) rfl) make) (idx 3 (num m) (env:=e) rfl)
  have d := h3.run s (idx 2 (residue p c) (env:=e) rfl)
  have t' := h4.run d (idx 1 (residue p t) (env:=e) rfl)
  have r' := h5.run t' (idx 0 (residue p r) (env:=e) rfl)
  have u := Nat.mul_le_mul_right (tick W) (show n+1≤W+1 by omega)
  exact (Within.app (.app (.app (.app (.app (.app .lam a0 .lam) a1 .lam) a2 .lam) a3 .lam)
    a4 .lam) a5 r').mono (by unfold fee cost; unfold cost at ll; omega)
end Tonelli
end BitYLocal
#print axioms BitYLocal.Tonelli.run
