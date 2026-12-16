module

public import BitYLocalOption
public import BitYLocalRec

@[expose] public section

/-! The valuation scanner divides only on a successful divisibility
test. Every division weakly decreases the signed input width, and
the initial exponent bounds the number of delayed calls. -/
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
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Strip
open KalaiRamifiedRoots (strip strip_spec)
open BitYCarried (ReadEntry)

theorem test (pos : 0 < p) (hp : p.size ≤ W) (hd : D.natAbs.size ≤ W)
    (a : Within x ρ (integer p) i) (b : Within y ρ (integer D) j) :
    Within ((intDvdCode.app x).app y) ρ (.bit (decide ((p:ℤ) ∣ D))) (i+j+2*unitCost W+100) := by
  let e := push (integer D) intDvdCode.right.right (push (integer p) intDvdCode.right ρ)
  have h : Within T.arg (SignedFrame intDvdBody e p D) (.pair (integer p) (integer D)) 2 := .arg
  obtain ⟨_,la,ha⟩ := h.left
  obtain ⟨_,lb,hb⟩ := h.right
  obtain ⟨_,lc,hc⟩ := BitYArithmetic.intMod_counted hb ha
  obtain ⟨_,ld,hz⟩ := BitYArithmetic.abs_counted hc
  have intPos : (0:ℤ)<p := by omega
  have q := Int.emod_nonneg D intPos.ne'
  have r := Int.emod_lt_of_pos D intPos
  have s := (Nat.size_le_size (show (D%(p:ℤ)).natAbs ≤ p by omega)).trans hp
  have l := signed_div_le (relax hd) (relax hp)
  have cost := unit_ge W
  change _ ≤ _ + _ + BitYArithmetic.intDivCost D.natAbs.size p.size at lc
  have t : Within intDvdBody (SignedFrame intDvdBody e p D) (.bit (decide ((p:ℤ)∣D)))
      (2*unitCost W+50) := by
    have ab : Within (absCode.app ((intModCode.app T.arg.snd).app T.arg.fst))
        (SignedFrame intDvdBody e p D) (num (D%(p:ℤ)).natAbs) (2*unitCost W+25) :=
      ⟨_,by unfold window at cost; omega,hz⟩
    by_cases z : (D%(p:ℤ)).natAbs = 0
    · apply BitYPre.within_value (x:=.bit true) _ (intDvd_body _ _ _)
      rw [z] at ab
      exact (Within.app .lam ab (Within.no Within.arg (.literal (y:=.bit true)))).mono (by omega)
    · apply BitYPre.within_value (x:=.bit false) _ (intDvd_body _ _ _)
      exact (Within.app .lam ab (Within.positive Within.arg (Nat.pos_of_ne_zero z)
        (.literal (y:=.bit false)))).mono (by omega)
  exact (Within.app (.app .lam a .lam) b (.app .lam (.mk Within.outer.left .arg) t)).mono (by omega)

theorem width (p e : ℕ) (D : ℤ) : (strip p e D).2.natAbs.size ≤ D.natAbs.size := by
  induction e generalizing D with
  | zero => rw [strip]
  | succ e ih =>
    rw [strip]
    split
    · exact (ih _).trans (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _))
    · exact le_rfl

noncomputable def code := YPrograms.code.KalaiRamifiedRoots.strip
noncomputable def inc :=
  (pairCode.app ((addCode.app (T.arg.fst.lam.app (index 0))).app (num 1).literal)).app
    (T.arg.snd.lam.app (index 0))
noncomputable def base := (pairCode.app (num 0).literal).app (index 1)
noncomputable def cast := (ofNatCode.app (index 0)).lam.app (index 6)
noncomputable def hi :=
  ((intDvdCode.app cast).app (index 1)).branch base
    (inc.lam.app ((Rec.prev (index 0)).app ((intDivCode.app (index 1)).app cast)))
noncomputable def worker := YPrograms.code.KalaiRamifiedRoots.strip._f

theorem shape : worker = curry 4 (Rec.body base hi) := rfl

def pack (v : ℕ × ℤ) := T.pair (num v.1) (integer v.2)
def tick (W : ℕ) := 6*unitCost W + 1800
def fee (W : ℕ) := (W+1)*tick W+140

theorem fee_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) :=
  ((hw.add (Rate.c 1)).left (((Rate.c 6).left (unit_rate hw)).add (Rate.c 1800))).add (Rate.c 140)

theorem add_one (h : n ≤ W) (s : Spot ρ 0 (.pair (num n) x)) :
    Within inc ρ (.pair (num (n+1)) x) (unitCost W+60) := by
  have a := Within.app .lam s.atIndex Within.arg.left
  have b := Within.app .lam s.atIndex Within.arg.right
  exact (pair (nAdd (small h) (oneSmall W) a Within.literal) b).mono (by omega)

theorem loop (pos : 0 < p) (hp : p.size ≤ W) (he : e ≤ W) (hd : D.natAbs.size ≤ W)
    (ctx : Spot ρ 0 (num p)) (η : T) :
    ReadEntry (delay smaller (num e) (Rec.fn base hi ρ) η) (integer D)
      (pack (strip p e D)) ((e+1)*tick W) := by
  have l := unit_ge W
  induction e generalizing D with
  | zero =>
    let env := Rec.first base hi ρ (integer D)
    have z := pair (Within.literal (y:=num 0)) (idx 1 (integer D) (env:=env) rfl)
    rw [strip]
    exact Rec.mono (Rec.zero z) (by simp [tick])
  | succ e ih =>
    let u := delay smaller (num e) (Rec.fn base hi ρ) η
    let env := Rec.next base hi ρ e u (integer D)
    have p6 := castWrap (idx 6 (num p) (env:=env) ctx)
    have p1 := idx 1 (integer D) (env:=env) rfl
    have p0 := idx 0 u (env:=env) rfl
    have t := test pos hp hd p6 p1
    have c := small he
    rw [strip]
    split
    · rename_i h
      rw [decide_eq_true h] at t
      have d := zDiv (A:=D) (B:=↑p) (relax hd) (relax hp) p1 p6
      have r := ih (by omega) ((Nat.size_le_size (Int.natAbs_ediv_le_natAbs D p)).trans hd)
      have u := Rec.previous r p0 d
      let v := strip p e (D/p)
      have k := (strip_spec p e (D/p)).1.trans (by omega : e ≤ W)
      have z := add_one (ρ:=push (pack v) inc env) (x:=integer v.2) k rfl
      exact Rec.mono (Rec.succ (Within.yes t (Within.app .lam u z))) (by
        rw [Nat.succ_mul (e+1) (tick W)]; unfold tick; omega)
    · rename_i h
      rw [decide_eq_false h] at t
      exact Rec.mono (Rec.succ (Within.no t (pair (Within.literal (y:=num 0)) p1))) (by
        rw [Nat.succ_mul (e+1) (tick W)]; unfold tick; omega)

theorem run (pos : 0 < p) (hp : p.size ≤ W) (he : e ≤ W) (hd : D.natAbs.size ≤ W)
    {x y z ρ : T} {i j k : ℕ}
    (a : Within x ρ (num p) i) (b : Within y ρ (num e) j) (d : Within z ρ (integer D) k) :
    Within (((code.app x).app y).app z) ρ (pack (strip p e D)) (i+j+k+fee W) := by
  let u := put [num p,num e,integer D] code ρ
  let v := push (num p) worker.right u
  have l := loop (ρ:=v) pos hp he hd rfl (closure smaller (num e) u)
  have mk : Within (worker.app (index 2)) u (Rec.fn base hi v) 12 :=
    (Within.app .lam (idx 2 (num p) (env:=u) rfl) .lam).mono (by decide)
  have h := Rec.start l (idx 1 (num e) (env:=u) rfl) mk (idx 0 (integer D) (env:=u) rfl)
  have r := Nat.mul_le_mul_right (tick W) (show e+1 ≤ W+1 by omega)
  exact (Within.app (.app (.app .lam a .lam) b .lam) d h).mono (by unfold fee; omega)

end Strip
end BitYLocal
#print axioms BitYLocal.Strip.run
