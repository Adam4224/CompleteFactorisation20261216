module

public import BitYReconstructModMeter
public import BitYReconstructWordSupport

@[expose] public section

/-! Unit guard with a delayed success continuation. A failed gcd
guard validates its proper divisor and preserves its debit. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitPublicModularClock (guardRun unitTicks)
open NativePrimeInstructionClock (gcdMeter gcd_value)
open MainInternalChildLoop (Outcome)
open BitPublicOrderClock (Run)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

def guardWithDebit : T :=
  .mk (.fst .arg) (plus (.snd (.fst .outer)) (.snd .arg))

def guardReject (N : T) : T :=
  let d := T.fst .arg
  let fee := T.snd .arg
  let no := T.mk (.literal (outcomeTree id (.failed : Outcome 0 T))) fee
  let factor := T.mk (.mk (.literal (.tag 2)) (.mk d (.literal (.pair .nil .nil)))) fee
  let lo := T.app (.app leCode (natural 2)) d
  let hi := T.app (.app leCode (suc d)) N
  .branch lo no (.branch hi no factor)

def guardAfter : T :=
  let input := T.fst .outer
  let N := T.fst (.snd input)
  let c := T.snd (.snd (.snd input))
  let t := T.app (.app eqCode (.fst .arg)) (natural 1)
  .branch t (guardReject N) (.app (.lam guardWithDebit) (.app c (.literal .nil)))

def guardLoop : T :=
  let A := T.fst .arg
  let N := T.fst (.snd .arg)
  let V := T.fst (.snd (.snd .arg))
  .app (.lam guardAfter) (guardHead A N V)

def guardCode (M N V C : T) := T.app (.lam guardLoop) (.mk M (.mk N (.mk V C)))

def guardLocal (A n B : ℕ) := guardHeadWork A n+240*(n.size+B+5)

theorem guard_reject_counted {X : Type} (enc : X → T) {n : ℕ} {v : ZMod n}
    (A : ℕ) {ρ N : T} {i : ℕ}
    (hn : Within N (push (.pair (num (gcdMeter v.val n).1)
      (num (((gcdMeter v.val n).2+3)*unitTicks A n))) guardAfter ρ) (num n) i)
    (pos : 0<n) :
    Within (guardReject N) (push (.pair (num (gcdMeter v.val n).1)
      (num (((gcdMeter v.val n).2+3)*unitTicks A n))) guardAfter ρ)
      (runTree (outcomeTree enc)
        (if h : 1<(gcdMeter v.val n).1 ∧ (gcdMeter v.val n).1<n ∧ (gcdMeter v.val n).1∣n
          then (.factor _ h,((gcdMeter v.val n).2+3)*unitTicks A n)
          else (.failed,((gcdMeter v.val n).2+3)*unitTicks A n)))
      (i+100*n.size+130) := by
  let g := (gcdMeter v.val n).1
  let cost := ((gcdMeter v.val n).2+3)*unitTicks A n
  let e := push (.pair (num g) (num cost)) guardAfter ρ
  have d : Within (.fst .arg) e (num g) 3 := Within.arg.left
  have fee : Within (.snd .arg) e (num cost) 3 := Within.arg.right
  have div : g∣n := by unfold g; rw [gcd_value]; exact Nat.gcd_dvd_right _ _
  have upto : g.size≤n.size := Nat.size_le_size (Nat.le_of_dvd pos div)
  let no := T.mk (.literal (outcomeTree id (.failed : Outcome 0 T))) (.snd .arg)
  let fac := T.mk (.mk (.literal (.tag 2)) (.mk (.fst .arg) (.literal (.pair .nil .nil)))) (.snd .arg)
  have no' : Within no e (.pair (.pair (.tag 0) .nil) (num cost)) 5 := Within.mk Within.literal fee
  have fac' : Within fac e (.pair (.pair (.tag 2) (.pair (num g) (.pair .nil .nil))) (num cost)) 11 := by
    exact (Within.mk (Within.mk Within.literal (Within.mk d Within.literal)) fee).mono (by omega)
  have lower := le_apply (Within.literal (y:=num 2)) d
  have costs : min (2:ℕ).size g.size≤2 := (min_le_left _ _).trans (by decide)
  have higher := le_apply (succ_apply d) hn
  have u : min (g+1).size n.size≤n.size := min_le_right _ _
  by_cases lo : 1<g
  · rw [decide_eq_true (show 2≤g by omega)] at lower
    by_cases hi : g<n
    · rw [decide_eq_true (show g+1≤n by omega)] at higher
      have good : 1<g ∧ g<n ∧ g∣n := ⟨lo,hi,div⟩
      rw [dif_pos good]
      exact (Within.yes (a:=no) lower (Within.yes (a:=no) higher fac')).mono (by omega)
    · rw [decide_eq_false (show ¬g+1≤n by omega)] at higher
      have bad : ¬(1<g ∧ g<n ∧ g∣n) := fun h=>hi h.2.1
      rw [dif_neg bad]
      exact (Within.yes (a:=no) lower (Within.no (b:=fac) higher no')).mono (by omega)
  · rw [decide_eq_false (show ¬2≤g by omega)] at lower
    have bad : ¬(1<g ∧ g<n ∧ g∣n) := fun h=>lo h.1
    rw [dif_neg bad]
    exact (Within.no (b:=.branch (.app (.app leCode (suc (.fst .arg))) N) no fac) lower no').mono (by omega)

theorem guard_counted {X : Type} {M N V C ρ c : T} {A n B H i j k l : ℕ} {v : ZMod n}
    (big : 1<n) (enc : X → T) (onUnit : Unit → Run (Outcome n X))
    (a : Within M ρ (num A) i) (nm : Within N ρ (num n) j)
    (hv : Within V ρ (residue n v) k) (hc : Within C ρ c l)
    (fit : (guardRun A v onUnit).2.size≤B)
    (success : (gcdMeter v.val n).1=1 → Call c .nil (runTree (outcomeTree enc) (onUnit ())) H) :
    Within (guardCode M N V C) ρ (runTree (outcomeTree enc) (guardRun A v onUnit))
      (i+j+k+l+guardLocal A n B+(if (gcdMeter v.val n).1=1 then H else 0)) := by
  let g := (gcdMeter v.val n).1
  let paid := ((gcdMeter v.val n).2+3)*unitTicks A n
  let e := push (.pair (num A) (.pair (num n) (.pair (residue n v) c))) guardLoop ρ
  let after := push (.pair (num g) (num paid)) guardAfter e
  have A' : Within (.fst .arg) e (num A) 3 := Within.arg.left
  have N' : Within (.fst (.snd .arg)) e (num n) 4 := Within.arg.right.left
  have V' : Within (.fst (.snd (.snd .arg))) e (residue n v) 5 := Within.arg.right.right.left
  have c' : Within (.snd (.snd (.snd (.fst .outer)))) after c 7 := Within.outer.left.right.right.right
  have N'' : Within (.fst (.snd (.fst .outer))) after (num n) 6 := Within.outer.left.right.left
  have head : Within (guardHead (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))) e
      (.pair (num g) (num paid)) (3+4+5+guardHeadWork A n) := guard_head_counted big A' N' V'
  have g' : Within (.fst .arg) after (num g) 3 := Within.arg.left
  have test := eq_apply g' (Within.literal (y:=num 1))
  have width : min g.size (1:ℕ).size≤1 := (min_le_right _ _).trans (by decide)
  have data := Within.mk a (Within.mk nm (Within.mk hv hc))
  by_cases h : g=1
  · let child := onUnit ()
    let e' := push (runTree (outcomeTree enc) child) guardWithDebit after
    have sizes : (paid+child.2).size≤B := by
      simpa only [guardRun,show (gcdMeter v.val n).1=g from rfl,h,ite_true] using fit
    have paid' : Within (.snd (.fst .outer)) e' (num paid) 5 := Within.outer.left.right
    have deb' : Within (.snd .arg) e' (num child.2) 3 := Within.arg.right
    have sum := plus_small paid' deb' ((Nat.size_le_size (Nat.le_add_right _ _)).trans sizes)
      ((Nat.size_le_size (Nat.le_add_left _ _)).trans sizes)
    have double := Within.mk Within.arg.left sum
    have used := (success h).run c' (Within.literal (y:=.nil))
    rw [decide_eq_true h] at test
    have yes := Within.yes (a:=guardReject (.fst (.snd (.fst .outer)))) test
      (Within.app Within.lam used double)
    have out := Within.app Within.lam data (Within.app Within.lam head yes)
    simp only [guardRun,show (gcdMeter v.val n).1=g from rfl,h,ite_true]
    exact out.mono (by unfold guardLocal; omega)
  · rw [decide_eq_false h] at test
    have reject := guard_reject_counted enc A N'' (Nat.zero_lt_of_lt big)
    have no := Within.no (b:=.app (.lam guardWithDebit) (.app (.snd (.snd (.snd (.fst .outer)))) (.literal .nil))) test reject
    have out := Within.app Within.lam data (Within.app Within.lam head no)
    simp only [guardRun,show (gcdMeter v.val n).1=g from rfl,h,ite_false]
    exact out.mono (by unfold guardLocal; omega)

end
end BitYReconstruct

#print axioms BitYReconstruct.guard_counted
