module

public import BitYPrivateFastAdapter
public import BitYPrivateTreeRun
public import LateInternalGatePrices
import all BitYPreNodePrice
import all BitYPrivateTreeRun

@[expose] public section

/-! Separate fixed-width evaluator visits from the two nonpolynomial
elliptic counters, including the costs of rejected draws and early exits. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYFeasible BitYPre
open BitYArithmetic (testBody testPrice test_counted primePrice primePrice_bound size_add size_pow size_mul)
open GuardedCantorRecognition (cutoffBits)
open GuardedEllipticStages (upper)
open FastEllipticSchedule (width trials)
open BitCantorPaidTreeBound (potential)
open private prepareUnit_small from BitYPreNodePrice
open private walk_width from BitYPrivateTreeRun

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def fastWeight (s : FastArgs) : ℕ := s.n.size+s.y.size+s.L.size+s.B
def fastScale (s : FastArgs) : ℕ := (width s.y+1)*(trials s.n s.y s.L+1)

def nativeCap (r : ℕ) : ℕ :=
  1000000*(NativeLiteralPrimeTest.constant+NativeLiteralPrimeTest.constant.size+1)*(r.size+1)^8

theorem native_call {r R : ℕ} (bound : r≤R) (ρ : T) :
    Call (.pair (testBody NativeLiteralPrimeTest.constant) ρ) (num r)
      (.bit (NativeLiteralPrimeTest.test r)) (nativeCap R) := by
  obtain ⟨c,le,run⟩ := test_counted NativeLiteralPrimeTest.constant r
    (.pair (testBody NativeLiteralPrimeTest.constant) ρ)
  have price : testPrice NativeLiteralPrimeTest.constant r.size ≤ primePrice r.size := Nat.le_add_right _ _
  have h : primePrice r.size≤nativeCap R :=
    (primePrice_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.size_le_size bound)) _))
  exact ⟨_,ρ,rfl,⟨c,(le.trans price).trans h,run⟩⟩

private theorem ceil_ratio (a b u : ℕ) (h : a≤b) (pos : 0<b) :
    SmallPart.ceilDiv (a*u) b ≤u := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  have less := Nat.mul_le_mul_right u h
  rw [Nat.succ_mul,Nat.mul_comm u b]
  omega

theorem fast_width_size (y : ℕ) : (width y+1).size≤y.size+3 := by
  have cap := (ceil_ratio 7071 10000 (cutoffBits y) (by decide) (by decide)).trans (cutoffBits_le y)
  have size : (width y).size≤y.size+1 := by rw [width,Nat.size_pow]; change SmallPart.ceilDiv (7071*cutoffBits y) 10000+1≤_; omega
  have next := size_add (width y) 1
  rw [Nat.size_one] at next
  omega

theorem fast_trials_size (a y L : ℕ) : (trials a y L).size≤2*(a.size+y.size+2)+L.size+y.size+2 := by
  have base := (ceil_ratio 500021213 707100000 (cutoffBits y) (by decide) (by decide)).trans (cutoffBits_le y)
  have expSize : (2^SmallPart.ceilDiv (500021213*cutoffBits y) 707100000 : ℕ).size ≤ y.size+1 := by
    rw [Nat.size_pow]
    omega
  let S := a.size+y.size+1
  have small : S.size≤a.size+y.size+2 := (size_self S).trans (by unfold S; omega)
  have powSize := size_pow S 2
  have common := size_mul (S^2*L) (2^SmallPart.ceilDiv (500021213*cutoffBits y) 707100000)
  have f := size_mul (S^2) L
  change (S^2*L*2^SmallPart.ceilDiv (500021213*cutoffBits y) 707100000).size≤_
  omega

theorem upper_size (y : ℕ) : (upper y).size≤y.size+5 := by
  have small : upper y≤5*y+1 := by unfold upper; have := Nat.sqrt_le_self (4*y); omega
  have p := size_mul 5 y
  have q := size_add (5*y) 1
  have bits : (5:ℕ).size=3 := by decide
  rw [bits] at p
  rw [Nat.size_one] at q
  exact (Nat.size_le_size small).trans (q.trans (by omega))

private theorem native_small {S : Type} {w r : S → ℕ}
    (h : Small w (fun s => (r s).size)) : Small w (fun s => nativeCap (r s)) :=
  (Small.const (1000000*(NativeLiteralPrimeTest.constant+NativeLiteralPrimeTest.constant.size+1))).mul
    ((h.add (.const 1)).pow 8)

private theorem round_small {S : Type} {w n R U fee : S → ℕ}
    (h : Small w (fun s => (n s).size)) (r : Small w (fun s => (R s).size))
    (next : Small w (fun s => (R s+1).size)) (u : Small w (fun s => (U s).size))
    (c : Small w fee) : Small w (fun s => ellipticRound (n s) (R s) (U s) (fee s)) := by
  have aff := (h.add (.const 2)).pow (BitYSeed.exp affine_add_fast)
  have scalar := (r.mul ((((Small.const 2).mul (aff.add (.const 30))).add (.const 85)))).add (.const 8)
  have m := scalar.add (.const 40)
  have p := (m.add ((Small.const 15).mul (u.mono (fun _ => size_self _)))).add (.const 100)
  exact (((c.add (root_fee_small u)).add (u.mul p)).add ((Small.const 30).mul next)).add (.const 180)

private theorem draw_small {S : Type} {w n b s : S → ℕ}
    (hn : Small w (fun i => (n i).size)) (hb : Small w b) (hs : Small w (fun i => (s i).size)) :
    Small w (fun i => drawRound (n i) (b i) (s i)) := by
  have b₀ : Small w (fun i => (b i).size) := hb.mono (fun _ => size_self _)
  have c := (hb.mul (((Small.const 15).mul b₀).add (.const 50))).add (.const 11)
  have digit := (c.add ((Small.const 30).mul hb)).add (.const 60)
  exact (((digit.add ((Small.const 38).mul hn)).add ((Small.const 15).mul hs)).add (.const 150))

theorem fast_node_bound :
    ∃ m : ℕ, ∀ s : FastArgs, fastNodePrice s (nativeCap (width s.y+1)) ≤ fastScale s*(fastWeight s+2)^m := by
  let w := fastWeight
  have hn : Small w (fun s => s.n.size) := Small.scale.mono (fun _ => by unfold w fastWeight; omega)
  have hy : Small w (fun s => s.y.size) := Small.scale.mono (fun _ => by unfold w fastWeight; omega)
  have hL : Small w (fun s => s.L.size) := Small.scale.mono (fun _ => by unfold w fastWeight; omega)
  have hB : Small w (fun s => s.B) := Small.scale.mono (fun _ => by unfold w fastWeight; omega)
  have sB : Small w (fun s => s.B^4) := hB.pow 4
  have hR : Small w (fun s => (width s.y+1).size) := (hy.add (.const 3)).mono (fun s => fast_width_size s.y)
  have capW : Small w (fun s => (width s.y).size) := hR.mono (fun _ => Nat.size_le_size (Nat.le_succ _))
  have hU : Small w (fun s => (upper s.y).size) := (hy.add (.const 5)).mono (fun s => upper_size s.y)
  have hT : Small w (fun s => (trials s.n s.y s.L).size) :=
    ((((Small.const 2).mul ((hn.add hy).add (.const 2))).add hL).add hy).add (.const 2) |>.mono
      (fun s => fast_trials_size s.n s.y s.L)
  have hNext : Small w (fun s => (width s.y+1+1).size) := (hR.add (.const 2)).mono (fun s => by
    have step := size_add (width s.y+1) 1
    rw [Nat.size_one] at step
    omega)
  have hSch : Small w FastArgs.width := (((hn.add hy).add hL).add (hB.mono (fun _ => size_self _)))
  let r := fun s : FastArgs => ellipticRound s.n (width s.y+1) (upper s.y) (nativeCap (width s.y+1))
  let q := fun s : FastArgs => 3*(s.B^4*drawRound s.n s.n.size (s.B^4))+(s.n.size+2)^BitYSeed.exp discriminant_fast+
    reportCost s.n+700+15*(width s.y).size+15*(trials s.n s.y s.L).size+70
  let p := fun s : FastArgs => prepareUnit s.n 0+(s.width+2)^BitYSeed.exp fast_schedule+235
  have rr : Small w r := round_small hn hR hNext hU (native_small hR)
  have retry : Small w (fun s => s.B^4*drawRound s.n s.n.size (s.B^4)) :=
    sB.mul (draw_small hn hn (sB.mono (fun _ => size_self _)))
  have qq : Small w q :=
    (((((((Small.const 3).mul retry).add ((hn.add (.const 2)).pow (BitYSeed.exp discriminant_fast))).add
      (report_small_fee hn)).add (.const 700)).add ((Small.const 15).mul capW)).add
      ((Small.const 15).mul hT)).add (.const 70)
  have pp : Small w p := ((prepareUnit_small hn (Small.const (0:ℕ).size)).add
    ((hSch.add (.const 2)).pow (BitYSeed.exp fast_schedule))).add (.const 235)
  obtain ⟨m,fit⟩ := (rr.add qq).add pp
  refine ⟨m,fun s => ?_⟩
  let R := width s.y+1
  let T := trials s.n s.y s.L
  let fee := nativeCap R
  have noZero : 1≤R := by unfold R; omega
  have prep : prepareCost s.n 0≤prepareUnit s.n 0 := by simpa only [Nat.zero_add,Nat.one_mul] using prepare_unit s.n 0
  have pieces : oneTrialPrice s.n s.y (width s.y) (s.B^4) fee+15*T.size+70 = R*r s+q s := by
    dsimp only [oneTrialPrice,trialPrice,q,r,R,T,fee]
    omega
  have sCap : fastNodePrice s fee ≤ T*(R*r s+q s)+p s := by
    unfold fastNodePrice scheduledPrice trialsCharge
    change prepareCost s.n 0+(T*(oneTrialPrice s.n s.y (width s.y) (s.B^4) fee+15*T.size+70)+15+
      (s.width+2)^BitYSeed.exp fast_schedule+70)+150≤_
    rw [pieces]
    unfold p
    omega
  have drop (a : ℕ) : a≤R*a := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right a noZero
  have combine : T*(R*r s+q s)+p s ≤ fastScale s*(r s+q s+p s) := calc
    _ ≤ T*(R*r s+R*q s)+R*p s :=
      Nat.add_le_add (Nat.mul_le_mul_left T (Nat.add_le_add_left (drop _) _)) (drop _)
    _ ≤ T*(R*r s+R*q s)+R*p s+T*(R*p s)+(R*r s+R*q s) := by omega
    _ = _ := by change _ = (R*(T+1))*(r s+q s+p s); ring
  exact sCap.trans (combine.trans (Nat.mul_le_mul_left _ (fit s)))

theorem elliptic_scale_quote (s : FastArgs) :
    fastScale s ≤ 2*((s.n.size+s.y.size+1)^2*s.L*LateInternalGatePrices.elliptic s.y)+
      2*width s.y+2*trials s.n s.y s.L+1 := by
  rw [←LateInternalGatePrices.ellipticExact]
  unfold fastScale
  rw [Nat.mul_add,Nat.add_mul]
  simp only [one_mul,mul_one]
  omega

theorem elliptic_scale_main (s : FastArgs) (pos : 0<s.L) :
    fastScale s ≤ 4*((s.n.size+s.y.size+1)^2*s.L*LateInternalGatePrices.elliptic s.y) := by
  have w : 1≤width s.y := Nat.pow_pos (by decide)
  have t : 1≤trials s.n s.y s.L := by
    apply Nat.succ_le_of_lt
    unfold trials
    positivity
  rw [←LateInternalGatePrices.ellipticExact]
  unfold fastScale
  exact (Nat.mul_le_mul (show width s.y+1≤2*width s.y by omega)
    (show trials s.n s.y s.L+1≤2*trials s.n s.y s.L by omega)).trans_eq (by ring)

private theorem node_budget_sum (s z : ℕ) : s*z+1000*z*s=1001*z*s := by ring

private theorem walk_budget_sum (z e s : ℕ) : 3*z*(1001*z^e*s)=3003*z^(e+1)*s := by
  rw [pow_succ']
  ring

private theorem walk_budget_pad (z : ℕ) : 3003*z+160*z=3163*z := by ring

attribute [local irreducible] fastNodePrice nativeCap

theorem native_fast_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ A e : ℕ, ∀ B y L h a (pos : 0<a) w ρtest ρ,
    Within fastWalkBody
      (fastWalkEnv (.pair (testBody NativeLiteralPrimeTest.constant) ρtest) B y L h a w ρ)
      (treeTape (BitScreenArithmeticGate.walkInput rh grh NativeLiteralPrimeTest.test B y L h a pos w))
      (A*(fastWeight ⟨a,y,L,B⟩+h.size+2)^e*fastScale ⟨a,y,L,B⟩) := by
  obtain ⟨m,law⟩ := fast_node_bound
  let e := max m 2
  refine ⟨3163,e+1,fun B y L h a pos w ρtest ρ => ?_⟩
  let base : FastArgs := ⟨a,y,L,B⟩
  let S := fastScale base
  let Z := fastWeight base+h.size+2
  let F := 1001*Z^e*S
  have sPos : 1≤S := by apply Nat.succ_le_of_lt; unfold S fastScale; positivity
  have zPos : 1≤Z := by unfold Z; omega
  have tests (r : ℕ) (h : r≤width y+1) := native_call h ρtest
  have fee (b : ℕ) (le : b≤a) :
      fastNodePrice ⟨b,y,L,B⟩ (nativeCap (width y+1))+walkWork b h+300≤F := by
    let s : FastArgs := ⟨b,y,L,B⟩
    have bits := Nat.size_le_size le
    have room : fastWeight s+2≤Z := by dsimp [fastWeight,s,Z,base]; omega
    have scale : fastScale s≤S := by
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add_right
      unfold trials
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp [s,base]; omega) _))
    have first : fastNodePrice s (nativeCap (width s.y+1))≤S*Z^e :=
      (law s).trans (Nat.mul_le_mul scale
        ((Nat.pow_le_pow_left room m).trans (Nat.pow_le_pow_right zPos (le_max_left m 2))))
    have walkWidth : genusWidth y L h a≤Z := by dsimp [genusWidth,fastWeight,Z,base]; omega
    have overhead : walkWork b h+300≤1000*Z^e := (walk_width a b h y L le).trans
      (Nat.mul_le_mul_left 1000 ((Nat.pow_le_pow_left walkWidth 2).trans (Nat.pow_le_pow_right zPos (le_max_right m 2))))
    have enlarge : 1000*Z^e≤1000*Z^e*S := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1000*Z^e) sPos
    change fastNodePrice s (nativeCap (width s.y+1))+walkWork b h+300≤1001*Z^e*S
    calc
      _ ≤ S*Z^e + 1000*Z^e*S := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add first (overhead.trans enlarge)
      _ = _ := node_budget_sum S (Z^e)
  have body := fast_walk_body_counted rh grh NativeLiteralPrimeTest.test
    (.pair (testBody NativeLiteralPrimeTest.constant) ρtest) (F := F) (N := a) (H := h)
    B y L tests fee h a le_rfl le_rfl pos w ρ
  have width : potential a≤3*Z := by have := potential_size a; dsimp [Z,base,fastWeight]; omega
  have fits : potential a*F≤3003*Z^(e+1)*S :=
    (Nat.mul_le_mul_right F width).trans_eq (walk_budget_sum Z e S)
  have room : 1≤Z^(e+1)*S := Nat.mul_pos (Nat.pow_pos zPos) sPos
  have slack : 160≤160*(Z^(e+1)*S) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 160 room
  exact body.mono ((Nat.add_le_add fits slack).trans_eq (by
    rw [Nat.mul_assoc 3003,walk_budget_pad,←Nat.mul_assoc]))

end BitYPrivate
