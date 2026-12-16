module

public import BitYScreenThreshold

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}

open BitYSeed BitYFeasible
open BitPrivateBandTest (member quota)
structure Test where
  N : ℕ
  i : Fin 5
  p : ℕ

def Test.input (s : Test) := T.pair (num s.N) (.pair (num s.i.val) (num s.p))
def Test.scale (s : Test) := s.N.size+s.p.size
def Test.valid (s : Test) := member s.N s.i s.p

theorem testFast : Fast Test.input Test.scale (fun s=>T.bit s.valid) := by
  have x : Num Test.input Test.scale Test.N :=
    ⟨Small.scale.mono (fun _ => Nat.le_add_right _ _),Fast.input.left⟩
  have z : Num Test.input Test.scale Test.p :=
    ⟨Small.scale.mono (fun _ => Nat.le_add_left _ _),Fast.input.right.right⟩
  have h : Small Test.scale (fun p => p.i.val) := (Small.const 4).mono (fun p => by omega)
  have v : Bounded Test.input Test.scale (fun p => p.i.val) := ⟨Num.of_small h Fast.input.right.left,h⟩
  have m := middleBound x v
  have w := widthBound x v
  have e := (Num.const 2).clog z
  have code := (m.sub w.num).num.branch e (e.branch (m.add w).num (.const 1) (.const 0)) (.const 0)
  obtain ⟨p,f,speed,run⟩ := code.fast
  refine ⟨p.fst,_,speed.add (.const 1),fun s c => ?_⟩
  have use := (run s c).fst
  dsimp only [Test.valid,member]
  dsimp only at use
  split_ifs at use
  all_goals
    first
    | rw [decide_eq_true (by constructor <;> assumption)]; exact use
    | rw [decide_eq_false (by rintro ⟨a,b⟩; contradiction)]; exact use

theorem quotaFast : Fast Band.input Band.scale (fun s=>num (quota s.N s.j)) :=
  (quotaBound bandN bandJ).num.fast

def testT (n i p : T) := (body testFast).lam.app (n.mk (i.mk p))
def testFee (W : ℕ) := (W+W+2)^exp testFast+10

theorem test_run {x y z : T} {l m n : ℕ} (hn : Within x ρ (num N) l)
    (hi : Within y ρ (num i.val) m) (hp : Within z ρ (num a) n)
    (u : N.size≤w) (v : a.size≤w) :
    Within (testT x y z) ρ (.bit (member N i a)) (l+m+n+testFee w) := by
  have b := Nat.pow_le_pow_left (show N.size+a.size+2≤w+w+2 by omega) (exp testFast)
  exact (Within.app .lam (hn.mk (hi.mk hp)) (priced testFast ⟨N,i,a⟩ _)).mono
    (by unfold testFee; simp only [Test.scale]; omega)
end BitYScreen
#print axioms BitYScreen.test_run
