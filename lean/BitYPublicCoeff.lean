module

public import BitYPublicPlan
public import BitYGuardAdapter

@[expose] public section

/-! Binary execution of a single schedule selector. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost BitYFeasible
open BitYSeed (Bounded)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree auxiliaryHeight)
open BitAuxiliaryNumberSchedule (Schedule Frame Row)
open BitYProbeCount (frame lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
namespace Plan

abbrev RCoef := RP RN (RP RN RN)
abbrev RLine := RP RCoef (RP RCoef RCoef)
abbrev RPlan := RP RCoef (RP RCoef (RP RCoef (RP RLine (RL RLine))))

def coeffTree (t : Coeff) := T.pair (num t.1) (.pair (num t.2.1) (num t.2.2))
def lineTree (t : Line) := T.pair (coeffTree t.1) (.pair (coeffTree t.2.1) (coeffTree t.2.2))
def listTree (xs : List Line) := xs.foldr (fun x y => T.pair (lineTree x) y) T.nil
def planTree (p : Plan) := T.pair (coeffTree p.1) (.pair (coeffTree p.2.1)
  (.pair (coeffTree p.2.2.1) (.pair (lineTree p.2.2.2.1) (listTree p.2.2.2.2))))

theorem unique {x : T} {p : Plan} (h : RPlan p x) : x = planTree p := by
  have coeff {a t} (r : RCoef a t) : t=coeffTree a := by
    obtain ⟨_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩ := r
    rfl
  have line {a t} (r : RLine a t) : t=lineTree a := by
    obtain ⟨_,_,rfl,h,_,_,rfl,i,j⟩ := r
    rw [coeff h,coeff i,coeff j]
    rfl
  have list {a t} (r : RL RLine a t) : t=listTree a := by
    induction a generalizing t with
    | nil => exact r
    | cons x xs ih =>
      obtain ⟨_,_,rfl,h,hs⟩ := r
      rw [line h,ih hs]
      rfl
  obtain ⟨_,_,rfl,h,_,_,rfl,i,_,_,rfl,j,_,_,rfl,k,l⟩ := h
  rw [coeff h,coeff i,coeff j,line k,list l]
  rfl

abbrev Arg := ℕ × ℕ × Coeff
def encode (s : Arg) := T.pair (num s.1) (.pair (num s.2.1) (coeffTree s.2.2))
def mass (t : Coeff) := t.1+t.2.1+t.2.2
def scale (s : Arg) := s.1+mass s.2.2+s.2.1.size
theorem fast : Fast encode scale (fun s => num (value s.1 s.2.1 s.2.2)) := by
  have k : Bounded encode scale (fun s => s.1) :=
    ⟨Num.of_small (Small.scale.mono (by intro s; unfold scale; omega)) Fast.input.left,
      Small.scale.mono (by intro s; unfold scale; omega)⟩
  have n : Num encode scale (fun s => s.2.1) :=
    ⟨Small.scale.mono (by intro s; unfold scale; omega),Fast.input.right.left⟩
  have bound {f : Arg → ℕ} (l : ∀ s, f s ≤ mass s.2.2)
      (e : Fast encode scale (fun s => num (f s))) : Bounded encode scale f := by
    have low : Small scale f := Small.scale.mono (by intro s; have := l s; unfold scale; omega)
    exact ⟨Num.of_small low e,low⟩
  have a : Bounded encode scale (fun s => s.2.2.1) :=
    bound (by intro s; unfold mass; omega) Fast.input.right.right.left
  have b : Bounded encode scale (fun s => s.2.2.2.1) :=
    bound (by intro s; unfold mass; omega) Fast.input.right.right.right.left
  have c : Bounded encode scale (fun s => s.2.2.2.2) :=
    bound (by intro s; unfold mass; omega) Fast.input.right.right.right.right
  have u : Bounded encode scale (fun s => mainDegree s.2.1) :=
    ⟨BitYSeed.main n,BitYSeed.degree_small n (fun _ => 83) (fun _ => 100)⟩
  have v : Bounded encode scale (fun s => auxiliaryDegree s.1 s.2.1) :=
    ⟨BitYSeed.aux k.num k.small n,BitYSeed.degree_small n
      (fun s => 3*BitSeedSelection.IntegerSchedule.auxiliaryDigit s.1)
      (fun s => 2*BitSeedSelection.IntegerSchedule.baseDenominator s.1)⟩
  have w : Bounded encode scale (fun s => s.2.1.size.size) := ⟨n.size.size,n.width.bits⟩
  have z := ((a.mul u).add (b.mul v)).mul w
  exact ((((z.add c).sub (.const 1)).div c.num).power).fast

def core := Classical.choose fast
def exp := Classical.choose (Classical.choose_spec (Classical.choose_spec fast)).1
def price (k N : ℕ) (t : Coeff) := (k+mass t+N.size+2)^exp
def term (k n t : T) := T.app (.lam core) (.mk k (.mk n t))

theorem run {k N : ℕ} {t : Coeff} {a b c ρ : T} {i j l : ℕ}
    (hk : Within a ρ (num k) i) (hn : Within b ρ (num N) j)
    (ht : Within c ρ (coeffTree t) l) :
    Within (term a b c) ρ (num (value k N t)) (i+j+l+price k N t+4) := by
  have h := Classical.choose_spec (Classical.choose_spec fast)
  have e := (h.2 (k,N,t) (.pair core ρ)).mono (Classical.choose_spec h.1 _)
  exact (Within.app .lam (hk.mk (hn.mk ht)) e).mono (by
    change 1+(i+(j+l+1)+1)+price k N t+1≤_
    omega)

end Plan
end BitYPublic
#print axioms BitYPublic.Plan.run
