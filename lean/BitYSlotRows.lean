module

public import BitYSlotEnter
public import BitYPrePrimitives

@[expose] public section

/-! The two row-limit checks in the installed slot loop. At zero
remaining fuel the row stop has precedence over raw exhaustion. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 4200000
variable {n i j k m K : ℕ} {ρ z u b c f d g a p e cap w x y v t r : T}

def raw := ((T.tag 2).literal.mk (T.nil.literal.mk (T.nil.literal.mk (((T.tag 1).literal.mk (((T.tag 0).literal.mk T.nil.literal).mk T.nil.literal)).mk (T.nil.literal.mk T.nil.literal)))))
def rows := ((T.tag 2).literal.mk (T.nil.literal.mk (T.nil.literal.mk (((T.tag 0).literal.mk T.nil.literal).mk (T.nil.literal.mk T.nil.literal)))))
def rawValue := ((T.tag 2).pair (T.nil.pair (T.nil.pair (((T.tag 1).pair (((T.tag 0).pair T.nil).pair T.nil)).pair (T.nil.pair T.nil)))))
def rowValue := ((T.tag 2).pair (T.nil.pair (T.nil.pair (((T.tag 0).pair T.nil).pair (T.nil.pair T.nil)))))

def cmp (i : ℕ) := (leCode.app ((index 0).snd.snd.fst.lam.app (index 11))).app
  ((index 0).snd.snd.fst.lam.app (index i))

def zero : T := .branch (cmp 3) (((index 2).app raw).app (index 0)) (((index 2).app rows).app (index 0))
def positive (p : T) : T := .branch (cmp 2) p.lam ((index 1).app rows)

def Finish (f x w : T) (K : ℕ) :=
  ∃ v y i j, Call f x v i ∧ Call v w y j ∧ i+j≤K

theorem comparison (a : Within (index 11) ρ x 24) (b : Within (index j) ρ y i)
    (r : x.right.right.left=num k) (s : y.right.right.left=num m) :
    Within (cmp j) ρ (.bit (decide (k ≤ m))) (i+38*k.size+90) := by
  have h : Within ((index 0).snd.snd.fst.lam.app (index 11)) ρ (num k) 31 := by
    rw [← r]
    exact .app .lam a Within.arg.snd.snd.fst
  have l : Within ((index 0).snd.snd.fst.lam.app (index j)) ρ (num m) (1+i+5+1) := by
    rw [← s]
    exact .app .lam b Within.arg.snd.snd.fst
  have t := min_le_left k.size m.size
  exact (BitYPre.le_apply h l).mono (by omega)

theorem branch_zero (r : a.right.right.left=num k) (s : c.right.right.left=num m)
    (h : Finish f (if k ≤ m then rowValue else rawValue) w K) :
    Run zero u (ctx zero u d g a p e) cap 0 b c f w (K+38*k.size+700) := by
  apply run_zero (K:=K+38*k.size+200)
  let q := T.pair w (base zero u (ctx zero u d g a p e) b c f)
  have qf := idx 2 f (env:=q) rfl
  have inWord := idx 0 w (env:=q) rfl
  have test := comparison (idx 11 a (env:=q) rfl) (idx 3 c (env:=q) rfl) r s
  by_cases full : k ≤ m
  · rw [ite_eq_left full] at h
    rw [decide_eq_true full] at test
    obtain ⟨_,y,i,j,make,run,le⟩ := h
    have hrow : Within rows q rowValue 30 := by
      have t := within_eval% rows at q using []
      exact t.mono (by decide)
    exact ⟨y,Call.body ((test.yes (run.run (make.run qf hrow) inWord)).mono (by omega))⟩
  · rw [ite_eq_right full] at h
    rw [decide_eq_false full] at test
    obtain ⟨_,y,i,j,make,run,le⟩ := h
    have hraw : Within raw q rawValue 30 := by
      have t := within_eval% raw at q using []
      exact t.mono (by decide)
    exact ⟨y,Call.body ((test.no (run.run (make.run qf hraw) inWord)).mono (by omega))⟩

def reached (u d g a p e cap : T) (n : ℕ) (b c f : T) :=
  let r := ctx zero (positive u) d g a p e
  more zero (positive u) r n (table zero (positive u) r cap n) b c f

theorem branch_next (r : a.right.right.left=num k) (s : c.right.right.left=num m)
    (full : k ≤ m → Finish f rowValue w K)
    (slot : m<k → ∃ v, Call (.pair u (reached u d g a p e cap n b c f)) w v K) :
    Run zero (positive u) (ctx zero (positive u) d g a p e) cap (n+1) b c f w
      (15*(n+1).size+(K+38*k.size+200)+500) := by
  apply run_succ
  let q := reached u d g a p e cap n b c f
  have test := comparison (idx 11 a (env:=q) rfl) (idx 2 c (env:=q) rfl) r s
  by_cases fit : k ≤ m
  · obtain ⟨v,y,i,j,make,run,le⟩ := full fit
    rw [decide_eq_true fit] at test
    have hrow : Within rows q rowValue 30 := by
      have t := within_eval% rows at q using []
      exact t.mono (by decide)
    exact ⟨v,y,_,j,test.yes (make.run (idx 1 f (env:=q) rfl) hrow),run,by omega⟩
  · obtain ⟨v,call⟩ := slot (by omega)
    rw [decide_eq_false fit] at test
    exact ⟨_,v,_,K,test.no .lam,call,by omega⟩

end
end BitYSlotControl
#print axioms BitYSlotControl.branch_zero
#print axioms BitYSlotControl.branch_next
