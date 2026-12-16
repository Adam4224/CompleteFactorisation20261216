module

public import BitYGaussianScalar

@[expose] public section

/-! Preserve the returned order and the exact unread suffix. Exhausted
trial counts contribute a missing coefficient, as in the source. -/
namespace BitYGaussian
open BitXCode BitYCost BitYFeasible BitYMetadata BitYPre
open RoughDyadicCoefficientCursor
open BitYSetup.Field.Guard (tree)
set_option maxRecDepth 22000
set_option maxHeartbeats 3700000
noncomputable section

def output : Option (List (Option ℤ) × List Bool) → T
  | none => .nil
  | some (xs,t) => .pair (.pair (tree xs) (.bits t)) .nil

theorem output_ok (q : Option (List (Option ℤ) × List Bool)) :
    RO (RP (RL (RO RI)) (RL RB)) q (output q) := by
  rcases q with _ | ⟨xs,t⟩
  · rfl
  refine ⟨_,rfl,_,_,rfl,?_,bool_bits t⟩
  change RL (RO RI) xs (tree xs)
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | none => exact ⟨_,_,rfl,rfl,ih⟩
    | some z => exact ⟨_,_,rfl,⟨_,rfl,rfl⟩,ih⟩

def combine : T := .branch .arg (.literal .nil)
  (.mk (.mk (.mk (.fst (.fst (.fst .outer))) (.fst (.fst .arg))) (.snd (.fst .arg))) (.literal .nil))

def consStep : T := .branch .arg (.literal .nil)
  (.app (.lam combine) (.app (.snd .outer)
    (.mk (.app predCode (.fst (.fst .outer))) (.snd (.fst .arg)))))

def vector : T := .branch (.fst .arg) (.mk (.mk (.literal .nil) (.snd .arg)) (.literal .nil))
  (.app (.lam consStep) (.app (.mk (.literal scalar) (.fst .outer)) (.mk (.snd .outer) (.snd .arg))))

def settings (σ j : ℕ) := T.pair (params σ j) (num (j^24))
def vctx (σ j d : ℕ) (w : List Bool) :=
  T.pair (.pair (num d) (.bits w)) (.pair vector (settings σ j))
def each (σ j d : ℕ) := scalarFee σ j (j^24)+15*d.size+105
def vectorFee (σ j d : ℕ) := d*each σ j d+15

theorem cons (a : Option ℤ) (t : List Bool) (q : Option (List (Option ℤ) × List Bool)) (r : T) :
    Within combine (.pair (output q) (.pair combine (.pair (reply a t) r)))
      (output (q.map fun (xs,w) => (a::xs,w))) 22 := by
  rcases q with _ | ⟨xs,w⟩
  · exact (Within.no .arg .literal).mono (by decide)
  cases a <;> exact (Within.yes .arg (.mk (.mk (.mk Within.outer.left.left.left
    Within.arg.left.left) Within.arg.left.right) .literal)).mono (by decide)

theorem vector_count (σ j d : ℕ) (w : List Bool) :
    Within vector (vctx σ j d w) (output (run σ j d w)) (vectorFee σ j d) := by
  induction d generalizing w with
  | zero =>
    simp only [vctx,run,num_zero,output,vectorFee,zero_mul]
    exact (Within.no Within.arg.left (.mk (.mk .literal Within.arg.right) .literal)).mono (by omega)
  | succ d ih =>
    let r := vctx σ j (d+1) w
    have idx : Within (.fst .arg) r (num (d+1)) 3 := Within.arg.left
    have env : Within .outer r (settings σ j) 3 := Within.outer
    have tape : Within (.snd .arg) r (.bits w) 3 := Within.arg.right
    have call := Within.app (Within.mk .literal env.left) (env.right.mk tape)
      (scalar_count σ j (j^24) w)
    have prev : d*each σ j d ≤ d*each σ j (d+1) := by
      have : d.size ≤ (d+1).size := Nat.size_le_size (Nat.le_succ d)
      exact Nat.mul_le_mul_left _ (by unfold each; omega)
    rw [run,vectorFee,Nat.succ_mul]
    change Within vector r _ _
    cases h : scalarCursor σ j (j^24) w with
    | none =>
      rw [h] at call
      exact (Within.positive idx (Nat.succ_pos _) (.app .lam call
        (.no .arg .literal))).mono (by unfold each; omega)
    | some pair =>
      obtain ⟨a,t⟩ := pair
      rw [h] at call
      let s := T.pair (reply a t) (.pair consStep r)
      have old : Within .outer s r 3 := Within.outer
      have arg : Within .arg s (.pair (.pair (packetAnswer integer a) (.bits t)) .nil) 2 := Within.arg
      have dec := pred_visit old.left.left
      rw [Nat.add_sub_cancel] at dec
      have recurse := Within.app old.right (dec.mk arg.left.right) (ih t)
      unfold vectorFee at recurse
      exact (Within.positive idx (Nat.succ_pos _) (.app .lam call
        (.yes arg (.app .lam recurse (cons a t _ _))))).mono (by unfold each at *; omega)

end
end BitYGaussian
#print axioms BitYGaussian.vector_count
