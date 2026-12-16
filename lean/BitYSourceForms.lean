module

public import BitYSourceFrames
public import BitYSetupSample

@[expose] public section

/-! A shared coefficient reader for the public top form and the
private tape form, with the exact two conventions on trailing draws. -/
namespace BitYSource.Forms
open BitXCode BitYCost
open BitYProbeCount (rowIn)
open BitYFeasible (Small Fast Num Index)
open BitYMetadata (Signed)
open BitYBackend (Rate Cost)
open BitYSetup.Field.Guard (Input input weight count read tree tree_exact)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
noncomputable section

variable {N Q r n i j k l M : ℕ} {P A B ρ x y z t : T} {bad : ℤ}
  {on : Prop} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}

open BitYSetup.Field.Guard (draw small arg_Q arg_r fields base)

def top (s : Input) := FifthIncoming.sampledForm s.Q s.r s.f s.xs

theorem sample {U : Type} {e : U→T} (r : U→Input)
    (b : Fast e (fun u => weight (r u)) (fun u => input (r u)))
    (j : ∀ u, Fin (count (r u)))
    (idx : Num e (fun u => weight (r u)) (fun u => (j u).val)) :
    Signed e (fun u => weight (r u)) (fun u => top (r u) (j u)) := by
  have hi := (small.pull r).mono (g:=fun u => (j u).val) (fun u => (j u).isLt.le)
  have a := draw r b idx hi
  have d := draw r b (idx.sub (.const 1)) (hi.mono (fun _ => Nat.sub_le _ _))
  have x := (BitYMetadata.cast (arg_Q.bind r b)).mul
    (Signed.ifeq idx (.const 0) (.const 0) d)
  have y := (BitYMetadata.cast (arg_r.bind r b)).mul a
  exact (base r b j idx).add ((Signed.const 2).mul (x.sub y))

def form (l : Bool) (s : Input) :=
  if l then BitYSetup.Field.Guard.F s else top s

theorem signed (l : Bool) :
    Signed (rowIn input count) (fun u => weight u.1) (fun u => form l u.1 u.2) := by
  cases l
  · have v : Fast (rowIn input count) (fun u => weight u.1)
        (fun u => .pair (input u.1) (num u.2.val)) := .input
    exact sample (fun u : Index count => u.1) v.left (fun u => u.2)
      (Num.of_small ((small.pull (fun u : Index count => u.1)).mono (fun u => u.2.isLt.le)) v.right)
  · exact fields

theorem uniform (l : Bool) : ∃ p : T, ∃ d : ℕ, ∀ s j ρ,
    Within p (.pair (.pair (input s) (num (Fin.val j))) ρ)
      (integer (form l s j)) ((weight s+2)^d) := by
  obtain ⟨p,_,⟨d,le⟩,ev⟩ := (signed l).fast
  exact ⟨p,d,fun s j ρ=>(ev ⟨s,j⟩ ρ).mono (le ⟨s,j⟩)⟩

def core (l : Bool) := Classical.choose (uniform l)
def exp (l : Bool) := Classical.choose (Classical.choose_spec (uniform l))
def width (l : Bool) := Classical.choose (signed l).width
def body (l : Bool) := T.app (.lam (core l)) (.mk .outer .arg)

theorem call (l : Bool) (s : Input) (j : Fin (count s)) :
    Call (.pair (body l) (input s)) (num j.val) (integer (form l s j))
      ((weight s+2)^exp l+8) := by
  have ev := Classical.choose_spec (Classical.choose_spec (uniform l)) s j
  exact Call.body ((Within.app .lam (Within.outer.mk Within.arg)
    (ev _)).mono (by unfold exp; omega))

def region (N : ℕ) (bad : ℤ) (l : Bool) (s : Input) : Rank.Region N where
  Q := s.Q
  r := s.r
  n := s.n
  F := form l s
  f := .pair (body l) (input s)
  W := (weight s+2)^width l
  K := (weight s+2)^exp l + 8
  bad := bad
  coeff := call l s
  lim j := Classical.choose_spec (signed l).width ⟨s,j⟩

def cap (l : Bool) (M : ℕ) := (6*M+3)^width l + (6*M+3)^exp l + 8
def room (M : ℕ) := M + cap true M + cap false M

theorem cap_rate {X : ℕ→Type} {m : Cost X} (l : Bool) (hm : Rate 0 m) :
    Rate 0 (fun N x=>cap l (m N x)) := by
  have e := ((Rate.c 6).left hm).add (.c 3)
  exact ((e.pow (width l)).add (e.pow (exp l))).add (.c 8)

theorem room_rate {X : ℕ→Type} {m : Cost X} (hm : Rate 0 m) :
    Rate 0 (fun N x=>room (m N x)) := (hm.add (cap_rate true hm)).add (cap_rate false hm)

end
end BitYSource.Forms
set_option linter.hashCommand false in
#print axioms BitYSource.Forms.region
