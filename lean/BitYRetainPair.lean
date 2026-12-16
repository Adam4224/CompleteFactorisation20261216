module

public import BitYRetainUniform
public import BitYRetainGaussRule

@[expose] public section

/-! Curried adapter for the chronological pair reduction. Normalize
the two input records since only their first two fields are specified.
Return the representative and both transformed vectors. -/
namespace BitYGauss
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open BitYMetadata (Signed)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {S U : Type} {e : S → T} {w : S → ℕ}

open BitXCode (index)
open BitYPre (indexed)
open PrivateCanonicalProduct (PairCode)
open BitYRetainGauss (coords)
noncomputable section

abbrev RPair : Rel PairCode := fun o => more (RN o.a) (more (RI o.r) (fun _ => True))
abbrev Rule := Arrow RI fun d => Arrow RPair fun _ => Arrow RPair fun _ =>
  RP RPair (RP (coords d) (coords d))

def clean (x : T) := T.mk x.fst (.mk x.snd.fst (.literal .nil))
def body := T.app core.lam (.mk (index 2) (.mk (clean (index 1)) (clean .arg)))
def code := body.lam.lam.lam

variable {i j k : ℕ} {P Q D ρ x y : T} {I J : PairCode}

theorem cleaned (r : RPair I x) (h : Within P ρ x i) :
    Within (clean P) ρ (repr I) (2*i+6) := by
  have a : x.left=num I.a := r.1
  have b : x.right.left=integer I.r := r.2.1
  unfold repr
  rw [←a,←b]
  exact (Within.mk h.fst (h.snd.fst.mk .literal)).mono (by omega)

theorem body_run (q : Request) (u : RPair q.I x) (v : RPair q.J y) (t : T) :
    Within body (.pair y (.pair body (.pair x (.pair body.lam (.pair (integer q.d) t)))))
      (output q) ((weight q+2)^exponent+40) := by
  let f := T.pair y (.pair body (.pair x (.pair body.lam (.pair (integer q.d) t))))
  have a := indexed 2 (ρ:=f) (x:=integer q.d) rfl
  have b := cleaned u (indexed 1 (ρ:=f) (x:=x) rfl)
  have c := cleaned v (indexed 0 (ρ:=f) (x:=y) rfl)
  exact (Within.app .lam (a.mk (b.mk c)) (core_run q _)).mono (by omega)

theorem rule (ρ : T) : Realizes Rule (@PairCode.reduce) code ρ := by
  apply Realizes.lam
  rintro d _ rfl
  apply Realizes.lam
  intro I x u
  apply Realizes.lam
  intro J y v
  exact ⟨_,(body_run ⟨d,I,J⟩ u v _).value,_,_,rfl,⟨rfl,rfl,trivial⟩,
    _,_,rfl,⟨rfl,rfl,trivial⟩,rfl,rfl,trivial⟩

theorem counted (q : Request) (u : RPair q.I x) (v : RPair q.J y)
    (h : Within D ρ (integer q.d) i) (p : Within P ρ x j) (r : Within Q ρ y k) :
    Within (.app (.app (.app code D) P) Q) ρ (output q)
      (i+j+k+(weight q+2)^exponent+50) :=
  (Within.app (.app (.app .lam h .lam) p .lam) r (body_run q u v _)).mono (by omega)

end
end BitYGauss
#print axioms BitYGauss.rule
#print axioms BitYGauss.counted
