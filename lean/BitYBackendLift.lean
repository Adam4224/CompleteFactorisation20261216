module

public import BitYBackendProduct

@[expose] public section

/-! A full seed test costs at most twice the rate of the coefficient
width, uniformly over the branches and the lifted residues. -/
namespace BitYBackend.Room
open BitPublicLiftPrice (mapPrice addPrice scalePrice subPrice intermediateWidth stepPrice)
open BitPublicSeedPrice (checkPrice checkWidth)
open BitPublicBranchPrice (branchWidth branchPrice seedPrice)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

variable {X : ℕ→Type} {A : Cost X} {low : Words X}
  (r : Room A low) {a : ℝ} {u v t : Cost X}
include r

theorem pointwise (hu : Rate a u) (hv : Rate a v) :
    Rate (2*a) (fun N x=>mapPrice (A N x) (low N x).length (u N x) (v N x)) := by
  have c := Rate.c (X:=X)
  have h := r.addr.add (c 1)
  exact (h.widen hu.double.sign).add
    (r.len.left (((c 16).left h).left (((hu.add hv).add ((c 1).widen hu.sign)).square)))

theorem add (hu : Rate a u) :
    Rate a (fun N x=>addPrice (A N x) (low N x).length (u N x)) := by
  have c := Rate.c (X:=X)
  exact (r.len.add (c 1)).left (((c 16).left (r.addr.add (c 1))).left
    (((c 2).left hu).add ((c 3).widen hu.sign)))

theorem scale (hu : Rate a u) :
    Rate a (fun N x=>scalePrice (A N x) (low N x).length (u N x)) := by
  have c := Rate.c (X:=X)
  exact (r.len.add (c 1)).left (((c 16).left (r.addr.add (c 1))).left
    ((c 4).left (hu.add ((c 2).widen hu.sign))))

theorem sub (hu : Rate a u) :
    Rate a (fun N x=>subPrice (A N x) (low N x).length (u N x)) :=
  (r.scale hu).add (r.add hu)

theorem step (hu : Rate a u) :
    Rate (2*a) (fun N x=>stepPrice (A N x) (low N x) (u N x)) := by
  have c := Rate.c (X:=X)
  have h := (c 16).left (r.addr.add (c 1))
  have L : Rate a (fun N x=>intermediateWidth (low N x) (u N x)) :=
    (((c 5).left hu).add (((c 4).left r.shift).widen hu.sign)).add ((c 7).widen hu.sign)
  have one := (c 1).widen hu.sign
  have p := ((c 5).left (r.square L)).add ((c 3).left (r.sub L).double)
  have q := (p.add ((c 2).left (r.add L).double)).add (r.scale L).double
  have s := q.add (h.left (hu.add ((c 2).widen hu.sign)).square)
  have z := (c 2).left (r.pointwise (L.add one) (((c 2).left hu).add one))
  exact (s.add z).add ((h.left (r.len.add (c 1))).widen hu.double.sign)

theorem check (hu : Rate a u) :
    Rate (2*a) (fun N x=>checkPrice (A N x) (low N x) (u N x)) := by
  have c := Rate.c (X:=X)
  have h := (c 16).left (r.addr.add (c 1))
  have L : Rate a (fun N x=>checkWidth (low N x) (u N x)) :=
    (((c 2).left hu).add (r.shift.widen hu.sign)).add ((c 4).widen hu.sign)
  have p := ((c 4).left (r.square L)).add ((c 4).left (r.sub L).double)
  have q := (c 4).left (r.pointwise (L.add ((c 1).widen hu.sign)) ((c 4).widen hu.sign))
  exact (p.add q).add ((h.left (r.len.add (c 1))).widen hu.double.sign)

omit r in
theorem branch_width (hu : Rate a u) : Rate a (fun N x=>branchWidth (u N x)) :=
  ((Rate.c 2).left hu).add ((Rate.c 3).widen hu.sign)

theorem branch (hu : Rate a u) (ht : Rate 0 t) :
    Rate (2*a) (fun N x=>branchPrice (A N x) (low N x) (u N x) (t N x)) := by
  have c := Rate.c (X:=X)
  have h := (r.addr.add (c 1)).widen hu.double.sign
  have R := branch_width hu
  have W := hu.add ((c 1).widen hu.sign)
  have p := ((r.square hu).add (r.sub hu).double).add (r.pointwise W ((c 4).widen hu.sign))
  have q := p.add (h.add (ht.left ((r.step hu).add h)))
  exact ((q.add (r.pointwise W W)).add (r.scale R).double).add (r.add R).double

theorem seed (hu : Rate a u) (hv : Rate a v) (ht : Rate 0 t) :
    Rate (2*a) (fun N x=>seedPrice (A N x) (low N x) (u N x) (v N x) (t N x)) := by
  have c := Rate.c (X:=X)
  have h := r.addr.add (c 1)
  have R := branch_width hv
  have p := ((r.check hu).add (r.branch hv ht)).add (r.square R)
  have q := ((((c 2).left R).add (r.shift.widen hu.sign)).add hu).add ((c 3).widen hu.sign)
  have s := (h.widen hu.sign).add (r.len.left (((c 16).left h).left q))
  exact (p.add s.double).add (h.widen hu.double.sign)

end BitYBackend.Room
set_option linter.hashCommand false in
#print axioms BitYBackend.Room.seed
